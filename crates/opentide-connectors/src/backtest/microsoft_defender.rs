//! Microsoft Defender's backtester (`specs/backtest.md`, Platforms; RFC 0023
//! section 5.3, 5.6, 5.8 and 9, and A.2; issue #3652): advanced hunting over
//! Graph beta's `runHuntingQuery` replays the rule over the span. A backtest
//! never creates a custom detection (a saved rule would run over 30 days and
//! raise real alerts), so nothing but the hunting query and the Entra sign-in is
//! ever sent.
//!
//! One query over the whole span for a row-wise rule (the rows, or the count
//! per bin of `every`), one per run for an aggregating rule (the executor sends
//! each run's span as a request of its own), and the count of the source's
//! events for data presence. The rule's text is the one deploy sends the tenant
//! (`RuleQuery::text_for`, the planner's concern, with the tenant's exclusions);
//! this file only wraps it, with [`super::kql`], the same wrapping Sentinel's
//! backtester sends. The columns the alert model needs (an entity's, for a rule
//! deduplicated by entity) are the request's `columns`; this file reads them by
//! name.
//!
//! The event clock is the table's `Timestamp`. A rule that Defender runs
//! near-real-time or on a schedule reads on the ingest clock
//! (`ingestion_time()`, what the service prefilters on): the column and the
//! filter go right after the rule's source, read off the syntax tree, and the
//! text of a rule that does not parse is refused with nothing sent.
//!
//! # What a request sends
//!
//! `POST <runHuntingQuery>` with `{"Query": <text>, "Timespan": "<from>/<to>"}`.
//! The timespan is the span, and for an ingest clock a day earlier
//! ([`INGEST_LAG`]: the API's filter is on `Timestamp`), and never earlier than
//! the 30 days advanced hunting keeps (Graph refuses a longer one): a span that
//! starts before them is `partial`, since what was there is gone.
//!
//! # Lower bounds the notes carry
//!
//! An ingest-clock rule's events ingested more than [`INGEST_LAG`] after their
//! own time are not seen. The 150 alerts a run may raise and the deduplication
//! of runs that see the same entities are **unverified** (RFC 0023 question
//! 13) and not modelled; the planner says so.
//!
//! # Completeness
//!
//! An answer of [`MAX_ROWS`] records is `truncated` (the API's cap: a query that
//! reaches it cannot be told from one that was cut). So is a query the server's
//! own 10-minute limit cut: a `504`, the request's own timeout, or an error
//! whose `error.code`, `error.innererror.code` or one of `error.details[].code`
//! is one of [`TIMEOUT_CODES`] (the codes are **unverified** against a recorded
//! answer; the words of a message are never read). A chunk that was cut is
//! never sent again (a ten-minute query would run again), and rows read before
//! it are kept; the chunks after are still read. An answer that carries an
//! `error` beside its results is `partial`. The count of a query that was cut,
//! refused or partial is never a complete count.
//!
//! # Pace and metering
//!
//! Every send takes a slot (waiting on it ends with the run's cancellation) and
//! a place in the window ([`PACED_REQUESTS`] a minute, below Microsoft's 45),
//! and a resend after a `429`, a `502`, a `503` or a `408` goes through this
//! file's own loop on the pacer, `Retry-After` honoured (never the
//! connector's own retry, which would not pass the pacer and would send a
//! `504` again). One still refused after the last resend is
//! [`ConnectorError::Inconclusive`].
//!
//! Defender meters the query time of the tenant, not only the calls, per hour
//! and per day (Microsoft's API terms: [`HOURLY_QUERY_TIME`] and
//! [`DAILY_QUERY_TIME`]; the sources are in `docs/internal/backtest.md`), and
//! hunting is also the tenant's own. A [`Meter`] shared by the whole process,
//! per tenant, adds up the time each query ran (`Stats.ExecutionTime` as the
//! API reports it, else the time the request took, an upper bound) and refuses
//! the next query once [`HOURLY_QUERY_BUDGET`] or [`QUERY_TIME_BUDGET`], the
//! backtest's half of each limit ([`HEADROOM`] is the other half, the tenant's
//! own hunting), is spent: that is `Inconclusive` with status `429`, which the
//! executor reports as `quota_exhausted`, a lower bound, never a smaller
//! complete count. A request that meets the quota stops there; what the
//! executor read with its other requests is kept. Queries in flight when a
//! budget is crossed finish, so it is overspent by at most the slots' queries.
//! The `429` Defender itself answers stays the backstop after the fact.
//!
//! # What a failure says
//!
//! The error class and the HTTP status with fixed text, never the vendor's
//! message (which can quote the query or a credential): drift's rule
//! (`docs/cli/drift.md`, "What a report prints"). The kind comes from the
//! status and from `error.code`, never from the words of a message. Credentials
//! that are unset or refused are the tenant's failure (`unreachable`), never
//! an exit code.
//!
//! # Least privilege
//!
//! The Graph application permission `ThreatHunting.Read.All`: advanced hunting
//! and nothing else. No permission over detection rules or alerts is read or
//! needed.
//!
//! Read-only: `FORBIDDEN` lists what this file must never name and
//! `tests/backtest_read_only.rs` holds it to that.

use std::collections::{HashMap, VecDeque};
use std::sync::atomic::{AtomicBool, AtomicU16, Ordering};
use std::sync::{Arc, LazyLock, Mutex};
use std::time::Duration;

use jiff::Timestamp;
use opentide_compile::Json;
use opentide_compile::backtest::Clock;
use opentide_compile::json::Object;
use opentide_core::LanguageId;

use super::extent::{Extent, Parts};
use super::kql::{self, Table, chunks};
pub use super::slots::Pace;
use super::slots::{SharedPaces, key_of};
use super::{
    Backtester, Bins, BinsRequest, Limits, NativeAlerts, NativeRequest, Rows, RowsRequest,
    SourceEvents, SourceRequest,
};
use crate::answer::Answer;
use crate::connector::{BoxFuture, TenantContext, TimeWindow, utc_z};
use crate::entra;
use crate::error::ConnectorError;
use crate::microsoft_defender::{
    CREDENTIALS, HUNTING_QUERY_ENDPOINT, MAX_LOOKBACK_DAYS, PLATFORM, SCOPE,
};
use crate::pace::{Clock as PaceClock, SystemClock};
use crate::retry::Attempt;
use crate::tenant::TenantLabel;

/// What this file's code must not contain: the names of the platform's write
/// endpoints. Read by `tests/backtest_read_only.rs`; the strings inside this
/// constant are not checked against themselves.
pub(crate) const FORBIDDEN: &[&str] = &[
    // Custom detection rules: creating one runs it over 30 days and raises real alerts.
    "detectionRules",
    "DETECTION_RULES_ENDPOINT",
    "microsoft_defender::ENDPOINT",
    "rule_url",
    "create_body",
    // The rest of Graph's security namespace, whatever it writes: alerts (v1 and v2) and their
    // comments, incidents, cases, triggers, labels, indicators, submissions, simulations.
    "GRAPH_API_ENDPOINT",
    "security/rules",
    "security/alerts",
    "alerts_v2",
    "security/incidents",
    "security/cases",
    "security/triggers",
    "security/labels",
    "security/collaboration",
    "security/attackSimulation",
    "tiIndicators",
    "threatSubmission",
    "securityActions",
    "subjectRightsRequests",
    // Defender's own API: machine actions, indicators, live response.
    "api.securitycenter.microsoft.com",
    "api.security.microsoft.com",
    "machineactions",
];

/// Records one answer holds at most: advanced hunting's cap.
pub const MAX_ROWS: u64 = 100_000;
/// [`MAX_ROWS`] as a length.
const MAX_LEN: usize = 100_000;
/// The longest a query runs on the server: advanced hunting's 10 minutes.
pub const QUERY_TIMEOUT: Duration = Duration::from_secs(600);
/// How much longer than the server's limit the client waits for an answer:
/// [`QUERY_TIMEOUT`] and this is [`Limits::request_timeout`], which the executor
/// builds the tenant's transport with
/// ([`backtest_connection`](crate::backtest_connection)). No request sets a
/// timeout of its own: it could not lengthen the transport's per-read limit
/// (connect plus `settings.timeout`, 240 s by default), and a query that runs
/// longer would be cut there as `truncated`.
pub const REQUEST_MARGIN: Duration = Duration::from_secs(30);
/// The longest span one query covers: the 30 days advanced hunting keeps.
pub const MAX_SPAN: Duration = Duration::from_hours(24 * MAX_LOOKBACK_DAYS as u64);
/// Queries in flight at once, below the vendor's limits and shared with the
/// tenant's own hunting.
pub const CONCURRENCY: u32 = 3;
/// Requests in one [`PACE_WINDOW`]: below the 45 calls a minute of Microsoft's
/// API terms (unverified for Graph, RFC 0023 question 13), which the tenant's
/// own hunting shares.
pub const PACED_REQUESTS: usize = 30;
/// The window [`PACED_REQUESTS`] are counted in.
pub const PACE_WINDOW: Duration = Duration::from_secs(60);
/// The query time Microsoft's API terms allow a tenant an hour: 10 minutes.
/// Source: the advanced hunting API's limits, <https://learn.microsoft.com/en-us/defender-xdr/api-advanced-hunting>
/// and <https://learn.microsoft.com/en-us/legal/microsoft-365/api-terms> (the
/// Defender for Endpoint page says the same: 10 minutes every hour). Graph's
/// `runHuntingQuery` page names the quota (call count and execution time) but
/// gives no figure, so the XDR figures are taken to hold for it.
pub const HOURLY_QUERY_TIME: Duration = Duration::from_mins(10);
/// The query time Microsoft's API terms allow a tenant a day: the pages
/// disagree, 4 hours (Defender XDR) and 3 hours (Defender for Endpoint), and
/// the lower is taken.
pub const DAILY_QUERY_TIME: Duration = Duration::from_hours(3);
/// How many shares a limit is cut into: the backtest takes one, so the tenant's
/// own hunting keeps the rest. A constant, not a setting (the spec adds none).
pub const HEADROOM: u32 = 2;
/// What a backtest may spend of [`HOURLY_QUERY_TIME`] in an hour.
pub const HOURLY_QUERY_BUDGET: Duration = Duration::from_mins(5);
/// What a backtest may spend of [`DAILY_QUERY_TIME`] in a day: half, so the
/// tenant's own hunting keeps the rest.
pub const QUERY_TIME_BUDGET: Duration = Duration::from_mins(90);
/// The window [`HOURLY_QUERY_BUDGET`] is counted in: an hour, rolling (our
/// reading of Microsoft's "every hour", not a vendor statement).
pub const HOURLY_WINDOW: Duration = Duration::from_hours(1);
/// The window the query time is counted in: a day, rolling.
pub const METER_WINDOW: Duration = Duration::from_hours(24);
/// How far before a span an event's own time may lie for it to be seen on the
/// ingest clock.
pub use super::kql::INGEST_LAG;
/// The codes of an answer's error that say the server's own limit cut the
/// query (lower-cased; unverified against a recorded answer).
pub const TIMEOUT_CODES: [&str; 5] = [
    "timeout",
    "requesttimeout",
    "gatewaytimeout",
    "querytimeout",
    "queryexecutiontimeout",
];
/// The event clock's column.
const EVENT_COLUMN: &str = "Timestamp";

/// The addresses a backtest sends to: the vendor's, or a stand-in's in tests.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Endpoints {
    /// Entra ID's authority, the token's issuer.
    pub login: String,
    /// The advanced hunting address.
    pub hunting: String,
}

impl Default for Endpoints {
    fn default() -> Self {
        Self {
            login: entra::LOGIN_ENDPOINT.to_owned(),
            hunting: HUNTING_QUERY_ENDPOINT.to_owned(),
        }
    }
}

/// The pace of the vendor's limits ([`PACED_REQUESTS`] in [`PACE_WINDOW`],
/// [`CONCURRENCY`] at once).
pub fn pace() -> Pace {
    Pace::new(PACED_REQUESTS, PACE_WINDOW, CONCURRENCY as usize)
}

/// The pace of one tenant, shared by every backtest of the process: Microsoft's
/// call limit is the tenant's, not an instance's, so two backtests of one
/// tenant (rules run side by side) share its slots and its calls a minute.
pub fn shared_pace(tenant: &TenantLabel) -> Arc<Pace> {
    static PACES: LazyLock<SharedPaces> = LazyLock::new(SharedPaces::default);
    PACES.of(tenant, pace)
}

/// The query time a backtest has spent on each tenant: a rolling window, shared
/// by every backtest of the process ([`Meter::shared`]), so rules run side by
/// side spend one budget.
pub struct Meter {
    /// What a tenant may spend, and in which rolling window: a query is sent
    /// only while every limit has room.
    limits: Vec<(Duration, Duration)>,
    clock: Arc<dyn PaceClock>,
    /// Each tenant's queries: when each was charged (on the clock) and the time
    /// it ran.
    spent: Mutex<HashMap<TenantLabel, VecDeque<(Duration, Duration)>>>,
}

impl std::fmt::Debug for Meter {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Meter")
            .field("limits", &self.limits)
            .finish_non_exhaustive()
    }
}

impl Meter {
    /// A meter of `budget` of query time per `window`, on the system clock.
    pub fn new(budget: Duration, window: Duration) -> Self {
        Self::with_limits(&[(budget, window)], Arc::new(SystemClock::default()))
    }

    /// A meter on `clock`.
    pub fn with_clock(budget: Duration, window: Duration, clock: Arc<dyn PaceClock>) -> Self {
        Self::with_limits(&[(budget, window)], clock)
    }

    /// A meter of several limits, each `(budget, window)`, on `clock`.
    pub fn with_limits(limits: &[(Duration, Duration)], clock: Arc<dyn PaceClock>) -> Self {
        Self {
            limits: limits.to_vec(),
            clock,
            spent: Mutex::new(HashMap::new()),
        }
    }

    /// The meter every backtest of the process shares: [`HOURLY_QUERY_BUDGET`]
    /// per [`HOURLY_WINDOW`] and [`QUERY_TIME_BUDGET`] per [`METER_WINDOW`]:
    /// the quota is the tenant's, not a command's.
    pub fn shared() -> Arc<Self> {
        static SHARED: LazyLock<Arc<Meter>> = LazyLock::new(|| {
            Arc::new(Meter::with_limits(
                &[
                    (HOURLY_QUERY_BUDGET, HOURLY_WINDOW),
                    (QUERY_TIME_BUDGET, METER_WINDOW),
                ],
                Arc::new(SystemClock::default()),
            ))
        });
        Arc::clone(&SHARED)
    }

    /// Each limit, as `(budget, window)`.
    pub fn limits(&self) -> &[(Duration, Duration)] {
        &self.limits
    }

    /// The budget of the longest window.
    pub fn budget(&self) -> Duration {
        self.longest().map_or(Duration::ZERO, |(budget, _)| budget)
    }

    fn longest(&self) -> Option<(Duration, Duration)> {
        self.limits
            .iter()
            .copied()
            .max_by_key(|(_, window)| *window)
    }

    /// The query time spent on `tenant` in the longest window ending now.
    pub fn spent(&self, tenant: &TenantLabel) -> Duration {
        self.spent_in(
            tenant,
            self.longest().map_or(Duration::ZERO, |(_, window)| window),
        )
    }

    /// The query time spent on `tenant` in the `window` ending now.
    pub fn spent_in(&self, tenant: &TenantLabel, window: Duration) -> Duration {
        let now = self.clock.now();
        let longest = self
            .longest()
            .map_or(window, |(_, longest)| longest.max(window));
        let mut all = self
            .spent
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let Some(queries) = all.get_mut(tenant) else {
            return Duration::ZERO;
        };
        while queries
            .front()
            .is_some_and(|(at, _)| now.saturating_sub(*at) >= longest)
        {
            queries.pop_front();
        }
        queries
            .iter()
            .filter(|(at, _)| now.saturating_sub(*at) < window)
            .fold(Duration::ZERO, |sum, (_, ran)| sum.saturating_add(*ran))
    }

    /// Whether a budget of `tenant` is spent, in any of the windows: the next
    /// query is not sent.
    pub fn exhausted(&self, tenant: &TenantLabel) -> bool {
        self.limits
            .iter()
            .any(|(budget, window)| self.spent_in(tenant, *window) >= *budget)
    }

    /// Adds a query of `ran` to what `tenant` has spent.
    pub fn charge(&self, tenant: &TenantLabel, ran: Duration) {
        let now = self.clock.now();
        self.spent
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .entry(tenant.clone())
            .or_default()
            .push_back((now, ran));
    }
}

/// The Microsoft Defender backtester: sends advanced hunting queries to the
/// tenant.
#[derive(Debug)]
pub struct DefenderBacktest {
    tokens: Arc<crate::token::TokenCache>,
    endpoints: Endpoints,
    /// A pace of this backtester's own (a test's); `None` is the tenant's
    /// process-wide one ([`shared_pace`]).
    pace: Option<Arc<Pace>>,
    meter: Arc<Meter>,
    /// The moment retention is counted from; `None` is the system's now.
    now: Option<Timestamp>,
}

impl Default for DefenderBacktest {
    fn default() -> Self {
        Self::new(Arc::default())
    }
}

impl DefenderBacktest {
    /// A backtester whose tokens are kept in `tokens`, at the vendor's
    /// addresses and pace, on the process's [`Meter::shared`].
    pub fn new(tokens: Arc<crate::token::TokenCache>) -> Self {
        Self {
            tokens,
            endpoints: Endpoints::default(),
            pace: None,
            meter: Meter::shared(),
            now: None,
        }
    }

    /// The same backtester counting the 30 days advanced hunting keeps from
    /// `now` instead of the system's (a stand-in tenant's fixed dates). It is
    /// the clock otherwise, whatever `now` a caller gives the execution: Graph
    /// refuses a span older than 30 days before the real date.
    #[must_use]
    pub fn counting_from(mut self, now: Timestamp) -> Self {
        self.now = Some(now);
        self
    }

    /// The pace of `tenant`: this backtester's own, else the process's.
    fn pace_of(&self, tenant: &TenantLabel) -> Arc<Pace> {
        self.pace.clone().unwrap_or_else(|| shared_pace(tenant))
    }

    fn now(&self) -> Timestamp {
        self.now.unwrap_or_else(Timestamp::now)
    }

    /// The same backtester sending to `endpoints` (a stand-in tenant).
    #[must_use]
    pub fn at(mut self, endpoints: Endpoints) -> Self {
        self.endpoints = endpoints;
        self
    }

    /// The same backtester on `pace`.
    #[must_use]
    pub fn paced(mut self, pace: Pace) -> Self {
        self.pace = Some(Arc::new(pace));
        self
    }

    /// The same backtester spending on `meter`.
    #[must_use]
    pub fn metered(mut self, meter: Arc<Meter>) -> Self {
        self.meter = meter;
        self
    }

    // unproved(pending #5281)
    async fn read_rows(
        &self,
        cx: TenantContext<'_>,
        request: &RowsRequest,
    ) -> Result<Rows, ConnectorError> {
        let clock = request.clock;
        let chunk = kql::chunk_length(request.chunk_hint, Duration::ZERO, MAX_SPAN);
        let tenant = cx.tenant.label.tenant.clone();
        let joined = self
            .table(cx, clock, request.span, chunk, |part| {
                rows_text(request, clock, part)
            })
            .await?;
        Ok(Rows {
            observations: joined
                .table
                .observations(&request.columns)
                .map_err(|_| unreadable(&tenant))?,
            truncated: joined.extent.truncated(),
            partial: joined.extent.partial(),
            // The API documents no run time.
            run_time: None,
        })
    }

    // unproved(pending #5281)
    async fn read_bins(
        &self,
        cx: TenantContext<'_>,
        request: &BinsRequest,
    ) -> Result<Bins, ConnectorError> {
        let clock = request.clock;
        let chunk = kql::chunk_length(request.chunk_hint, request.bin, MAX_SPAN);
        let tenant = cx.tenant.label.tenant.clone();
        let joined = self
            .table(cx, clock, request.span, chunk, |part| {
                bins_text(request, clock, part)
            })
            .await?;
        Ok(Bins {
            bins: joined
                .table
                .bins(&request.columns)
                .map_err(|_| unreadable(&tenant))?,
            truncated: joined.extent.truncated(),
            partial: joined.extent.partial(),
            // The API documents no run time.
            run_time: None,
        })
    }

    /// The first table of the answer to each chunk of `span`, joined: the
    /// query of a chunk is `build(chunk)`. Stops once [`MAX_ROWS`] are held.
    ///
    /// When the meter is spent on a later chunk the call returns the quota
    /// error (`Inconclusive`, 429): the rows read from the earlier chunks of
    /// that call are dropped, and the executor reports the result as a
    /// `quota_exhausted` lower bound, which already says the count is too low.
    async fn table(
        &self,
        cx: TenantContext<'_>,
        clock: Clock,
        span: TimeWindow,
        chunk: Duration,
        build: impl Fn(TimeWindow) -> Option<String>,
    ) -> Result<Joined, ConnectorError> {
        let mut table = Table::default();
        let oldest = oldest_kept(self.now());
        let parts = chunks(span, chunk);
        let mut read = Parts::new(parts.len());
        for part in parts {
            let text = build(part).ok_or_else(|| unplaceable(&cx.tenant.label.tenant))?;
            let Some(sent) = within_retention(kql::api_span(clock, part), part, oldest) else {
                // Wholly before what Defender keeps: nothing to ask, and the
                // count is a lower bound by what was there.
                read.add(Extent::of(true, false));
                continue;
            };
            let reply = self.query(cx, &text, sent.window).await?;
            let extent = reply.extent.and(Extent::of(sent.clipped, false));
            let mut answered = reply.table;
            if table.columns.is_empty() {
                table.columns = std::mem::take(&mut answered.columns);
            }
            table.rows.append(&mut answered.rows);
            if table.rows.len() >= MAX_LEN {
                table.rows.truncate(MAX_LEN);
                read.add(extent.and(Extent::cut()));
                break;
            }
            read.add(extent);
        }
        Ok(Joined {
            table,
            extent: read.extent(),
        })
    }

    /// One query on the tenant over `span`, answered.
    async fn query(
        &self,
        cx: TenantContext<'_>,
        text: &str,
        span: TimeWindow,
    ) -> Result<Reply, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        for key in [CREDENTIALS.tenant_id, CREDENTIALS.client_id] {
            cx.tenant.secret(key)?;
        }
        entra::source(cx, CREDENTIALS)?;
        let mut body = Object::new();
        body.insert("Query".into(), Json::Str(text.to_owned()));
        body.insert(
            "Timespan".into(),
            Json::Str(format!("{}/{}", utc_z(span.start), utc_z(span.end))),
        );
        let bytes = serde_json::to_vec(&Json::Object(body)).map_err(|_| ConnectorError::Setup {
            platform: PLATFORM.into(),
            tenant: tenant.clone(),
            message: "the backtest's request cannot be written".into(),
        })?;
        let refreshed = AtomicBool::new(false);
        let last = AtomicU16::new(0);
        let pace = self.pace_of(&cx.tenant.label);
        // The connector's own retry would send a 504 again (a ten-minute
        // query, again) and would not pass the pacer: the loop is ours, and
        // each send takes a slot and a place in the window.
        let fetched = cx
            .tenant
            .http
            .retry
            .wait_out(pace.pacer.clock(), cx.cancel, || async {
                loop {
                    match self.send_once(cx, &pace, &bytes).await? {
                        Sent::Done(fetched) => return Ok(Attempt::Done(fetched)),
                        Sent::Limited(status, retry_after) => {
                            last.store(status, Ordering::Relaxed);
                            return Ok(Attempt::RateLimited(retry_after));
                        }
                        // One new token and one resend, through the pacer.
                        Sent::Unauthorized if !refreshed.swap(true, Ordering::Relaxed) => {
                            self.tokens.forget(&cx.tenant.label, SCOPE);
                        }
                        Sent::Unauthorized => {
                            return Err(ConnectorError::authentication(
                                PLATFORM,
                                &tenant,
                                Some(401),
                                format!("Graph refused the token for {tenant} with HTTP 401"),
                            ));
                        }
                    }
                }
            })
            .await?;
        let (answer, elapsed) = match fetched {
            Some(Fetched::Answer(answer, elapsed)) => (answer, elapsed),
            Some(Fetched::Cut(elapsed)) => {
                self.meter.charge(&cx.tenant.label, elapsed);
                return Ok(Reply::cut());
            }
            None => return Err(failure(last.load(Ordering::Relaxed), &tenant)),
        };
        let parsed = answer.json().as_ref().and_then(parse);
        // What the API says the query ran, else how long the request took.
        let ran = parsed
            .as_ref()
            .and_then(|parsed| parsed.executed)
            .unwrap_or(elapsed);
        self.meter.charge(&cx.tenant.label, ran);
        if answer.status != 200 {
            // A limit the server named by its code cuts the chunk, like a 504.
            if answer
                .json()
                .as_ref()
                .is_some_and(|json| cut_by_code(json.get("error")))
            {
                return Ok(Reply::cut());
            }
            return Err(failure(answer.status, &tenant));
        }
        let Some(parsed) = parsed else {
            return Err(ConnectorError::refused(
                PLATFORM,
                &tenant,
                Some(answer.status),
                format!("Graph answered the backtest's query on {tenant} with no result"),
                None,
            ));
        };
        Ok(Reply {
            table: parsed.table,
            extent: parsed.extent,
            cut: false,
        })
    }

    /// One send of the query: a slot and a place in the window, the quota, the
    /// token, the request, and what the status makes of it.
    async fn send_once(
        &self,
        cx: TenantContext<'_>,
        pace: &Pace,
        bytes: &[u8],
    ) -> Result<Sent, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let _slot = tokio::select! {
            slot = pace.slots.acquire() => slot.map_err(|_| ConnectorError::Cancelled)?,
            () = cx.cancel.cancelled() => return Err(ConnectorError::Cancelled),
        };
        pace.pacer.wait(key_of(&tenant), cx.cancel).await?;
        // After the waits: the quota may have been spent while this one stood
        // in line.
        if self.meter.exhausted(&cx.tenant.label) {
            return Err(quota_spent(&tenant));
        }
        let token = self
            .tokens
            .token(&cx.tenant.label, SCOPE, || {
                entra::sign_in_at(cx, &self.endpoints.login, CREDENTIALS, SCOPE)
            })
            .await
            // Entra's own words (its error and description) never reach a
            // result: the class, with fixed text.
            .map_err(|error| match error {
                ConnectorError::Authentication { status, .. } => ConnectorError::authentication(
                    PLATFORM,
                    &tenant,
                    status,
                    format!("Entra ID refused the backtest's credentials for {tenant}"),
                ),
                other => other,
            })?;
        let request = cx
            .http
            .request(crate::transport::Method::POST, &self.endpoints.hunting)
            .header("Accept", "application/json")
            .secret_header("Authorization", format!("Bearer {}", token.expose()))
            .header("Content-Type", "application/json")
            .body(bytes.to_vec())
            .build()
            .map_err(|error| ConnectorError::Setup {
                platform: PLATFORM.into(),
                tenant: tenant.clone(),
                message: error.describe(),
            })?;
        let credentials = crate::answer::Credentials::of(&request);
        let started = std::time::Instant::now();
        let response = match cx.http.send(request, cx.cancel).await {
            Ok(response) => response,
            Err(ConnectorError::Timeout { .. }) => {
                return Ok(Sent::Done(Fetched::Cut(started.elapsed())));
            }
            Err(error) => return Err(error),
        };
        let header = |name: &str| {
            response
                .headers()
                .get(name)
                .and_then(|value| value.to_str().ok())
                .map(str::to_owned)
        };
        let (retry_after, content_type) = (header("retry-after"), header("content-type"));
        let status = response.status().as_u16();
        let body = match cx.http.bytes(response, cx.cancel).await {
            Ok(body) => body,
            Err(ConnectorError::Timeout { .. }) => {
                return Ok(Sent::Done(Fetched::Cut(started.elapsed())));
            }
            Err(error) => return Err(error),
        };
        let elapsed = started.elapsed();
        Ok(match status {
            401 => Sent::Unauthorized,
            // The server's own limit: the rows so far are all there will be.
            504 => Sent::Done(Fetched::Cut(elapsed)),
            // Refused before it ran: no query time was spent.
            408 | 429 | 502 | 503 => Sent::Limited(status, retry_after),
            _ => Sent::Done(Fetched::Answer(
                Answer::new(status, content_type, body, elapsed, &credentials),
                elapsed,
            )),
        })
    }
}

/// The rows of a span's chunks, joined, and whether they are a lower bound.
struct Joined {
    table: Table,
    extent: Extent,
}

/// What one query came to: an answer and how long the request took, or the
/// server's own limit (a `504`, or the request's timeout) after that long,
/// which cuts the chunk short.
enum Fetched {
    Answer(Answer, Duration),
    Cut(Duration),
}

/// What one send of a query came to.
enum Sent {
    /// An answer, or the server's limit.
    Done(Fetched),
    /// Refused for a rate or a gateway: the status and its `Retry-After`.
    Limited(u16, Option<String>),
    /// The token was refused.
    Unauthorized,
}

/// What a query answered, read.
struct Reply {
    table: Table,
    /// `partial`: the answer carries an `error` beside its results.
    /// `truncated`: the rows are a lower bound by a limit, the row cap or the
    /// server's time.
    extent: Extent,
    /// The server's own limit cut the query before it answered: no table at
    /// all.
    cut: bool,
}

impl Reply {
    /// The answer of a query the server's limit cut before it answered.
    fn cut() -> Self {
        Self {
            table: Table::default(),
            extent: Extent::cut(),
            cut: true,
        }
    }
}

/// An advanced hunting answer, read.
struct Parsed {
    table: Table,
    extent: Extent,
    /// The query time the answer reports (`Stats.ExecutionTime`, seconds).
    executed: Option<Duration>,
}

/// A member of `object` under `name`, in either case of its first letter:
/// Graph writes its keys in either.
fn member<'j>(object: &'j Json, name: &str) -> Option<&'j Json> {
    let mut capital = name.to_owned();
    if let Some(first) = capital.get_mut(..1) {
        first.make_ascii_uppercase();
    }
    object
        .get(name)
        .filter(|value| !value.is_null())
        .or_else(|| object.get(&capital).filter(|value| !value.is_null()))
}

/// Seconds as a duration; `None` for a number that is not one.
fn seconds(value: &Json) -> Option<Duration> {
    let seconds = match value {
        Json::Float(seconds) => *seconds,
        #[expect(
            clippy::cast_precision_loss,
            reason = "a query's seconds are far below 2^53"
        )]
        Json::Int(seconds) => *seconds as f64,
        #[expect(
            clippy::cast_precision_loss,
            reason = "a query's seconds are far below 2^53"
        )]
        Json::UInt(seconds) => *seconds as f64,
        _ => return None,
    };
    Duration::try_from_secs_f64(seconds).ok()
}

/// What an advanced hunting answer holds: its schema as columns (by name) and
/// its results as rows; `None` when it holds neither or its results are not a
/// list.
fn parse(answer: &Json) -> Option<Parsed> {
    let schema = member(answer, "schema");
    let results = member(answer, "results");
    if schema.is_none() && results.is_none() {
        return None;
    }
    let results: &[Json] = match results {
        Some(Json::Array(results)) => results,
        Some(_) => return None,
        None => &[],
    };
    let mut columns: Vec<String> = match schema {
        Some(Json::Array(schema)) => schema
            .iter()
            .filter_map(|column| member(column, "name").and_then(Json::as_str))
            .map(str::to_owned)
            .collect(),
        _ => Vec::new(),
    };
    if columns.is_empty()
        && let Some(Json::Object(first)) = results.first()
    {
        columns = first.keys().cloned().collect();
    }
    let rows: Vec<Vec<Json>> = results
        .iter()
        .filter(|row| matches!(row, Json::Object(_)))
        .map(|row| {
            columns
                .iter()
                .map(|name| row.get(name).cloned().unwrap_or(Json::Null))
                .collect()
        })
        .collect();
    let error = member(answer, "error");
    let executed = member(answer, "stats")
        .and_then(|stats| member(stats, "executionTime"))
        .and_then(seconds);
    Some(Parsed {
        extent: Extent::of(
            !crate::completeness::error_beside_rows(error).is_complete(),
            rows.len() >= MAX_LEN || cut_by_code(error),
        ),
        table: Table { columns, rows },
        executed,
    })
}

/// The codes of an `error` member: its own, those of `innererror` and those of
/// `details`, lower-cased. Only codes, never a message.
fn error_codes(error: &Json) -> Vec<String> {
    let mut codes = Vec::new();
    let mut take = |value: Option<&Json>| {
        if let Some(code) = value.and_then(Json::as_str) {
            codes.push(code.to_lowercase());
        }
    };
    take(error.get("code"));
    take(error.get("innererror").and_then(|inner| inner.get("code")));
    if let Some(Json::Array(details)) = error.get("details") {
        for detail in details {
            take(detail.get("code"));
        }
    }
    codes
}

/// Whether an `error` member names the server's own time limit by a code.
fn cut_by_code(error: Option<&Json>) -> bool {
    error.is_some_and(|error| {
        error_codes(error)
            .iter()
            .any(|code| TIMEOUT_CODES.contains(&code.as_str()))
    })
}

/// The start of what advanced hunting keeps, counted back from `now`.
fn oldest_kept(now: Timestamp) -> Timestamp {
    now.checked_sub(jiff::SignedDuration::from_hours(24 * MAX_LOOKBACK_DAYS))
        .unwrap_or(now)
}

/// A span to send, and whether Defender's retention clipped what it was asked
/// for.
#[derive(Debug, PartialEq, Eq)]
struct Sendable {
    window: TimeWindow,
    clipped: bool,
}

/// The API's time filter for a chunk: `api` (the chunk, and for an ingest clock
/// a day before it) never earlier than `oldest`, which Graph refuses. `part` is
/// the chunk itself: it is `clipped` only when its own start was before what
/// is kept, not when the lag's day was. `None` when nothing of the chunk is
/// kept.
fn within_retention(api: TimeWindow, part: TimeWindow, oldest: Timestamp) -> Option<Sendable> {
    if part.end <= oldest {
        return None;
    }
    Some(Sendable {
        window: TimeWindow {
            start: api.start.max(oldest),
            end: api.end,
        },
        clipped: part.start < oldest,
    })
}

/// The row query for `request`'s text on `clock` over `span`; `None` when the
/// ingest clock cannot be placed in the text.
pub fn rows_text(request: &RowsRequest, clock: Clock, span: TimeWindow) -> Option<String> {
    kql::rows_text(request, EVENT_COLUMN, clock, span)
}

/// The count query for `request`'s text on `clock` over `span`; `None` as
/// [`rows_text`].
pub fn bins_text(request: &BinsRequest, clock: Clock, span: TimeWindow) -> Option<String> {
    kql::bins_text(request, EVENT_COLUMN, clock, span)
}

/// What a query that did not answer `200` says: the class and the status,
/// fixed text. A `403` is the app registration's permission, not the query
/// (the tenant's failure); a 5xx, a 408 or a 429 still there after the
/// resends says nothing about the query; any other status is a refusal of
/// the query.
fn failure(status: u16, tenant: &str) -> ConnectorError {
    if status == 403 {
        return ConnectorError::authentication(
            PLATFORM,
            tenant,
            Some(403),
            format!(
                "Graph refused the backtest's query with HTTP 403 on {tenant}: the app \
                 registration needs ThreatHunting.Read.All"
            ),
        );
    }
    if crate::error::is_inconclusive(status) {
        ConnectorError::inconclusive(
            PLATFORM,
            tenant,
            status,
            format!("Graph answered HTTP {status} to the backtest's query on {tenant}"),
            None,
        )
    } else {
        ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(status),
            format!("Graph refused the backtest's query with HTTP {status} on {tenant}"),
            None,
        )
    }
}

/// The backtest's share of the tenant's query time is spent: a `429`, which the
/// executor reads as `quota_exhausted`.
fn quota_spent(tenant: &str) -> ConnectorError {
    ConnectorError::inconclusive(
        PLATFORM,
        tenant,
        429,
        format!(
            "the backtest's share of the advanced hunting query time of {tenant} is spent: no \
             more is sent"
        ),
        None,
    )
}

/// What a rule whose query the ingest clock cannot be placed in says: it does
/// not parse, or holds no query.
fn unplaceable(tenant: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!(
            "the backtest cannot place the ingestion-time filter in the rule's query on {tenant}: it does not parse or holds no query"
        ),
        None,
    )
}

/// What a row without a readable time says.
fn unreadable(tenant: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!(
            "Graph answered the backtest's query on {tenant} with a row that has no readable time"
        ),
        None,
    )
}

impl Backtester for DefenderBacktest {
    fn limits(&self) -> Limits {
        Limits {
            max_span: MAX_SPAN,
            max_rows: MAX_ROWS,
            native_chunk: None,
            concurrency: CONCURRENCY,
            per_minute: u32::try_from(PACED_REQUESTS).ok(),
            request_timeout: QUERY_TIMEOUT + REQUEST_MARGIN,
        }
    }

    /// Advanced hunting keeps 30 days (a longer retention of an eligible
    /// licence is not assumed): a constant, asked of no one.
    fn retention<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        _now: Timestamp,
        _sources: &'a [String],
    ) -> BoxFuture<'a, Result<Option<Duration>, ConnectorError>> {
        Box::pin(async { Ok(Some(MAX_SPAN)) })
    }

    fn rows<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a RowsRequest,
    ) -> BoxFuture<'a, Result<Rows, ConnectorError>> {
        Box::pin(self.read_rows(cx, request))
    }

    fn bins<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a BinsRequest,
    ) -> BoxFuture<'a, Result<Bins, ConnectorError>> {
        Box::pin(self.read_bins(cx, request))
    }

    fn source_events<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a SourceRequest,
    ) -> BoxFuture<'a, Result<SourceEvents, ConnectorError>> {
        Box::pin(async move {
            let tenant = cx.tenant.label.tenant.clone();
            if request.language != LanguageId::Kql || request.filter.count_query.trim().is_empty() {
                return Err(ConnectorError::refused(
                    PLATFORM,
                    &tenant,
                    None,
                    format!("the backtest has no KQL count query for the sources on {tenant}"),
                    None,
                ));
            }
            let text = kql::open(&request.filter.count_query);
            let Some(sent) = within_retention(request.span, request.span, oldest_kept(self.now()))
            else {
                return Ok(SourceEvents {
                    events: 0,
                    partial: true,
                });
            };
            let reply = self.query(cx, text, sent.window).await?;
            // A query the server cut has no count at all, and a clipped span or
            // a partial answer holds the count of what was read.
            if reply.cut {
                return Ok(SourceEvents {
                    events: 0,
                    partial: true,
                });
            }
            let events = kql::count_of(&reply.table).map_err(|_| unreadable(&tenant))?;
            Ok(SourceEvents {
                events,
                partial: reply.extent.lower_bound() || sent.clipped,
            })
        })
    }

    fn native<'a>(
        &'a self,
        cx: TenantContext<'a>,
        _request: &'a NativeRequest,
    ) -> BoxFuture<'a, Result<NativeAlerts, ConnectorError>> {
        let tenant = cx.tenant.label.tenant.clone();
        Box::pin(async move {
            Err(ConnectorError::refused(
                PLATFORM,
                &tenant,
                None,
                format!("Microsoft Defender has no native backtest to run on {tenant}"),
                None,
            ))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn json(text: &str) -> Json {
        serde_json::from_str(text).unwrap()
    }

    fn at(text: &str) -> Timestamp {
        text.parse().unwrap()
    }

    fn window(from: &str, to: &str) -> TimeWindow {
        TimeWindow {
            start: at(from),
            end: at(to),
        }
    }

    #[test]
    fn a_member_is_found_in_either_case_and_null_is_not_there() {
        let object = json(r#"{"schema":[1],"Results":[2],"Stats":null,"stats":{"a":1},"x":null}"#);
        assert_eq!(member(&object, "schema"), Some(&json("[1]")));
        assert_eq!(member(&object, "results"), Some(&json("[2]")));
        assert_eq!(member(&object, "stats"), Some(&json(r#"{"a":1}"#)));
        assert_eq!(member(&object, "x"), None);
        assert_eq!(member(&object, "missing"), None);
        assert_eq!(
            member(&json(r#"{"Stats":{"a":2}}"#), "stats"),
            Some(&json(r#"{"a":2}"#))
        );
    }

    #[test]
    fn seconds_are_a_duration_or_nothing() {
        assert_eq!(
            seconds(&Json::Float(1.5)),
            Some(Duration::from_millis(1500))
        );
        assert_eq!(seconds(&Json::Int(2)), Some(Duration::from_secs(2)));
        assert_eq!(seconds(&Json::UInt(3)), Some(Duration::from_secs(3)));
        assert_eq!(seconds(&Json::Int(0)), Some(Duration::ZERO));
        assert_eq!(seconds(&Json::Int(-1)), None);
        assert_eq!(seconds(&Json::Float(-0.5)), None);
        assert_eq!(seconds(&Json::Str("4".into())), None);
        assert_eq!(seconds(&Json::Null), None);
    }

    #[test]
    fn an_answer_with_neither_schema_nor_results_or_with_results_that_are_no_list_is_not_read() {
        assert!(parse(&json("{}")).is_none());
        assert!(parse(&json(r#"{"@odata.context":"x"}"#)).is_none());
        assert!(parse(&json(r#"{"results":5}"#)).is_none());
        assert!(parse(&json(r#"{"schema":[],"results":"x"}"#)).is_none());
        // a schema alone is an empty answer
        let empty = parse(&json(r#"{"schema":[{"name":"a"}]}"#)).unwrap();
        assert_eq!(empty.table.columns, ["a"]);
        assert!(empty.table.rows.is_empty());
    }

    #[test]
    fn the_rows_are_the_schemas_columns_in_its_order_and_missing_cells_are_null() {
        let parsed = parse(&json(
            r#"{"schema":[{"name":"b"},{"Name":"a"},{"type":"x"},{"name":"c"}],
                "results":[{"a":1,"b":2,"z":9},"not a row",{"b":3}]}"#,
        ))
        .unwrap();
        assert_eq!(parsed.table.columns, ["b", "a", "c"]);
        assert_eq!(
            parsed.table.rows,
            [
                vec![Json::Int(2), Json::Int(1), Json::Null],
                vec![Json::Int(3), Json::Null, Json::Null],
            ]
        );
        assert!(!parsed.extent.partial() && !parsed.extent.truncated());
        assert_eq!(parsed.executed, None);
    }

    #[test]
    fn with_no_schema_the_columns_are_the_first_rows_keys() {
        let parsed = parse(&json(r#"{"results":[{"x":1,"y":2},{"y":3}]}"#)).unwrap();
        assert_eq!(parsed.table.columns, ["x", "y"]);
        assert_eq!(parsed.table.rows[1], [Json::Null, Json::Int(3)]);
    }

    #[test]
    fn the_stats_say_how_long_the_query_ran() {
        let parsed = parse(&json(r#"{"results":[],"stats":{"ExecutionTime":2.5}}"#)).unwrap();
        assert_eq!(parsed.executed, Some(Duration::from_millis(2500)));
        let lower = parse(&json(r#"{"results":[],"stats":{"executionTime":1}}"#)).unwrap();
        assert_eq!(lower.executed, Some(Duration::from_secs(1)));
        let none = parse(&json(r#"{"results":[],"stats":{"other":1}}"#)).unwrap();
        assert_eq!(none.executed, None);
    }

    #[test]
    fn the_row_cap_is_a_cut_at_the_cap_and_not_one_below_it() {
        let many = |count: usize| {
            let rows = vec![r#"{"a":1}"#; count].join(",");
            parse(&json(&format!(
                r#"{{"schema":[{{"name":"a"}}],"results":[{rows}]}}"#
            )))
            .unwrap()
        };
        assert!(!many(MAX_LEN - 1).extent.truncated());
        assert!(many(MAX_LEN).extent.truncated());
        assert!(many(MAX_LEN + 1).extent.truncated());
    }

    #[test]
    fn an_error_beside_results_is_partial_and_only_a_timeout_code_truncates() {
        let part =
            |error: &str| parse(&json(&format!(r#"{{"results":[],"error":{error}}}"#))).unwrap();
        let null = part("null");
        assert!(!null.extent.partial() && !null.extent.truncated());
        let words = part(
            r#"{"code":"PartialError","message":"timeout exceeded","details":[{"code":"EngineError","message":"timed out"}]}"#,
        );
        assert!(words.extent.partial() && !words.extent.truncated());
        for error in [
            r#"{"code":"Timeout"}"#,
            r#"{"code":"RequestTimeout"}"#,
            r#"{"code":"GATEWAYTIMEOUT"}"#,
            r#"{"code":"QueryTimeout"}"#,
            r#"{"code":"PartialError","details":[{"code":"EngineError"},{"code":"QueryExecutionTimeout"}]}"#,
            r#"{"code":"BadRequest","innererror":{"code":"Timeout"}}"#,
        ] {
            let cut = part(error);
            assert!(cut.extent.partial() && cut.extent.truncated(), "{error}");
        }
    }

    #[test]
    fn a_code_is_a_timeout_only_by_the_list_never_by_containing_a_word() {
        assert!(!cut_by_code(None));
        assert!(!cut_by_code(Some(&json(
            r#"{"code":"TimeoutExpiredInQueue"}"#
        ))));
        assert!(!cut_by_code(Some(&json(
            r#"{"code":"BadRequest","message":"Timeout"}"#
        ))));
        assert!(!cut_by_code(Some(&json(r#"{}"#))));
        for code in TIMEOUT_CODES {
            assert!(
                cut_by_code(Some(&json(&format!(r#"{{"code":"{code}"}}"#)))),
                "{code}"
            );
        }
    }

    #[test]
    fn retention_is_thirty_days_back_from_now() {
        assert_eq!(
            oldest_kept(at("2026-12-14T00:00:00Z")),
            at("2026-11-14T00:00:00Z")
        );
    }

    #[test]
    fn a_chunk_is_clipped_at_the_oldest_and_partial_only_when_its_own_start_is_before_it() {
        let oldest = at("2026-11-14T00:00:00Z");
        let part = window("2026-11-14T00:00:00Z", "2026-11-15T00:00:00Z");
        // starts on the oldest: kept as it is, not clipped
        assert_eq!(
            within_retention(part, part, oldest),
            Some(Sendable {
                window: part,
                clipped: false
            })
        );
        // one second before: clipped to the oldest
        let early = window("2026-11-13T23:59:59Z", "2026-11-15T00:00:00Z");
        assert_eq!(
            within_retention(early, early, oldest),
            Some(Sendable {
                window: part,
                clipped: true
            })
        );
        // the lag's day (the API's span) before the oldest is clipped, not partial
        let lagged = window("2026-11-13T00:00:00Z", "2026-11-15T00:00:00Z");
        assert_eq!(
            within_retention(lagged, part, oldest),
            Some(Sendable {
                window: part,
                clipped: false
            })
        );
        // a chunk later than the oldest keeps its own start
        let later = window("2026-11-20T00:00:00Z", "2026-11-21T00:00:00Z");
        assert_eq!(
            within_retention(later, later, oldest).map(|sent| sent.window.start),
            Some(later.start)
        );
        // ending on the oldest: nothing of it is kept; a second later: something
        let before = window("2026-11-01T00:00:00Z", "2026-11-14T00:00:00Z");
        assert_eq!(within_retention(before, before, oldest), None);
        let barely = window("2026-11-01T00:00:00Z", "2026-11-14T00:00:01Z");
        assert!(within_retention(barely, barely, oldest).is_some());
    }

    #[test]
    fn a_failure_is_the_class_and_status_with_fixed_text() {
        assert_eq!(
            failure(429, "soc").to_string(),
            "Graph answered HTTP 429 to the backtest's query on soc"
        );
        for status in [408, 429, 500, 502, 599] {
            assert!(
                matches!(failure(status, "soc"), ConnectorError::Inconclusive { status: s, .. } if s == status),
                "{status}"
            );
        }
        for status in [400, 404, 409, 499] {
            assert!(
                matches!(failure(status, "soc"), ConnectorError::Refused { .. }),
                "{status}"
            );
        }
        assert!(matches!(
            failure(403, "soc"),
            ConnectorError::Authentication { .. }
        ));
        assert_eq!(
            failure(404, "soc").to_string(),
            "Graph refused the backtest's query with HTTP 404 on soc"
        );
    }

    #[test]
    fn the_spent_quota_is_a_429_the_executor_reads_as_quota_exhausted() {
        let error = quota_spent("soc");
        assert!(matches!(
            error,
            ConnectorError::Inconclusive {
                status: 429,
                detail: None,
                ..
            }
        ));
        assert_eq!(
            error.to_string(),
            "the backtest's share of the advanced hunting query time of soc is spent: no more is sent"
        );
    }

    #[test]
    fn the_bounds_are_the_vendors_with_their_margins() {
        assert_eq!(MAX_SPAN, Duration::from_hours(720));
        assert_eq!(MAX_ROWS, 100_000);
        assert_eq!(MAX_LEN, 100_000);
        assert_eq!(HOURLY_QUERY_BUDGET * HEADROOM, HOURLY_QUERY_TIME);
        assert_eq!(QUERY_TIME_BUDGET * HEADROOM, DAILY_QUERY_TIME);
        assert_eq!(HOURLY_QUERY_TIME, Duration::from_mins(10));
        assert_eq!(DAILY_QUERY_TIME, Duration::from_hours(3));
        assert_eq!(PACED_REQUESTS, 30);
        assert_eq!(Endpoints::default().hunting, HUNTING_QUERY_ENDPOINT);
    }

    #[test]
    fn a_meter_prints_its_limits_and_never_what_a_tenant_spent() {
        let meter = Meter::new(Duration::from_secs(90), Duration::from_mins(15));
        assert_eq!(format!("{meter:?}"), "Meter { limits: [(90s, 900s)], .. }");
    }
}
