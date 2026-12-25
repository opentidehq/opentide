//! Datadog's backtester (`specs/backtest.md`, Platforms; issue 11i of epic
//! #3632): **estimated**. Datadog Cloud SIEM folds matches into an open
//! signal for as long as they keep arriving within `keep_alive`, so the
//! backtest counts the logs a rule's queries match per `detection.window` and
//! per `group_by`, and the simulator applies the case conditions and the
//! signal model to those counts. This file only fetches; it never counts
//! signals.
//!
//! # What is read
//!
//! Everything is `POST /api/v2/logs/analytics/aggregate` (Logs Aggregate), the
//! rule's query text **as the rule sends it** in `filter.query`: it is never
//! rewritten, so what the tenant matches is what the rule matches. A request
//! is one `compute` (`count`), so the answer's count is the compute named
//! `c0`, read by that name and nothing else.
//!
//! - [`Backtester::bins`]: a `timeseries` compute at `interval = bin` (the
//!   rule's `detection.window`), one `group_by` facet per model column.
//! - [`Backtester::rows`]: the same at one minute, one [`Observation`] for each
//!   (minute, group) that matched. Datadog's aggregate carries counts, not
//!   events, so a row has the resolution of a minute and one row stands for
//!   every event of its group in that minute: enough for a `new_value` rule
//!   (the first time a value is seen) and for a sequence (per entity, the
//!   steps in order within `within`), not for a count.
//! - [`Backtester::source_events`]: a `total` compute over the rule's source
//!   filter **alone** (its `index:` and `source:` terms), never its detection
//!   logic, summed over the span. The query is the request's `count_query`,
//!   which `opentide_analysis::backtest::source_filter` writes off the Datadog
//!   search syntax tree and sends as it is; a blank one, which would count
//!   every log, is refused, and a rule whose source cannot be told has none:
//!   the answer is "cannot say", never `0`.
//! - [`Backtester::retention`]: `GET /api/v1/logs/config/indexes`, the longest
//!   `num_retention_days` plus `num_flex_logs_retention_days` of the tenant's
//!   indexes: an upper bound for the rule's own index, which a query does not
//!   name. When the tenant cannot be asked (the application key lacks the
//!   index-configuration scope, `403`, or the answer names no retention) the
//!   retention is **unknown** (`None`), never a guess: the documented 12 to 15
//!   months, by tier, is a floor of what Datadog keeps, not what this tenant's
//!   index does, and a tenant with a short retention must not be planned as
//!   fully covered.
//! - [`Backtester::native`] is the historical job of `datadog_jobs.rs` (11j),
//!   which a tenant must opt in to (`native_jobs`); without that it is refused
//!   and sends nothing.
//!
//! # Windows
//!
//! A span is cut at the multiples of the chunk length since the epoch (a
//! multiple of the bin, at most [`MAX_SPAN`]) so a bin is never split. A
//! request asks `[start, end)`: `to` is `end` less a millisecond (Datadog's
//! `to` is **assumed inclusive**, unverified), so a count over adjacent chunks
//! counts an event at their boundary once. A bucket is kept only when its start
//! is inside the chunk's window: a bucket at `end` belongs to the next chunk,
//! and one that begins before `start` (a span that starts inside a bin, if the
//! tenant aligns bins to the clock) is dropped and the answer is `partial`.
//!
//! # Lower bounds
//!
//! An answer is never a complete count when it is not complete:
//!
//! - `meta.status` other than `done` is `partial`, and `timeout` is also
//!   `truncated` (Datadog answers a query it ran out of time for with what it
//!   has); any entry in `meta.warnings` (an index that does not exist, say) is
//!   `partial`. These are read by field, never by the words of a message.
//! - A chunk the server or the request's own timeout cuts (`408`, `502`,
//!   `503`, `504`, no answer within [`AGGREGATE_WAIT`]) is **not sent again**
//!   (a long query would run again) and is `truncated`; the other chunks are
//!   still read. When no chunk answers at all the result is
//!   [`ConnectorError::Inconclusive`]: there are no counts.
//! - A `group_by` facet is asked for at most [`GROUP_LIMIT`] values (100 when
//!   there are several facets, Datadog's own bound): a chunk that fills it may
//!   have dropped the rarest groups and is `truncated`.
//! - More than [`MAX_ROWS`] points is `truncated`.
//!
//! # Time and the request's wait
//!
//! The client waits [`AGGREGATE_WAIT`] for an answer
//! ([`Limits::request_timeout`]), longer than the wait Datadog's gateway allows
//! a query, so the tenant's own read timeout never cuts a query the server is
//! still running. The executor builds the tenant's transport with it
//! ([`backtest_connection`](crate::backtest_connection)); no request sets a
//! timeout of its own, which could not lengthen the transport's per-read limit
//! (the tenant's connect and read timeouts together).
//!
//! # Pace and retries
//!
//! [`Pace`]: two queries at a time and 250 requests an hour per tenant: Logs
//! Aggregate is limited to a few hundred requests an hour per organisation
//! (documented, unverified), shared with production. Every send takes a slot
//! (the wait ends with the run's cancellation) and a place in the window. A
//! `429` is the only answer that is sent again, by this file's own loop on the
//! pacer, honouring `Retry-After` or, as Datadog sends it, `X-RateLimit-Reset`
//! (at most two minutes, and the command's timeout cancels the wait); none is
//! `.idempotent()`, so the transport never resends. One still limited after
//! [`MAX_RATE_LIMITED`] resends is [`ConnectorError::Inconclusive`] (429).
//!
//! # What a failure says
//!
//! The error class and the HTTP status with fixed text, never the vendor's
//! message (drift's rule, `docs/cli/drift.md`, "What a report prints"). Error
//! kinds come from the status and the answer's fields. A refused key (`401`,
//! `403`) is [`ConnectorError::Authentication`]; an unset `api_key` or
//! `app_key` is the tenant's [`ConnectorError::MissingCredential`], before any
//! request: both are `unreachable` for the executor, never exit 2.
//!
//! # Least privilege
//!
//! The application key needs `logs_read_data` (Logs Aggregate) and, for the
//! retention, `logs_read_config`; without the second the retention is the
//! floor. It needs no Cloud SIEM scope: no rule, signal or job is read or
//! written.
//!
//! Read-only: `FORBIDDEN` lists what this file must never name and
//! `tests/backtest_read_only.rs` holds it to that.

use std::collections::BTreeSet;
use std::sync::Arc;
use std::time::Duration;

use jiff::Timestamp;
use opentide_compile::backtest::Observation;
use opentide_core::LanguageId;
use serde_json::{Value, json};
use tokio::sync::Semaphore;

use super::extent::{Extent, Parts};
use super::{
    Backtester, Bin, Bins, BinsRequest, Limits, NativeAlerts, NativeRequest, Rows, RowsRequest,
    SourceEvents, SourceRequest,
};
use crate::Secret;
use crate::answer::Answer;
use crate::connector::{BoxFuture, TenantContext, TimeWindow};
use crate::datadog::{DEFAULT_RATE_LIMIT_WAIT, MAX_RATE_LIMITED, PLATFORM, base_url};
use crate::error::ConnectorError;
use crate::pace::{Clock as WaitClock, Pacer};
use crate::retry::{Attempt, RetryPolicy};
use crate::run_time::{self, Total};
use crate::transport::{Method, Request};

/// What this file's code must not contain: the names of the platform's write
/// endpoints. Read by `tests/backtest_read_only.rs`; the strings inside this
/// constant are not checked against themselves.
pub(crate) const FORBIDDEN: &[&str] = &[
    // The Cloud SIEM API as a whole: security-monitoring rule create, update and delete
    // (`/api/v2/security_monitoring/rules`), the rule validation, signal state, assignee and
    // incident writes. A backtest sends the rule's query to Logs Aggregate and never reads or
    // writes the rule or its signals.
    "security_monitoring",
    // The connector's helpers that send a rule's create, replace and delete.
    "deploy_rule",
    "RuleDeploy",
    "RULES_PATH",
    "VALIDATION_PATH",
    // Datadog `POST /api/v2/siem-historical-detections/jobs`, which only `native_jobs` allows
    // (11j adds its entry to `ALLOWED_WRITES`).
    "siem-historical-detections",
    // A read is a `POST` (Logs Aggregate) or a `GET`; these verbs are never one.
    "Method::PUT",
    "Method::DELETE",
    "Method::PATCH",
];

/// Logs Aggregate: the one endpoint the counts come from.
pub const AGGREGATE_PATH: &str = "/api/v2/logs/analytics/aggregate";

/// The indexes of the tenant and their retention: a read.
const INDEXES_PATH: &str = "/api/v1/logs/config/indexes";

/// How long the client waits for one aggregate: longer than any wait the
/// server and its gateway allow a query, so a long query is the server's
/// `504` or `timeout` (a `truncated` chunk) and not the tenant's read timeout.
pub const AGGREGATE_WAIT: Duration = Duration::from_secs(90);

/// The longest span one aggregate covers, and a chunk of a span.
pub const MAX_SPAN: Duration = Duration::from_hours(7 * 24);

/// The most points (bins, or rows) one backtest answer holds before it is
/// `truncated`.
pub const MAX_ROWS: u64 = 500_000;

/// The most values asked of a `group_by` facet when it is the only one.
pub const GROUP_LIMIT: u32 = 1_000;

/// The most values asked of a facet when there are several (Datadog's bound).
pub const MULTI_GROUP_LIMIT: u32 = 100;

/// The interval a row query reads at.
const ROW_INTERVAL: Duration = Duration::from_mins(1);

/// The most pages one chunk follows the cursor for: no cursor loop can hold a
/// run.
const MAX_PAGES: u32 = 1_000;

/// The queries in flight at once, below Datadog's and shared with production.
pub const CONCURRENCY: u32 = 2;

/// The requests paced per [`PACE_WINDOW`], below the vendor's limit.
pub const PACED_REQUESTS: usize = 250;

/// The window [`PACED_REQUESTS`] are counted over.
pub const PACE_WINDOW: Duration = Duration::from_hours(1);

/// The name of the one compute a request asks for: Datadog names the computes
/// of an answer `c0`, `c1`, ... in the order they were asked.
const COUNT: &str = "c0";

/// How fast a backtest may query: queries in flight, and requests per window.
pub struct Pace {
    pub(super) pacer: Pacer,
    pub(super) slots: Semaphore,
    clock: Arc<dyn WaitClock>,
}

impl std::fmt::Debug for Pace {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Pace").finish_non_exhaustive()
    }
}

impl Pace {
    /// `requests` per `window` and `slots` at once, on `clock`.
    pub fn new(requests: usize, window: Duration, slots: usize, clock: Arc<dyn WaitClock>) -> Self {
        Self {
            pacer: Pacer::with_clock(requests, window, Arc::clone(&clock)),
            slots: Semaphore::new(slots),
            clock,
        }
    }

    /// The clock the pace waits on, which a job's polls wait on too (11j).
    pub(super) fn clock(&self) -> &dyn WaitClock {
        self.pacer.clock()
    }

    /// The clock, to build another pace on it.
    pub(super) fn shared_clock(&self) -> Arc<dyn WaitClock> {
        Arc::clone(&self.clock)
    }
}

/// The Datadog backtester: sends to the tenant's Logs Aggregate.
#[derive(Clone, Debug)]
pub struct DatadogBacktest {
    pub(super) pace: Arc<Pace>,
    /// The historical jobs (11j): the tenants that allow them (none until
    /// [`Backtester::configure`] says so), their pace and their tasks.
    pub(super) jobs: Arc<super::datadog_jobs::Jobs>,
    /// The most points an answer holds before it is `truncated`.
    cap: usize,
}

impl DatadogBacktest {
    /// A backtester at the vendor's pace, waiting on `clock`.
    pub fn new(clock: Arc<dyn WaitClock>) -> Self {
        Self::paced(Pace::new(
            PACED_REQUESTS,
            PACE_WINDOW,
            CONCURRENCY as usize,
            clock,
        ))
    }

    /// A backtester at `pace` (a test's).
    pub fn paced(pace: Pace) -> Self {
        let jobs = super::datadog_jobs::Jobs::new(Pace::new(
            PACED_REQUESTS,
            PACE_WINDOW,
            super::datadog_jobs::JOB_CONCURRENCY,
            pace.shared_clock(),
        ));
        Self {
            pace: Arc::new(pace),
            jobs: Arc::new(jobs),
            cap: usize::try_from(MAX_ROWS).unwrap_or(usize::MAX),
        }
    }

    /// The same backtester with `pace` for the job endpoints (a test's).
    #[doc(hidden)]
    #[must_use]
    pub fn with_job_pace(mut self, pace: Pace) -> Self {
        self.jobs = Arc::new(super::datadog_jobs::Jobs::new(pace));
        self
    }

    /// The same backtester waiting `wait` in `settle` (a test's).
    #[doc(hidden)]
    #[must_use]
    pub fn with_settle_wait(self, wait: Duration) -> Self {
        self.jobs.set_settle_wait(wait);
        self
    }

    /// The same backtester naming its jobs with `run` (a test's): by default
    /// every job gets a unique name of its own.
    #[doc(hidden)]
    #[must_use]
    pub fn with_run_id(self, run: &str) -> Self {
        self.jobs.set_run_id(run);
        self
    }

    /// The same backtester holding at most `rows` points (a test's).
    #[must_use]
    pub fn capped(mut self, rows: usize) -> Self {
        self.cap = rows;
        self
    }
}

impl Backtester for DatadogBacktest {
    fn limits(&self) -> Limits {
        Limits {
            max_span: MAX_SPAN,
            max_rows: MAX_ROWS,
            native_chunk: Some(super::datadog_jobs::JOB_CHUNK),
            concurrency: CONCURRENCY,
            per_minute: Some(4),
            request_timeout: AGGREGATE_WAIT,
        }
    }

    fn retention<'a>(
        &'a self,
        cx: TenantContext<'a>,
        _now: Timestamp,
        _sources: &'a [String],
    ) -> BoxFuture<'a, Result<Option<Duration>, ConnectorError>> {
        Box::pin(self.retention_of(cx))
    }

    fn rows<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a RowsRequest,
    ) -> BoxFuture<'a, Result<Rows, ConnectorError>> {
        Box::pin(self.rows_of(cx, request))
    }

    fn bins<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a BinsRequest,
    ) -> BoxFuture<'a, Result<Bins, ConnectorError>> {
        Box::pin(self.bins_of(cx, request))
    }

    fn source_events<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a SourceRequest,
    ) -> BoxFuture<'a, Result<SourceEvents, ConnectorError>> {
        Box::pin(self.source_events_of(cx, request))
    }

    fn native<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a NativeRequest,
    ) -> BoxFuture<'a, Result<NativeAlerts, ConnectorError>> {
        Box::pin(self.native_of(cx, request))
    }

    fn configure(&self, tenant: &crate::tenant::Tenant, settings: &crate::tenant::Backtest) {
        self.jobs.configure(&tenant.label, *settings);
    }

    fn settle(&self) -> BoxFuture<'_, Vec<String>> {
        Box::pin(self.settle_jobs())
    }
}

// ---- errors ----

/// A refusal of the backtester's own, in fixed words.
pub(super) fn refusal(tenant: &str, message: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!("{message} (on {tenant})"),
        None,
    )
}

/// What a query that did not answer `200` says: the class and the status,
/// fixed text.
pub(super) fn failure(status: u16, tenant: &str, what: &str) -> ConnectorError {
    match status {
        401 | 403 => ConnectorError::authentication(
            PLATFORM,
            tenant,
            Some(status),
            format!("Datadog refused the credential for the {what} on {tenant} (HTTP {status})"),
        ),
        status if crate::error::is_inconclusive(status) => ConnectorError::inconclusive(
            PLATFORM,
            tenant,
            status,
            format!("Datadog answered the {what} on {tenant} with HTTP {status}"),
            None,
        ),
        status => ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(status),
            format!("Datadog refused the {what} on {tenant} (HTTP {status})"),
            None,
        ),
    }
}

/// An answer that is not the shape the API documents.
pub(super) fn unreadable(tenant: &str, what: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!("Datadog's answer to the {what} on {tenant} has no count that can be read"),
        None,
    )
}

/// No chunk of a query answered: no counts at all.
pub(super) fn no_counts(tenant: &str, status: u16, what: &str) -> ConnectorError {
    ConnectorError::inconclusive(
        PLATFORM,
        tenant,
        status,
        format!("Datadog gave no answer to the {what} on {tenant} (HTTP {status})"),
        None,
    )
}

// ---- keys and requests ----

/// The tenant's site and keys, checked before anything is sent.
pub(super) struct Keys<'a> {
    base: String,
    api: &'a Secret,
    app: &'a Secret,
}

impl<'a> Keys<'a> {
    /// The keys of `cx`: an unset one is the tenant's missing-credential
    /// error, so nothing is sent.
    pub(super) fn of(cx: TenantContext<'a>) -> Result<Self, ConnectorError> {
        let api = cx.tenant.secret("api_key")?;
        let app = cx.tenant.secret("app_key")?;
        let base = base_url(cx).map_err(|error| ConnectorError::Setup {
            platform: PLATFORM.to_owned(),
            tenant: cx.tenant.label.tenant.clone(),
            message: error.to_string(),
        })?;
        Ok(Self { base, api, app })
    }
}

/// `at` as the API takes it: UTC with milliseconds.
fn utc(at: Timestamp) -> String {
    TimeWindow::utc_z(at)
}

/// The last instant a window asks for: a millisecond before its end, since
/// the API's `to` is taken as inclusive.
fn last_instant(window: TimeWindow) -> Timestamp {
    window
        .end
        .checked_sub(jiff::SignedDuration::from_millis(1))
        .unwrap_or(window.end)
}

/// How a duration is written as a Logs Aggregate interval (`5m`, `1h`, `1d`);
/// `None` for one that is zero or not whole seconds.
fn interval_text(bin: Duration) -> Option<String> {
    let seconds = bin.as_secs();
    if seconds == 0 || bin.subsec_nanos() != 0 {
        return None;
    }
    Some(if seconds.is_multiple_of(86_400) {
        format!("{}d", seconds / 86_400)
    } else if seconds.is_multiple_of(3_600) {
        format!("{}h", seconds / 3_600)
    } else if seconds.is_multiple_of(60) {
        format!("{}m", seconds / 60)
    } else {
        format!("{seconds}s")
    })
}

/// How many values a facet is asked for, from how many facets there are.
fn facet_limit(facets: usize) -> u32 {
    if facets > 1 {
        MULTI_GROUP_LIMIT
    } else {
        GROUP_LIMIT
    }
}

/// What the compute of a request is.
#[derive(Clone, Copy)]
enum Compute<'a> {
    /// One count per `interval`.
    Series(&'a str),
    /// One count over the whole window.
    Total,
}

/// A Logs Aggregate body: `query` as the rule sends it, over `window`, one
/// `count` compute, one facet per column, `cursor` to continue.
fn aggregate_body(
    query: &str,
    window: TimeWindow,
    compute: Compute<'_>,
    facets: &[String],
    cursor: Option<&str>,
) -> Value {
    let compute = match compute {
        Compute::Series(interval) => {
            json!({ "aggregation": "count", "type": "timeseries", "interval": interval })
        }
        Compute::Total => json!({ "aggregation": "count", "type": "total" }),
    };
    let limit = facet_limit(facets.len());
    let group_by: Vec<Value> = facets
        .iter()
        .map(|facet| {
            json!({
                "facet": facet,
                "limit": limit,
                "sort": { "aggregation": "count", "order": "desc", "type": "measure" },
            })
        })
        .collect();
    let mut body = json!({
        "compute": [compute],
        "filter": {
            "query": query,
            "from": utc(window.start),
            "to": utc(last_instant(window)),
        },
        "options": { "timezone": "UTC" },
    });
    if !group_by.is_empty() {
        body["group_by"] = Value::Array(group_by);
    }
    if let Some(cursor) = cursor {
        body["page"] = json!({ "cursor": cursor });
    }
    body
}

/// The request of one attempt: the keys, the body, and the marks of a read.
/// It is read-only (a query writes nothing; a historical job's own writes are
/// the exception) and **not** idempotent, so the transport never sends it
/// again: this file's loop does, through the pacer. It waits as long as the
/// client's timeout, which the executor sets to [`Limits::request_timeout`].
fn request_of(
    cx: TenantContext<'_>,
    keys: &Keys<'_>,
    method: Method,
    path: &str,
    body: Option<&[u8]>,
    writes: bool,
) -> Result<Request, ConnectorError> {
    let url = format!("{}{path}", keys.base.trim_end_matches('/'));
    let mut builder = cx
        .http
        .request(method, &url)
        .header("Accept", "application/json")
        .secret_header("DD-API-KEY", keys.api.expose())
        .secret_header("DD-APPLICATION-KEY", keys.app.expose());
    // Only a historical job's create, cancel and delete write (11j).
    if !writes {
        builder = builder.read_only();
    }
    if let Some(body) = body {
        builder = builder
            .header("Content-Type", "application/json")
            .body(body.to_vec());
    }
    builder.build().map_err(|error| ConnectorError::Setup {
        platform: PLATFORM.to_owned(),
        tenant: cx.tenant.label.tenant.clone(),
        message: error.describe(),
    })
}

/// How one request is sent: which pace it takes a place in (none for a
/// cleanup, which never waits behind the estimate queries), what its waits
/// for a slot and a place end with, and whether it writes.
#[derive(Clone, Copy)]
pub(super) struct Route<'a> {
    /// The pace the request takes a slot and a place in, if any.
    pub(super) pace: Option<&'a Pace>,
    /// What ends the waits before the request is sent. The request itself,
    /// once it has left, is ended by `cx.cancel`.
    pub(super) wait: &'a tokio_util::sync::CancellationToken,
    /// Whether it is the historical job's own write (11j).
    pub(super) writes: bool,
    /// Set when the request never left (a connection that could not be
    /// made): a create that did not leave made no job.
    pub(super) unsent: Option<&'a std::sync::atomic::AtomicBool>,
}

/// What one send came to: an answer, or the limit of the server's wait.
pub(super) enum Fetched {
    /// The answer, whatever its status.
    Answer(Answer),
    /// The server or the request's timeout cut it (`408`, `502`, `503`,
    /// `504`, or no answer in time): the status, and no counts.
    Cut(u16),
}

/// One attempt's result: done, or refused for a rate.
enum Sent {
    Done(Fetched),
    /// Refused for the rate limit, with the wait it asks.
    Limited(Option<String>),
}

/// The pacer's key for a tenant: a digest, so the pacer holds no name.
fn key_of(tenant: &str) -> u64 {
    use std::hash::{Hash as _, Hasher as _};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    tenant.hash(&mut hasher);
    hasher.finish()
}

impl DatadogBacktest {
    /// The request sent, through this file's own loop: a `429` is the one
    /// answer sent again, after its wait, at the pace.
    async fn send(
        &self,
        cx: TenantContext<'_>,
        keys: &Keys<'_>,
        method: Method,
        path: &str,
        body: Option<&[u8]>,
        what: &str,
    ) -> Result<Fetched, ConnectorError> {
        let route = Route {
            pace: Some(&self.pace),
            wait: cx.cancel,
            writes: false,
            unsent: None,
        };
        self.send_with(cx, keys, method, path, body, what, route)
            .await
    }

    /// [`send`](Self::send) on `route` (11j): the historical job's own
    /// requests take the job pace, and its writes are not marked read-only.
    #[expect(clippy::too_many_arguments, reason = "one request's parts, each named")]
    pub(super) async fn send_with(
        &self,
        cx: TenantContext<'_>,
        keys: &Keys<'_>,
        method: Method,
        path: &str,
        body: Option<&[u8]>,
        what: &str,
        route: Route<'_>,
    ) -> Result<Fetched, ConnectorError> {
        let tenant = &cx.tenant.label.tenant;
        let policy = RetryPolicy::rate_limited(MAX_RATE_LIMITED, DEFAULT_RATE_LIMIT_WAIT);
        let fetched = policy
            .wait_out(self.pace.clock(), route.wait, || async {
                Ok::<_, ConnectorError>(
                    match self
                        .send_once(cx, keys, method.clone(), path, body, route)
                        .await?
                    {
                        Sent::Done(fetched) => Attempt::Done(fetched),
                        Sent::Limited(wait) => Attempt::RateLimited(wait),
                    },
                )
            })
            .await?;
        fetched.ok_or_else(|| failure(429, tenant, what))
    }

    /// One send: a slot and a place in the window, the request, and what its
    /// status makes of it.
    async fn send_once(
        &self,
        cx: TenantContext<'_>,
        keys: &Keys<'_>,
        method: Method,
        path: &str,
        body: Option<&[u8]>,
        route: Route<'_>,
    ) -> Result<Sent, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let _slot = match route.pace {
            Some(pace) => {
                let slot = tokio::select! {
                    slot = pace.slots.acquire() => slot.map_err(|_| ConnectorError::Cancelled)?,
                    () = route.wait.cancelled() => return Err(ConnectorError::Cancelled),
                };
                pace.pacer.wait(key_of(&tenant), route.wait).await?;
                Some(slot)
            }
            None => None,
        };
        let request = request_of(cx, keys, method, path, body, route.writes)?;
        let credentials = crate::answer::Credentials::of(&request);
        let started = std::time::Instant::now();
        let response = match cx.http.send_or_unsent(request, cx.cancel).await {
            Ok(response) => response,
            Err(failed) => {
                if failed.unsent
                    && let Some(flag) = route.unsent
                {
                    flag.store(true, std::sync::atomic::Ordering::Relaxed);
                }
                return match failed.error {
                    ConnectorError::Timeout { .. } => Ok(Sent::Done(Fetched::Cut(504))),
                    error => Err(error),
                };
            }
        };
        let header = |name: &str| {
            response
                .headers()
                .get(name)
                .and_then(|value| value.to_str().ok())
                .map(str::to_owned)
        };
        // Datadog's rate limit answers `X-RateLimit-Reset`, in seconds; a
        // `Retry-After` is honoured when it is there.
        let wait = header("retry-after").or_else(|| header("x-ratelimit-reset"));
        let content_type = header("content-type");
        let status = response.status().as_u16();
        if status == 429 {
            return Ok(Sent::Limited(wait));
        }
        let body = match cx.http.bytes(response, cx.cancel).await {
            Ok(body) => body,
            Err(ConnectorError::Timeout { .. }) => return Ok(Sent::Done(Fetched::Cut(status))),
            Err(error) => return Err(error),
        };
        Ok(Sent::Done(match status {
            408 | 502..=504 => Fetched::Cut(status),
            _ => Fetched::Answer(Answer::new(
                status,
                content_type,
                body,
                started.elapsed(),
                &credentials,
            )),
        }))
    }
}

// ---- answers ----

/// A Logs Aggregate answer that completed with a `200`: its buckets, and how
/// complete it says it is.
struct Reply {
    /// `data.buckets`.
    buckets: Vec<Value>,
    /// `meta.status` was `timeout`.
    timed_out: bool,
    /// `meta.status` was not `done`, or `meta.warnings` was not empty.
    partial: bool,
    /// `meta.page.after`: the cursor of the next page.
    after: Option<String>,
    /// `meta.elapsed`.
    run_time: Option<Duration>,
}

/// The reply in `answer`'s `200`, by the fields the API documents; `None`
/// when it is not an object with `data`, or its cursor can't be read.
// unproved(pending #5281)
fn reply_of(answer: &Answer) -> Option<Reply> {
    let value: Value = answer.read()?;
    let data = value.get("data")?.as_object()?;
    // An answer with no `buckets` is not "no data": it cannot be read.
    let buckets = data.get("buckets")?.as_array()?.clone();
    let status = value.pointer("/meta/status").and_then(Value::as_str);
    // A count needs more than a query does: an answer that does not say it is
    // done is not counted as whole.
    let partial = status != Some("done") || !crate::completeness::datadog(&value).is_complete();
    Some(Reply {
        buckets,
        timed_out: status == Some("timeout"),
        partial,
        after: crate::completeness::datadog_cursor(&value)?,
        run_time: run_time::datadog(&value),
    })
}

/// 2^64, the first whole number past `u64::MAX` (exactly an `f64`).
const PAST_U64: f64 = 18_446_744_073_709_551_616.0;

/// A count as the API writes it: a whole, non-negative number.
fn count_of(value: &Value) -> Option<u64> {
    if let Some(count) = value.as_u64() {
        return Some(count);
    }
    let float = value.as_f64()?;
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "checked whole, finite and within range just before"
    )]
    (float.is_finite() && float >= 0.0 && float.fract() == 0.0 && float < PAST_U64)
        .then_some(float as u64)
}

/// A bucket's start as the API writes it: an ISO-8601 string, or epoch
/// milliseconds.
fn time_of(value: &Value) -> Option<Timestamp> {
    match value {
        Value::String(text) => text.parse().ok(),
        Value::Number(number) => Timestamp::from_millisecond(number.as_i64()?).ok(),
        _ => None,
    }
}

/// The text of a facet value: a string as it is, anything else as JSON; a
/// missing value is empty.
fn text_of(value: Option<&Value>) -> String {
    match value {
        Some(Value::String(text)) => text.clone(),
        Some(Value::Null) | None => String::new(),
        Some(other) => other.to_string(),
    }
}

/// One point of a timeseries: a bucket's start, its count and its group.
struct Point {
    at: Timestamp,
    count: u64,
    group: Vec<String>,
}

/// One chunk of a query, read.
struct ChunkRead {
    points: Vec<Point>,
    extent: Extent,
    /// More points than the room left were there: no chunk after it is read.
    capped: bool,
    /// How long its pages ran, together.
    run_time: Total,
}

/// What reading one chunk came to.
enum Chunk {
    /// Cut by the server or the request's timeout: no counts at all.
    Cut(u16),
    /// Answered, wholly or in part.
    Read(ChunkRead),
}

/// The timeseries points of `reply`'s buckets, clamped to `window`, and
/// whether a bucket was dropped for starting before it (a lower bound).
fn points_of(
    reply: &Reply,
    facets: &[String],
    window: TimeWindow,
    tenant: &str,
    seen: &mut [BTreeSet<String>],
) -> Result<(Vec<Point>, bool), ConnectorError> {
    let mut points = Vec::new();
    let mut before = false;
    for bucket in &reply.buckets {
        let group: Vec<String> = facets
            .iter()
            .map(|facet| text_of(bucket.pointer(&format!("/by/{}", pointer_escape(facet)))))
            .collect();
        for (set, value) in seen.iter_mut().zip(&group) {
            set.insert(value.clone());
        }
        let series = bucket
            .pointer(&format!("/computes/{COUNT}"))
            .and_then(Value::as_array)
            .ok_or_else(|| unreadable(tenant, "count query"))?;
        for point in series {
            // A point with no value had no events.
            let Some(value) = point.get("value").filter(|value| !value.is_null()) else {
                continue;
            };
            let at = point
                .get("time")
                .and_then(time_of)
                .ok_or_else(|| unreadable(tenant, "count query"))?;
            let count = count_of(value).ok_or_else(|| unreadable(tenant, "count query"))?;
            if at >= window.end {
                // The next chunk's.
                continue;
            }
            if at < window.start {
                before = true;
                continue;
            }
            if count > 0 {
                points.push(Point {
                    at,
                    count,
                    group: group.clone(),
                });
            }
        }
    }
    Ok((points, before))
}

/// A facet's name as one reference token of a JSON pointer.
fn pointer_escape(name: &str) -> String {
    name.replace('~', "~0").replace('/', "~1")
}

impl DatadogBacktest {
    /// One chunk of a timeseries query: its pages, the cursor followed.
    // unproved(pending #5281)
    #[expect(clippy::too_many_arguments, reason = "one request's parts, each named")]
    async fn series_chunk(
        &self,
        cx: TenantContext<'_>,
        keys: &Keys<'_>,
        query: &str,
        window: TimeWindow,
        interval: &str,
        facets: &[String],
        room: usize,
    ) -> Result<Chunk, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let mut read = ChunkRead {
            points: Vec::new(),
            extent: Extent::whole(),
            capped: false,
            run_time: Total::new(),
        };
        // One part, read to its end by the page that names no next: a stop
        // before it (a cut page, the cap, the last page allowed) is a cut.
        let mut pages = Parts::new(1);
        let mut seen = vec![BTreeSet::new(); facets.len()];
        let mut cursor: Option<String> = None;
        for page in 0..MAX_PAGES {
            let body = aggregate_body(
                query,
                window,
                Compute::Series(interval),
                facets,
                cursor.as_deref(),
            );
            let bytes =
                serde_json::to_vec(&body).map_err(|_| unreadable(&tenant, "count query"))?;
            let fetched = self
                .send(
                    cx,
                    keys,
                    Method::POST,
                    AGGREGATE_PATH,
                    Some(&bytes),
                    "count query",
                )
                .await?;
            let answer = match fetched {
                Fetched::Cut(status) if page == 0 => return Ok(Chunk::Cut(status)),
                // A later page cut: the earlier pages are kept, and say so.
                Fetched::Cut(_) => break,
                Fetched::Answer(answer) => answer,
            };
            if answer.status != 200 {
                return Err(failure(answer.status, &tenant, "count query"));
            }
            let reply = reply_of(&answer).ok_or_else(|| unreadable(&tenant, "count query"))?;
            let (mut points, before) = points_of(&reply, facets, window, &tenant, &mut seen)?;
            read.run_time.add(reply.run_time);
            read.points.append(&mut points);
            read.capped = read.points.len() > room;
            read.points.truncate(room);
            pages.page(
                Extent::of(reply.partial || before, reply.timed_out || read.capped),
                reply.after.is_some(),
            );
            if read.capped || reply.after.is_none() {
                break;
            }
            cursor = reply.after;
        }
        read.extent = pages.extent();
        // A facet that came back full may have lost its rarest values.
        let limit = usize::try_from(facet_limit(facets.len())).unwrap_or(usize::MAX);
        if seen.iter().any(|values| values.len() >= limit) {
            read.extent = read.extent.and(Extent::cut());
        }
        Ok(Chunk::Read(read))
    }

    /// The points of `query` over `span`, chunk by chunk, in time order.
    // unproved(pending #5281)
    async fn series(
        &self,
        cx: TenantContext<'_>,
        query: &str,
        span: TimeWindow,
        chunk: Duration,
        interval: &str,
        facets: &[String],
    ) -> Result<(Vec<Point>, Extent, Total), ConnectorError> {
        let keys = Keys::of(cx)?;
        // A span with no width holds no event: nothing to ask, and Datadog
        // would answer a window of `from == to` with a refusal.
        if span.end <= span.start {
            return Ok((Vec::new(), Extent::whole(), Total::of(None)));
        }
        let tenant = cx.tenant.label.tenant.clone();
        let mut points = Vec::<Point>::new();
        let (mut answered, mut cut) = (false, 504);
        let cap = self.cap;
        let parts = chunks(span, chunk);
        let mut held = Parts::new(parts.len());
        let mut run_time = Total::new();
        for part in parts {
            let room = cap.saturating_sub(points.len());
            match self
                .series_chunk(cx, &keys, query, part, interval, facets, room)
                .await?
            {
                Chunk::Cut(status) => {
                    held.add(Extent::cut());
                    run_time.add(None);
                    cut = status;
                }
                Chunk::Read(mut read) => {
                    answered = true;
                    held.add(read.extent);
                    run_time.add(read.run_time.get());
                    points.append(&mut read.points);
                    if read.capped {
                        break;
                    }
                }
            }
        }
        if !answered {
            return Err(no_counts(&tenant, cut, "count query"));
        }
        points.sort_by_key(|point| point.at);
        Ok((points, held.extent(), run_time))
    }

    // unproved(pending #5281)
    async fn bins_of(
        &self,
        cx: TenantContext<'_>,
        request: &BinsRequest,
    ) -> Result<Bins, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        refuse_ingest(&tenant, request.clock)?;
        let interval = interval_text(request.bin).ok_or_else(|| {
            refusal(
                &tenant,
                "a bin must be a whole number of seconds, and not zero",
            )
        })?;
        let chunk = chunk_length(request.chunk_hint, request.bin);
        let (points, extent, run_time) = self
            .series(
                cx,
                &request.text,
                request.span,
                chunk,
                &interval,
                &request.columns,
            )
            .await?;
        Ok(Bins {
            bins: points
                .into_iter()
                .map(|point| Bin {
                    start: point.at,
                    count: point.count,
                    group: point.group,
                })
                .collect(),
            truncated: extent.truncated(),
            partial: extent.partial(),
            run_time: run_time.get(),
        })
    }

    // unproved(pending #5281)
    async fn rows_of(
        &self,
        cx: TenantContext<'_>,
        request: &RowsRequest,
    ) -> Result<Rows, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        refuse_ingest(&tenant, request.clock)?;
        let interval = interval_text(ROW_INTERVAL).unwrap_or_default();
        let chunk = chunk_length(request.chunk_hint, ROW_INTERVAL);
        let (points, extent, run_time) = self
            .series(
                cx,
                &request.text,
                request.span,
                chunk,
                &interval,
                &request.columns,
            )
            .await?;
        Ok(Rows {
            observations: points
                .into_iter()
                .map(|point| Observation::new(point.at).with_group(point.group))
                .collect(),
            truncated: extent.truncated(),
            partial: extent.partial(),
            run_time: run_time.get(),
        })
    }

    async fn source_events_of(
        &self,
        cx: TenantContext<'_>,
        request: &SourceRequest,
    ) -> Result<SourceEvents, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        if request.language != LanguageId::Datadog || request.filter.count_query.trim().is_empty() {
            return Err(refusal(
                &tenant,
                "the source count has no Datadog query to count with",
            ));
        }
        let keys = Keys::of(cx)?;
        if request.span.end <= request.span.start {
            return Ok(SourceEvents {
                events: 0,
                partial: false,
            });
        }
        let mut events = 0_u64;
        let (mut answered, mut cut) = (false, 504);
        let parts = chunks(request.span, MAX_SPAN);
        let mut read = Parts::new(parts.len());
        for part in parts {
            let body = aggregate_body(&request.filter.count_query, part, Compute::Total, &[], None);
            let bytes =
                serde_json::to_vec(&body).map_err(|_| unreadable(&tenant, "source count"))?;
            let fetched = self
                .send(
                    cx,
                    &keys,
                    Method::POST,
                    AGGREGATE_PATH,
                    Some(&bytes),
                    "source count",
                )
                .await?;
            let answer = match fetched {
                Fetched::Cut(status) => {
                    read.add(Extent::cut());
                    cut = status;
                    continue;
                }
                Fetched::Answer(answer) => answer,
            };
            if answer.status != 200 {
                return Err(failure(answer.status, &tenant, "source count"));
            }
            let reply = reply_of(&answer).ok_or_else(|| unreadable(&tenant, "source count"))?;
            answered = true;
            // One count, whatever its pages: a cursor is more than was asked.
            read.add(Extent::of(reply.partial, reply.timed_out));
            for bucket in &reply.buckets {
                let count = bucket
                    .pointer(&format!("/computes/{COUNT}"))
                    .and_then(count_of)
                    .ok_or_else(|| unreadable(&tenant, "source count"))?;
                events = events.saturating_add(count);
            }
        }
        if !answered {
            return Err(no_counts(&tenant, cut, "source count"));
        }
        Ok(SourceEvents {
            events,
            partial: read.extent().lower_bound(),
        })
    }

    async fn retention_of(
        &self,
        cx: TenantContext<'_>,
    ) -> Result<Option<Duration>, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let keys = Keys::of(cx)?;
        let fetched = self
            .send(cx, &keys, Method::GET, INDEXES_PATH, None, "retention read")
            .await?;
        let answer = match fetched {
            Fetched::Cut(status) => return Err(no_counts(&tenant, status, "retention read")),
            Fetched::Answer(answer) => answer,
        };
        match answer.status {
            // An answer that states no retention says nothing: unknown.
            200 => Ok(answer
                .read::<Value>()
                .as_ref()
                .and_then(retention_of_indexes)),
            // The key lacks the scope that reads the configuration, which a
            // key that is not Datadog's own gets as well: unknown.
            403 | 404 => Ok(None),
            status => Err(failure(status, &tenant, "retention read")),
        }
    }
}

/// The longest retention the indexes of `value` (`GET .../indexes`) state:
/// `num_retention_days` plus `num_flex_logs_retention_days`, in days.
fn retention_of_indexes(value: &Value) -> Option<Duration> {
    let days = value
        .get("indexes")?
        .as_array()?
        .iter()
        .filter_map(|index| {
            let standard = index.get("num_retention_days")?.as_u64()?;
            let flex = index
                .get("num_flex_logs_retention_days")
                .and_then(Value::as_u64)
                .unwrap_or(0);
            standard.checked_add(flex)
        })
        .max()?;
    (days > 0).then(|| Duration::from_secs(days.saturating_mul(86_400)))
}

/// A Datadog rule reads events by their own time: a request on the ingestion
/// clock is not one this platform has.
fn refuse_ingest(
    tenant: &str,
    clock: opentide_compile::backtest::Clock,
) -> Result<(), ConnectorError> {
    if clock == opentide_compile::backtest::Clock::Event {
        Ok(())
    } else {
        Err(refusal(
            tenant,
            "Datadog reads a rule's logs on their own time only",
        ))
    }
}

// ---- chunks ----

/// `span` cut at the multiples of `length` since the epoch: the parts, in
/// order, each inside it. A `length` of zero is one part; a span that is empty
/// is one part too (the query answers nothing).
fn chunks(span: TimeWindow, length: Duration) -> Vec<TimeWindow> {
    let step = i128::from(i64::try_from(length.as_secs()).unwrap_or(i64::MAX)) * 1_000_000_000;
    let start = span.start.as_nanosecond();
    let end = span.end.as_nanosecond();
    if step == 0 || end <= start {
        return vec![span];
    }
    let mut parts = Vec::new();
    let mut from = start;
    while from < end {
        let next = (from.div_euclid(step) + 1) * step;
        let to = next.min(end);
        let (Ok(a), Ok(b)) = (
            Timestamp::from_nanosecond(from),
            Timestamp::from_nanosecond(to),
        ) else {
            break;
        };
        parts.push(TimeWindow { start: a, end: b });
        from = to;
    }
    parts
}

/// The length of one chunk of a request: its hint, else [`MAX_SPAN`], rounded
/// down to a multiple of `unit` (one bin) and never below it.
fn chunk_length(hint: Option<Duration>, unit: Duration) -> Duration {
    let length = hint.unwrap_or(MAX_SPAN).min(MAX_SPAN);
    let unit_secs = unit.as_secs();
    if unit_secs == 0 {
        return length;
    }
    let whole = length.as_secs() / unit_secs * unit_secs;
    Duration::from_secs(whole.max(unit_secs))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(text: &str) -> Timestamp {
        text.parse().unwrap()
    }

    fn window(start: &str, end: &str) -> TimeWindow {
        TimeWindow {
            start: at(start),
            end: at(end),
        }
    }

    /// Each tenant has a pace of its own: two tenants never share a key.
    #[test]
    fn a_tenants_pace_key_is_its_own() {
        assert_eq!(key_of("prod"), key_of("prod"));
        assert_ne!(key_of("prod"), key_of("staging"));
    }

    #[test]
    fn the_request_is_read_only_not_idempotent_and_waits_longer_than_the_server() {
        use crate::credentials::Mode;
        use crate::{Environment, HttpClient, Tenant};
        let setup: opentide_core::json::Object = toml::from_str(
            "ssl = true\nsite = \"datadoghq.eu\"\napi_key = \"$DD_API_KEY\"\n\
             app_key = \"$DD_APP_KEY\"\n",
        )
        .unwrap();
        let env = Environment::default()
            .with("DD_API_KEY", "api-key")
            .with("DD_APP_KEY", "app-key");
        let tenant = Tenant::from_setup(
            "datadog",
            "datadog-eu",
            &setup,
            &env,
            Mode::Required,
            &crate::datadog::http_defaults(),
        )
        .unwrap();
        let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
        let cancel = tokio_util::sync::CancellationToken::new();
        let cx = TenantContext {
            tenant: &tenant,
            http: &http,
            cancel: &cancel,
        };
        let keys = Keys::of(cx).unwrap();
        let request =
            request_of(cx, &keys, Method::POST, AGGREGATE_PATH, Some(b"{}"), false).unwrap();
        assert!(request.is_read_only());
        // no timeout of its own: it could not lengthen the transport's
        assert_eq!(request.timeout(), None);
        // A POST the transport would not send again: this file's loop does.
        assert!(!RetryPolicy::is_idempotent(&Method::POST));
        assert_eq!(
            request.url().as_str(),
            "https://api.datadoghq.eu/api/v2/logs/analytics/aggregate"
        );
        // Longer than the minute and a half a query is given server side.
        assert!(AGGREGATE_WAIT > Duration::from_secs(60));
        let read = request_of(cx, &keys, Method::GET, INDEXES_PATH, None, false).unwrap();
        assert!(read.is_read_only());
        assert_eq!(read.timeout(), None);
    }

    #[test]
    fn a_span_is_cut_at_the_multiples_of_the_chunk_since_the_epoch() {
        let parts = chunks(
            window("2026-12-01T00:10:00Z", "2026-12-01T00:35:00Z"),
            Duration::from_mins(10),
        );
        assert_eq!(
            parts,
            [
                window("2026-12-01T00:10:00Z", "2026-12-01T00:20:00Z"),
                window("2026-12-01T00:20:00Z", "2026-12-01T00:30:00Z"),
                window("2026-12-01T00:30:00Z", "2026-12-01T00:35:00Z"),
            ]
        );
    }

    #[test]
    fn an_empty_span_and_a_zero_length_are_one_part() {
        let empty = window("2026-12-01T00:10:00Z", "2026-12-01T00:10:00Z");
        assert_eq!(chunks(empty, Duration::from_mins(10)), [empty]);
        let span = window("2026-12-01T00:10:00Z", "2026-12-02T00:10:00Z");
        assert_eq!(chunks(span, Duration::ZERO), [span]);
    }

    #[test]
    fn a_chunk_is_whole_bins_at_least_one_and_at_most_the_span_limit() {
        let five = Duration::from_mins(5);
        assert_eq!(chunk_length(None, five), MAX_SPAN);
        assert_eq!(
            chunk_length(Some(Duration::from_mins(12)), five),
            Duration::from_mins(10)
        );
        assert_eq!(chunk_length(Some(Duration::from_mins(5)), five), five);
        assert_eq!(chunk_length(Some(Duration::from_mins(4)), five), five);
        assert_eq!(
            chunk_length(Some(Duration::from_hours(24 * 30)), five),
            MAX_SPAN
        );
        assert_eq!(
            chunk_length(Some(Duration::from_mins(7)), Duration::ZERO),
            Duration::from_mins(7)
        );
    }

    #[test]
    fn a_count_is_a_whole_non_negative_number() {
        assert_eq!(count_of(&json!(0)), Some(0));
        assert_eq!(count_of(&json!(7)), Some(7));
        assert_eq!(count_of(&json!(4.0)), Some(4));
        assert_eq!(count_of(&json!(4.5)), None);
        assert_eq!(count_of(&json!(-1)), None);
        assert_eq!(count_of(&json!(-1.0)), None);
        assert_eq!(count_of(&json!("7")), None);
        assert_eq!(count_of(&json!(null)), None);
        assert_eq!(count_of(&json!(u64::MAX)), Some(u64::MAX));
        // A whole float up to the last one below 2^64 is that count; 2^64 and
        // past it are no count (a cast would saturate them to `u64::MAX`).
        assert_eq!(count_of(&json!(1.8e19)), Some(18_000_000_000_000_000_000));
        let last_below = 18_446_744_073_709_549_568_u64;
        #[expect(clippy::cast_precision_loss, reason = "exactly an f64")]
        let last_below_float = last_below as f64;
        assert_eq!(count_of(&json!(last_below_float)), Some(last_below));
        assert_eq!(count_of(&json!(PAST_U64)), None);
        assert_eq!(count_of(&json!(PAST_U64 * 2.0)), None);
    }

    #[test]
    fn a_time_is_a_string_or_epoch_milliseconds() {
        let want = at("2026-12-01T10:00:00Z");
        assert_eq!(time_of(&json!("2026-12-01T10:00:00.000Z")), Some(want));
        assert_eq!(time_of(&json!(1_796_119_200_000_i64)), Some(want));
        assert_eq!(time_of(&json!("yesterday")), None);
        assert_eq!(time_of(&json!(true)), None);
    }

    #[test]
    fn a_facet_value_is_its_text() {
        assert_eq!(text_of(Some(&json!("alice"))), "alice");
        assert_eq!(text_of(Some(&json!(42))), "42");
        assert_eq!(text_of(Some(&json!(null))), "");
        assert_eq!(text_of(None), "");
    }

    #[test]
    fn a_facet_with_a_dot_or_a_slash_is_one_pointer_token() {
        let bucket = json!({ "by": { "@a.b": "dot", "x/y": "slash", "t~": "tilde" } });
        for (facet, want) in [("@a.b", "dot"), ("x/y", "slash"), ("t~", "tilde")] {
            assert_eq!(
                text_of(bucket.pointer(&format!("/by/{}", pointer_escape(facet)))),
                want
            );
        }
    }

    #[test]
    fn the_last_instant_is_a_millisecond_before_the_end() {
        let span = window("2026-12-01T10:00:00Z", "2026-12-01T10:05:00Z");
        assert_eq!(utc(last_instant(span)), "2026-12-01T10:04:59.999Z");
    }

    #[test]
    fn the_retention_of_the_indexes_is_the_longest_and_zero_is_none() {
        let days = |value: &Value| retention_of_indexes(value).map(|d| d.as_secs() / 86_400);
        assert_eq!(
            days(&json!({ "indexes": [
                { "num_retention_days": 15 },
                { "num_retention_days": 30, "num_flex_logs_retention_days": 365 },
            ]})),
            Some(395)
        );
        assert_eq!(
            days(&json!({ "indexes": [{ "num_retention_days": 0 }] })),
            None
        );
        assert_eq!(days(&json!({ "indexes": [{ "name": "x" }] })), None);
        assert_eq!(days(&json!({ "indexes": [] })), None);
        assert_eq!(days(&json!({})), None);
    }
}
