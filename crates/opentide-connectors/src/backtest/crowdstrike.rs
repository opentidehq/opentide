//! CrowdStrike Falcon's backtester (`specs/backtest.md`, Platforms; RFC 0023
//! section 5.3 and A.8; issue #3653): Next-Gen SIEM query jobs over the replayed
//! span, never a rule read or written.
//!
//! A job is the platform's own lifecycle: start (`POST` on the repository's
//! `queryjobs`, the CQL text and the span as `start` and `end`, in
//! milliseconds), poll (`GET`) until it is `done`, read its events from the
//! last poll. One job per query: the rows, or the count per bin of `every`, of
//! one chunk of the span, or the count of a source's events for data presence.
//! The rule's text is the one deploy sends the tenant (the planner's concern);
//! this file only appends stages to it.
//!
//! # What a request sends
//!
//! ```text
//! <rule text>
//! | select([@timestamp, <column>, ...])            // rows, when the names are plain
//! | head(limit=<budget + 1>)                       // unless the rule limits itself
//! ```
//!
//! and, for bins, `| bucket(span=<every>s, field=[<column>, ...],
//! function=count(as=opentide_count))` in place of the `select`. The window is
//! the job's own `start` and `end`, never spliced into the text. The stages are
//! added on the syntax tree (`opentide_cql::ending` says whether the rule
//! limits itself and whether it ends in a `|`): a text that does not parse is
//! refused (fixed text) and nothing is sent. A column name that is not a plain
//! field name is not projected (the events are read whole and the column read
//! by its name); for bins it is refused, as a count cannot group by it.
//!
//! The rule's clock is the event's own `@timestamp`: a request on another
//! clock is refused. Lookback and frequency bounds (5 m, 168 h) are
//! **unverified** (RFC question 16) and are not enforced: what the tenant
//! answers is returned.
//!
//! # Completeness
//!
//! Only a job that is `done`, not `cancelled`, with no `messages`, is a whole
//! answer. A job the tenant cancelled, or one that says anything in its
//! `messages` (the words are never read), is `partial`: its events are a lower
//! bound. A job that outlives [`MAX_JOB`], a request that outlives
//! [`REQUEST_TIMEOUT`] and a `504` are `truncated`, and are never sent again;
//! the job, when there is one, is stopped. A cap is exact: a chunk asks for the
//! rows left to the cap of [`MAX_ROWS`] and one more, and only the one more is
//! `truncated`. The count of a bin and of a source's events is read from
//! `opentide_count` and `_count` by name, and no other field.
//!
//! # Pace
//!
//! [`Pace`]: [`CONCURRENCY`] jobs at a time (the tenant's 30 concurrent
//! scheduled searches are shared with production; a slot is held from the
//! start of a job to its stop, so the third job waits while two run), job
//! starts at [`STARTS`] a [`PACE_WINDOW`], and every request, a poll and a
//! stop included, at [`REQUESTS`] in it. The retries are this file's own loop
//! on the pacer: the transport never resends a request here. A `429` is sent
//! again after its `Retry-After` (the job was not started); a `408`, `502`
//! or `503` is sent again only for a poll or a stop, never for the start of a
//! job (it may have started one), where it is
//! [`ConnectorError::Inconclusive`]. One `401` gets a new token and one resend.
//!
//! # Orphaned jobs
//!
//! A start cut by a timeout, a `504` or the end of the run may have started a
//! job whose id is not known, so it cannot be stopped; it runs on to the tenant's own end. The
//! job body carries no lifetime (the API has no parameter for one that is
//! known), so this is a cost the run cannot bound: it is why a cut start is
//! never sent again.
//!
//! # Stopping
//!
//! A job a run no longer waits for costs production capacity: it is stopped
//! (`DELETE`) when the run is cancelled, when it outlives [`MAX_JOB`], when its
//! polls fail, and when the tenant cancelled it. It is not stopped after it
//! answered. The stop is sent even when the run was cancelled. The executor
//! drops a request in flight when the run is cancelled or out of time: the
//! job is then stopped by a task of its own, and the run awaits that task
//! ([`Backtester::settle`]) before it returns.
//!
//! # What a failure says
//!
//! The error class and the HTTP status with fixed text, never the vendor's
//! words (which can quote the query or a credential): drift's rule
//! (`docs/cli/drift.md`, "What a report prints"). Unset credentials are a
//! setup error and refused ones [`ConnectorError::Authentication`], before any
//! job is sent.
//!
//! # Least privilege
//!
//! The API client needs the Next-Gen SIEM scopes `opentide query` already uses,
//! `NGSIEM: Read` and `NGSIEM: Write`, and no scope of the rules, detections or
//! incidents. CrowdStrike's API reference lists Write for `StartSearchV1` and
//! `StopSearchV1` and Read for `GetSearchStatusV1`
//! (<https://developer.crowdstrike.com/api-reference/collections/ngsiem/>, read
//! 2026-12-23). opentide has not tested a client with Read alone; Capsule, whose
//! integration starts the same search, reports a 403 for it
//! (<https://docs.capsulesecurity.io/guides/crowdstrike-falcon>, read 2026-12-23,
//! #4488).
//!
//! Read-only: `FORBIDDEN` lists what this file must never name and
//! `tests/backtest_read_only.rs` holds it to that.

use std::sync::atomic::{AtomicBool, AtomicU16, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::Duration;

use jiff::Timestamp;
use opentide_compile::Json;
use opentide_core::LanguageId;
use serde::Deserialize;
use tokio::sync::{OwnedSemaphorePermit, Semaphore};
use tokio::task::JoinHandle;
use tokio_util::sync::CancellationToken;

use super::extent::{Extent, Parts};
use super::kql::chunks;
use super::{
    Backtester, Bin, Bins, BinsRequest, Clock, Limits, NativeAlerts, NativeRequest, Rows,
    RowsRequest, SourceEvents, SourceRequest,
};
use crate::answer::Answer;
use crate::connector::{BoxFuture, TenantContext, TimeWindow};
use crate::crowdstrike::{DEFAULT_REPOSITORY, PLATFORM, base_api, sign_in_as};
use crate::error::ConnectorError;
use crate::http::HttpClient;
use crate::pace::Pacer;
use crate::retry::Attempt;
use crate::segment::seg;
use crate::tenant::Tenant;
use crate::token::TokenCache;

/// What this file's code must not contain: the names of the platform's write
/// endpoints, by endpoint and not by verb (a query job is a `POST`). Read by
/// `tests/backtest_read_only.rs`; the strings inside this constant are not
/// checked against themselves.
pub(crate) const FORBIDDEN: &[&str] = &[
    // Correlation rules: create, update, delete (and the read the drift check uses).
    "correlation-rules",
    // The deploy's calls on them.
    "create_detection_rule",
    "update_detection_rule",
    "delete_detection_rule",
    "get_rules",
    // Detection, incident and alert writes.
    "/detects/",
    "/incidents/",
    "/alerts/",
    // Content a backtest never writes: lookup files and saved content.
    "lookupfiles",
    "/ngsiem-content/",
];

/// Jobs in flight at once: two of the tenant's 30 concurrent scheduled
/// searches, which production shares.
pub const CONCURRENCY: u32 = 2;
/// The tenant's concurrent scheduled searches, which no setting exceeds.
pub const TENANT_SEARCHES: usize = 30;
/// Job starts in one [`PACE_WINDOW`] (ours: the vendor states none).
pub const STARTS: usize = 30;
/// Requests of any kind in one [`PACE_WINDOW`], polls and stops included.
pub const REQUESTS: usize = 600;
/// The window [`STARTS`] and [`REQUESTS`] are counted in.
pub const PACE_WINDOW: Duration = Duration::from_secs(60);
/// The most rows or bins an answer holds before it is `truncated`.
pub const MAX_ROWS: u64 = 500_000;
/// [`MAX_ROWS`] as a length.
const MAX_LEN: usize = 500_000;
/// The longest span one job covers when the request suggests no chunk (ours,
/// not the vendor's).
pub const MAX_SPAN: Duration = Duration::from_hours(24 * 7);
/// The longest a job is polled before it is stopped and its answer is
/// `truncated`.
pub const MAX_JOB: Duration = Duration::from_secs(600);
/// How much longer than [`MAX_JOB`] an exchange is held before it is given up
/// (the margin of [`REQUEST_TIMEOUT`]).
pub const REQUEST_MARGIN: Duration = Duration::from_secs(30);
/// How long the client waits for one answer: [`Limits::request_timeout`]. The
/// executor builds the tenant's transport with a read timeout of at least this
/// ([`backtest_connection`](crate::backtest_connection)), so a slow single
/// answer is waited for; no request sets a timeout of its own, which could not
/// lengthen the transport's per-read limit.
pub const REQUEST_TIMEOUT: Duration = Duration::from_secs(630);
/// A year in hours: the deadline of a job timeout too long to add to the clock.
const YEAR_HOURS: u64 = 8_760;

/// The wait before the first poll, doubled up to [`MAX_POLL_DELAY`].
pub const FIRST_POLL_DELAY: Duration = Duration::from_millis(500);
/// The longest wait between two polls.
pub const MAX_POLL_DELAY: Duration = Duration::from_secs(5);
/// How long stopping a job may take once the run gave up on it: less than the
/// 5 seconds the command has to end after a first Ctrl-C.
pub const STOP_TIMEOUT: Duration = Duration::from_secs(4);
/// How far back the oldest event is looked for.
pub const RETENTION_LOOKBACK: Duration = Duration::from_hours(24 * 400);

/// The event's own time.
const TIMESTAMP: &str = "@timestamp";
/// The column a bin's start is read from (`bucket()`'s own).
const BUCKET: &str = "_bucket";
/// The column a bin's count is read from: ours, by `count(as=...)`.
const COUNT: &str = "opentide_count";
/// The column a source count is read from (`count()`'s own).
const SOURCE_COUNT: &str = "_count";
/// The column the oldest ingestion time is read from.
const OLDEST: &str = "opentide_oldest";
/// The query for the oldest event held: ingestion time, which retention counts
/// in.
const OLDEST_QUERY: &str = "min(@ingesttimestamp, as=opentide_oldest)";

const _: () = assert!(REQUEST_TIMEOUT.as_secs() == MAX_JOB.as_secs() + REQUEST_MARGIN.as_secs());

/// The addresses a backtest sends to: the cloud's own, or a stand-in's in tests.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Endpoints {
    /// The API's base; `None` is the tenant's cloud (`setup.api`).
    pub api: Option<String>,
}

/// How fast a backtest may run: jobs in flight, job starts and requests per
/// window.
#[derive(Debug)]
pub struct Pace {
    starts: Pacer,
    requests: Pacer,
    slots: Arc<Semaphore>,
}

impl Default for Pace {
    fn default() -> Self {
        Self::new(STARTS, REQUESTS, PACE_WINDOW, CONCURRENCY as usize)
    }
}

impl Pace {
    /// `starts` job starts and `requests` requests per `window`, and `slots`
    /// jobs at once (never above [`TENANT_SEARCHES`]), on the system clock.
    pub fn new(starts: usize, requests: usize, window: Duration, slots: usize) -> Self {
        Self::on(
            Pacer::new(starts, window),
            Pacer::new(requests, window),
            slots,
        )
    }

    /// [`Pace::new`] on the given pacers.
    pub fn on(starts: Pacer, requests: Pacer, slots: usize) -> Self {
        Self {
            starts,
            requests,
            slots: Arc::new(Semaphore::new(slots.min(TENANT_SEARCHES))),
        }
    }
}

/// The CrowdStrike backtester: sends to the tenant's Next-Gen SIEM.
#[derive(Clone, Debug)]
pub struct CrowdstrikeBacktest {
    tokens: Arc<TokenCache>,
    endpoints: Endpoints,
    pace: Arc<Pace>,
    job: Duration,
    polling: (Duration, Duration),
    stops: Stops,
}

/// The stops still running, by the `execute` call each belongs to.
type Stops = Arc<Mutex<Vec<(u64, JoinHandle<()>)>>>;

/// A job on the tenant, and its slot. Dropped before [`Running::ended`]
/// (the run was cancelled, or its time is up), it is stopped by a task of
/// its own, which keeps the slot until then.
struct Running(Option<Job>);

/// What stopping a job takes, with nothing borrowed from the run.
struct Job {
    backtest: CrowdstrikeBacktest,
    tenant: Tenant,
    http: HttpClient,
    base: String,
    url: String,
    _slot: OwnedSemaphorePermit,
}

impl Running {
    /// The job answered, or its stop was sent: nothing is left to do.
    fn ended(mut self) {
        self.0 = None;
    }
}

impl Drop for Running {
    // unproved(pending #5281)
    fn drop(&mut self) {
        let Some(job) = self.0.take() else {
            return;
        };
        // Outside a runtime there is nothing left to send with.
        let Ok(runtime) = tokio::runtime::Handle::try_current() else {
            return;
        };
        let stops = Arc::clone(&job.backtest.stops);
        let stopping = runtime.spawn(async move {
            // `stop` waits on a token of its own.
            let cancel = CancellationToken::new();
            let cx = TenantContext {
                tenant: &job.tenant,
                http: &job.http,
                cancel: &cancel,
            };
            job.backtest.stop(cx, &job.base, &job.url).await;
        });
        let mut stops = lock(&stops);
        // A run that nobody settled leaves its finished stops here.
        stops.retain(|(_, stop)| !stop.is_finished());
        stops.push((super::run_id(), stopping));
    }
}

/// The list, whatever a panic elsewhere did: a push or a take never leaves it
/// half-written.
fn lock<T>(stops: &Mutex<Vec<T>>) -> MutexGuard<'_, Vec<T>> {
    stops.lock().unwrap_or_else(PoisonError::into_inner)
}

impl Default for CrowdstrikeBacktest {
    fn default() -> Self {
        Self {
            tokens: Arc::default(),
            endpoints: Endpoints::default(),
            pace: Arc::default(),
            job: MAX_JOB,
            polling: (FIRST_POLL_DELAY, MAX_POLL_DELAY),
            stops: Stops::default(),
        }
    }
}

impl CrowdstrikeBacktest {
    /// A backtester whose tokens are kept in `tokens`, at the cloud's
    /// addresses and pace.
    pub fn new(tokens: Arc<TokenCache>) -> Self {
        Self {
            tokens,
            ..Self::default()
        }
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
        self.pace = Arc::new(pace);
        self
    }

    /// The same backtester stopping a job it has polled for `job` without an
    /// answer ([`MAX_JOB`] by default).
    #[must_use]
    pub fn job_timeout(mut self, job: Duration) -> Self {
        self.job = job;
        self
    }

    /// The same backtester polling after `first`, doubled up to `longest`.
    #[must_use]
    pub fn polling(mut self, first: Duration, longest: Duration) -> Self {
        self.polling = (first, longest);
        self
    }

    /// The API's base for the tenant, after its credentials are all set.
    fn base(&self, cx: TenantContext<'_>) -> Result<String, ConnectorError> {
        let api = match &self.endpoints.api {
            Some(api) => {
                cx.tenant.secret("api")?;
                api.trim_end_matches('/').to_owned()
            }
            None => base_api(cx)?.to_owned(),
        };
        cx.tenant.secret("client_id")?;
        cx.tenant.secret("client_secret")?;
        Ok(api)
    }

    /// The tenant's bearer token, signing in (through the pacer) when none is
    /// kept. The cloud's own words never reach a result.
    async fn token(
        &self,
        cx: TenantContext<'_>,
        base: &str,
    ) -> Result<crate::Secret, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        self.tokens
            .token(&cx.tenant.label, base, || async {
                self.pace.requests.wait(key_of(&tenant), cx.cancel).await?;
                sign_in_as(cx, base, true).await
            })
            .await
            .map_err(|error| match error {
                ConnectorError::Authentication { status, .. } => ConnectorError::authentication(
                    PLATFORM,
                    &tenant,
                    status,
                    format!("CrowdStrike refused the backtest's credentials for {tenant}"),
                ),
                ConnectorError::Refused { status, .. } => ConnectorError::refused(
                    PLATFORM,
                    &tenant,
                    status,
                    format!("CrowdStrike issued the backtest no token for {tenant}"),
                    None,
                ),
                other => other,
            })
    }

    /// One send: the pacer (a start has its own place too), the token, the
    /// request, and what the status makes of it.
    async fn send_once(
        &self,
        cx: TenantContext<'_>,
        base: &str,
        call: &Call<'_>,
    ) -> Result<Sent, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        if call.kind == Kind::Start {
            self.pace.starts.wait(key_of(&tenant), cx.cancel).await?;
        }
        self.pace.requests.wait(key_of(&tenant), cx.cancel).await?;
        let token = self.token(cx, base).await?;
        let mut builder = cx
            .http
            .request(call.method.clone(), call.url)
            .header("accept", "application/json")
            .secret_header("Authorization", format!("Bearer {}", token.expose()))
            .header("Content-Type", "application/json");
        if call.kind == Kind::Start {
            // Starting a job changes nothing the tenant keeps.
            builder = builder.read_only();
        }
        if let Some(body) = call.body {
            builder = builder.body(body.to_vec());
        }
        let mut request = builder.build().map_err(|error| ConnectorError::Setup {
            platform: PLATFORM.into(),
            tenant: tenant.clone(),
            message: error.describe(),
        })?;
        // Never the transport's own resend: it would not pass the pacer, and
        // a job's start must not be sent twice.
        request.set_idempotent(false);
        let credentials = crate::answer::Credentials::of(&request);
        let started = std::time::Instant::now();
        let response = match cx.http.send(request, cx.cancel).await {
            Ok(response) => response,
            Err(ConnectorError::Timeout { .. }) => return Ok(Sent::Done(Fetched::Cut)),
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
            Err(ConnectorError::Timeout { .. }) => return Ok(Sent::Done(Fetched::Cut)),
            Err(error) => return Err(error),
        };
        Ok(match status {
            401 => Sent::Unauthorized,
            // The server's own limit: never sent again.
            504 => Sent::Done(Fetched::Cut),
            429 => Sent::Limited(status, retry_after),
            408 | 502 | 503 if call.kind != Kind::Start => Sent::Limited(status, retry_after),
            _ => Sent::Done(Fetched::Answer(Answer::new(
                status,
                content_type,
                body,
                started.elapsed(),
                &credentials,
            ))),
        })
    }

    /// A call with its resends: this loop's, on the pacer, never the
    /// transport's.
    async fn call(
        &self,
        cx: TenantContext<'_>,
        base: &str,
        call: &Call<'_>,
    ) -> Result<Fetched, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let refreshed = AtomicBool::new(false);
        let last = AtomicU16::new(0);
        let fetched = cx
            .tenant
            .http
            .retry
            .wait_out(self.pace.requests.clock(), cx.cancel, || async {
                loop {
                    match self.send_once(cx, base, call).await? {
                        Sent::Done(fetched) => return Ok(Attempt::Done(fetched)),
                        Sent::Limited(status, retry_after) => {
                            last.store(status, Ordering::Relaxed);
                            return Ok(Attempt::RateLimited(retry_after));
                        }
                        // One new token and one resend, through the pacer.
                        Sent::Unauthorized if !refreshed.swap(true, Ordering::Relaxed) => {
                            self.tokens.forget(&cx.tenant.label, base);
                        }
                        Sent::Unauthorized => {
                            return Err(ConnectorError::authentication(
                                PLATFORM,
                                &tenant,
                                Some(401),
                                format!("CrowdStrike refused the token for {tenant} with HTTP 401"),
                            ));
                        }
                    }
                }
            })
            .await?;
        fetched.ok_or_else(|| failure(last.load(Ordering::Relaxed), &tenant))
    }

    /// One job on the tenant's repository over `span`: started, polled,
    /// read. A slot is held from the start to the stop.
    // unproved(pending #5281)
    async fn job(
        &self,
        cx: TenantContext<'_>,
        text: &str,
        span: TimeWindow,
    ) -> Result<Done, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let base = self.base(cx)?;
        let slot = tokio::select! {
            slot = Arc::clone(&self.pace.slots).acquire_owned() => slot.map_err(|_| ConnectorError::Cancelled)?,
            () = cx.cancel.cancelled() => return Err(ConnectorError::Cancelled),
        };
        let jobs = format!(
            "{base}/humio/api/v1/repositories/{}/queryjobs",
            seg(&cx.tenant.label, DEFAULT_REPOSITORY)?
        );
        let body = serde_json::to_vec(&serde_json::json!({
            "queryString": text,
            "start": span.start.as_millisecond(),
            "end": span.end.as_millisecond(),
            "isLive": false,
        }))
        .map_err(|_| ConnectorError::Setup {
            platform: PLATFORM.into(),
            tenant: tenant.clone(),
            message: "the backtest's request cannot be written".into(),
        })?;
        let started = self
            .call(
                cx,
                &base,
                &Call {
                    method: crate::transport::Method::POST,
                    url: &jobs,
                    body: Some(&body),
                    kind: Kind::Start,
                },
            )
            .await?;
        let answer = match started {
            // No job is known: nothing to stop, nothing to send again.
            Fetched::Cut => return Ok(Done::cut(Vec::new())),
            Fetched::Answer(answer) => answer,
        };
        if answer.status != 200 {
            return Err(failure(answer.status, &tenant));
        }
        let id = answer
            .read::<Started>()
            .and_then(|started| started.id.filter(Json::is_filled))
            .map(|id| id.to_text())
            .filter(|id| !id.is_empty())
            .ok_or_else(|| {
                ConnectorError::refused(
                    PLATFORM,
                    &tenant,
                    Some(answer.status),
                    format!("Next-Gen SIEM answered the backtest's search on {tenant} with no job"),
                    None,
                )
            })?;
        let url = format!("{jobs}/{}", seg(&cx.tenant.label, &id)?);
        let running = Running(Some(Job {
            backtest: self.clone(),
            tenant: cx.tenant.clone(),
            http: cx.http.clone(),
            base: base.clone(),
            url: url.clone(),
            _slot: slot,
        }));
        let polled = self.poll(cx, &base, &url).await;
        // Stopped unless it answered.
        if !matches!(polled, Ok((_, false))) {
            self.stop(cx, &base, &url).await;
        }
        running.ended();
        polled.map(|(done, _)| done)
    }

    /// Waits for the stops of this run's dropped jobs, which run at once: no
    /// longer than [`STOP_TIMEOUT`].
    // unproved(pending #5281)
    async fn wait_for_stops(&self) {
        let run = super::run_id();
        let mine: Vec<_> = lock(&self.stops)
            .extract_if(.., |(of, _)| *of == run)
            .collect();
        for (_, stopping) in mine {
            let _ended = stopping.await;
        }
    }

    /// Polls the job at `url` until it is done, cancelled, cut or out of time:
    /// what it came to, and whether the job is still the tenant's to stop.
    async fn poll(
        &self,
        cx: TenantContext<'_>,
        base: &str,
        url: &str,
    ) -> Result<(Done, bool), ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let deadline = tokio::time::Instant::now()
            .checked_add(self.job)
            .unwrap_or_else(|| tokio::time::Instant::now() + Duration::from_hours(YEAR_HOURS));
        let mut delay = self.polling.0;
        let mut seen = Vec::new();
        loop {
            let fetched = self
                .call(
                    cx,
                    base,
                    &Call {
                        method: crate::transport::Method::GET,
                        url,
                        body: None,
                        kind: Kind::Poll,
                    },
                )
                .await?;
            let answer = match fetched {
                Fetched::Cut => return Ok((Done::cut(seen), true)),
                Fetched::Answer(answer) => answer,
            };
            if answer.status != 200 {
                return Err(failure(answer.status, &tenant));
            }
            let Some(status) = answer.read::<Status>() else {
                return Err(ConnectorError::refused(
                    PLATFORM,
                    &tenant,
                    Some(answer.status),
                    format!(
                        "Next-Gen SIEM answered the backtest's search on {tenant} with no result"
                    ),
                    None,
                ));
            };
            let cancelled = status.cancelled.as_ref().is_some_and(Json::is_true);
            let done = status.done.as_ref().is_some_and(Json::is_true);
            let said = !status.messages.is_empty() || !status.warnings.is_empty();
            // The job counted more events than it sent: the server capped it.
            let capped = status
                .meta
                .as_ref()
                .and_then(|meta| cell_count(meta.get("eventCount")))
                .is_some_and(|counted| counted > status.events.len() as u64);
            seen = status.events;
            if cancelled {
                return Ok((
                    Done {
                        events: seen,
                        extent: Extent::of(true, false),
                    },
                    true,
                ));
            }
            if done {
                return Ok((
                    Done {
                        events: seen,
                        extent: Extent::of(
                            !crate::completeness::crowdstrike(false, said).is_complete(),
                            capped,
                        ),
                    },
                    false,
                ));
            }
            if tokio::time::Instant::now() >= deadline {
                return Ok((Done::cut(seen), true));
            }
            tokio::select! {
                biased;
                () = cx.cancel.cancelled() => return Err(ConnectorError::Cancelled),
                () = tokio::time::sleep(delay) => {}
            }
            delay = (delay * 2).min(self.polling.1);
        }
    }

    /// Stops the job at `url`, which the run no longer waits for. A failure to
    /// stop it is not the caller's error. It is sent even when the run was
    /// cancelled, and through the pacer.
    async fn stop(&self, cx: TenantContext<'_>, base: &str, url: &str) {
        let cancel = CancellationToken::new();
        let cx = TenantContext {
            cancel: &cancel,
            ..cx
        };
        let call = Call {
            method: crate::transport::Method::DELETE,
            url,
            body: None,
            kind: Kind::Stop,
        };
        let stopping = self.call(cx, base, &call);
        // Gone already (404) is stopped too.
        let stopped = matches!(
            tokio::time::timeout(STOP_TIMEOUT, stopping).await,
            Ok(Ok(Fetched::Answer(answer))) if answer.status < 300 || answer.status == 404
        );
        if !stopped {
            tracing::warn!(
                tenant = %cx.tenant.label.tenant,
                "a CrowdStrike search could not be stopped: it runs on until the tenant ends it"
            );
        }
    }

    /// The events of the job of each chunk of `span`, joined: the text of a
    /// chunk is `build(budget)`, which asks for `budget` events and one more.
    async fn events(
        &self,
        cx: TenantContext<'_>,
        span: TimeWindow,
        chunk: Duration,
        time_field: &str,
        build: impl Fn(usize) -> Option<String>,
    ) -> Result<Done, ConnectorError> {
        let tenant = &cx.tenant.label.tenant;
        let mut events = Vec::new();
        let parts = chunks(span, chunk);
        let mut read = Parts::new(parts.len());
        for part in parts {
            let budget = MAX_LEN - events.len();
            let text = build(budget).ok_or_else(|| unplaceable(tenant))?;
            let mut done = self.job(cx, &text, part).await?;
            // Half-open `[start, end)`: an event on the boundary belongs to
            // one chunk only. One whose time cannot be read is kept, for the
            // reader to refuse.
            done.events.retain(|event| {
                cell_time(event.get(time_field)).is_none_or(|at| part.start <= at && at < part.end)
            });
            if done.events.len() > budget {
                done.events.truncate(budget);
                events.append(&mut done.events);
                read.add(done.extent.and(Extent::cut()));
                break;
            }
            events.append(&mut done.events);
            read.add(done.extent);
        }
        Ok(Done {
            events,
            extent: read.extent(),
        })
    }

    async fn read_rows(
        &self,
        cx: TenantContext<'_>,
        request: &RowsRequest,
    ) -> Result<Rows, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        event_clock(request.language, request.clock, &tenant)?;
        let chunk = chunk_length(request.chunk_hint, Duration::ZERO);
        let done = self
            .events(cx, request.span, chunk, TIMESTAMP, |budget| {
                rows_text(request, budget)
            })
            .await?;
        let observations = done
            .events
            .iter()
            .map(|event| {
                let when = cell_time(event.get(TIMESTAMP)).ok_or_else(|| unreadable(&tenant))?;
                Ok(super::Observation::new(when).with_group(
                    request
                        .columns
                        .iter()
                        .map(|name| cell_text(event.get(name))),
                ))
            })
            .collect::<Result<Vec<_>, ConnectorError>>()?;
        Ok(Rows {
            observations,
            truncated: done.extent.truncated(),
            partial: done.extent.partial(),
        })
    }

    async fn read_bins(
        &self,
        cx: TenantContext<'_>,
        request: &BinsRequest,
    ) -> Result<Bins, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        event_clock(request.language, request.clock, &tenant)?;
        let chunk = chunk_length(request.chunk_hint, request.bin);
        let done = self
            .events(cx, request.span, chunk, BUCKET, |budget| {
                bins_text(request, budget)
            })
            .await?;
        let bins = done
            .events
            .iter()
            .map(|event| {
                let start = cell_time(event.get(BUCKET)).ok_or_else(|| unreadable(&tenant))?;
                let count = cell_count(event.get(COUNT)).ok_or_else(|| unreadable(&tenant))?;
                Ok(Bin {
                    start,
                    count,
                    group: request
                        .columns
                        .iter()
                        .map(|name| cell_text(event.get(name)))
                        .collect(),
                })
            })
            .collect::<Result<Vec<_>, ConnectorError>>()?;
        Ok(Bins {
            bins,
            truncated: done.extent.truncated(),
            partial: done.extent.partial(),
        })
    }
}

/// The pacer's key for a tenant: a digest, so the pacer holds no name.
fn key_of(tenant: &str) -> u64 {
    use std::hash::{DefaultHasher, Hash as _, Hasher as _};
    let mut hasher = DefaultHasher::new();
    tenant.hash(&mut hasher);
    hasher.finish()
}

/// What a call is, which decides what may be sent again.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    /// The start of a job: only a `429` (not executed) is sent again.
    Start,
    /// A poll of a job.
    Poll,
    /// The stop of a job.
    Stop,
}

/// One request of a job's lifecycle.
struct Call<'a> {
    method: crate::transport::Method,
    url: &'a str,
    body: Option<&'a [u8]>,
    kind: Kind,
}

/// What one request came to: an answer, or the server's own limit (a `504`, or
/// the request's timeout).
enum Fetched {
    Answer(Answer),
    Cut,
}

/// What one send came to.
enum Sent {
    /// An answer, or the server's limit.
    Done(Fetched),
    /// Refused for a rate or a gateway: the status and its `Retry-After`.
    Limited(u16, Option<String>),
    /// The token was refused.
    Unauthorized,
}

/// What a job came to: its events and how far they can be trusted.
struct Done {
    events: Vec<Json>,
    /// `partial`: the tenant cancelled the job, or said something beside its
    /// events. `truncated`: a limit cut the job (its time, the request's, a
    /// `504`).
    extent: Extent,
}

impl Done {
    fn cut(events: Vec<Json>) -> Self {
        Self {
            events,
            extent: Extent::cut(),
        }
    }
}

/// A started job.
#[derive(Default, Deserialize)]
struct Started {
    #[serde(default)]
    id: Option<Json>,
}

/// A job as the API reports it while it runs and once it is done: only these
/// fields are read.
#[derive(Default, Deserialize)]
struct Status {
    #[serde(default)]
    cancelled: Option<Json>,
    #[serde(default)]
    done: Option<Json>,
    #[serde(default)]
    events: Vec<Json>,
    #[serde(default)]
    messages: Vec<Json>,
    #[serde(default)]
    warnings: Vec<Json>,
    #[serde(default, rename = "metaData")]
    meta: Option<Json>,
}

/// What a request that did not answer `200` says: the class and the status,
/// fixed text.
fn failure(status: u16, tenant: &str) -> ConnectorError {
    if status == 403 {
        // An API client without the scope is a refused credential.
        ConnectorError::authentication(
            PLATFORM,
            tenant,
            Some(status),
            format!("CrowdStrike refused the backtest's credentials for {tenant} with HTTP 403"),
        )
    } else if crate::error::is_inconclusive(status) {
        ConnectorError::inconclusive(
            PLATFORM,
            tenant,
            status,
            format!("Next-Gen SIEM answered HTTP {status} to the backtest's search on {tenant}"),
            None,
        )
    } else {
        ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(status),
            format!("Next-Gen SIEM refused the backtest's search with HTTP {status} on {tenant}"),
            None,
        )
    }
}

/// What a text the stages cannot be placed in says: it does not parse, or is
/// empty.
fn unplaceable(tenant: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!(
            "the backtest cannot read the rule's query on {tenant}: it does not parse or holds no query"
        ),
        None,
    )
}

/// A request that is not CQL on the event clock is refused: CrowdStrike reads
/// no other.
fn event_clock(language: LanguageId, clock: Clock, tenant: &str) -> Result<(), ConnectorError> {
    if language == LanguageId::Cql && clock == Clock::Event {
        return Ok(());
    }
    Err(ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!("the backtest of {tenant} reads CQL on the event clock only"),
        None,
    ))
}

/// Whether `name` is a plain field name: it can stand in a stage as it is.
pub fn is_plain(name: &str) -> bool {
    let mut chars = name.chars();
    let first = chars.next();
    matches!(first, Some(c) if c.is_ascii_alphabetic() || c == '_' || c == '@' || c == '#')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.')
}

/// `text` with `stages` appended, on its syntax tree: each after a `|`, the
/// first without one when the text already ends in one, and a `head(limit=
/// budget + 1)` last unless the rule limits itself. `None` when the text does
/// not parse or is empty: no place is guessed.
pub fn staged(text: &str, stages: &[String], budget: usize) -> Option<String> {
    let text = text.trim();
    if text.is_empty() || !opentide_cql::parses(text) {
        return None;
    }
    let ending = opentide_cql::ending(text);
    let mut out = text.to_owned();
    let mut piped = ending.trailing_pipe;
    let head = (!ending.limited).then(|| format!("head(limit={})", budget.saturating_add(1)));
    for stage in stages.iter().chain(head.iter()) {
        out.push('\n');
        if !piped {
            out.push_str("| ");
        }
        out.push_str(stage);
        piped = false;
    }
    Some(out)
}

/// The columns as a CQL list.
fn list(columns: &[String]) -> String {
    columns.join(", ")
}

/// The row query of `request`, asking for `budget` rows and one more; `None`
/// as [`staged`].
pub fn rows_text(request: &RowsRequest, budget: usize) -> Option<String> {
    let mut stages = Vec::new();
    if request.columns.iter().all(|name| is_plain(name)) {
        let mut fields = vec![TIMESTAMP.to_owned()];
        fields.extend(request.columns.iter().cloned());
        stages.push(format!("select([{}])", list(&fields)));
    }
    staged(&request.text, &stages, budget)
}

/// The count query of `request` per bin of `every`, asking for `budget` bins
/// and one more; `None` as [`staged`], and when a column is not plain.
pub fn bins_text(request: &BinsRequest, budget: usize) -> Option<String> {
    if request.bin.is_zero() || !request.columns.iter().all(|name| is_plain(name)) {
        return None;
    }
    let field = if request.columns.is_empty() {
        String::new()
    } else {
        format!(", field=[{}]", list(&request.columns))
    };
    let stage = format!(
        "bucket(span={}{field}, function=count(as={COUNT}))",
        span_text(request.bin)
    );
    staged(&request.text, &[stage], budget)
}

/// A duration as a CQL span: whole seconds as `<n>s`, else milliseconds.
fn span_text(length: Duration) -> String {
    if length.subsec_nanos() == 0 {
        format!("{}s", length.as_secs())
    } else {
        format!("{}ms", length.as_millis())
    }
}

/// The length of one chunk of a request: its hint, else [`MAX_SPAN`], rounded
/// down to a multiple of `unit` (one bin; zero for none) and never below it.
pub fn chunk_length(hint: Option<Duration>, unit: Duration) -> Duration {
    let length = hint.unwrap_or(MAX_SPAN).min(MAX_SPAN);
    let unit_secs = unit.as_secs();
    if unit_secs == 0 {
        return length;
    }
    let whole = length.as_secs() / unit_secs * unit_secs;
    Duration::from_secs(whole.max(unit_secs))
}

/// A cell as text: a string as it is, `null` or nothing as nothing, any other
/// value as JSON.
fn cell_text(cell: Option<&Json>) -> String {
    match cell {
        None | Some(Json::Null) => String::new(),
        Some(Json::Str(text)) => text.clone(),
        Some(other) => Json::to_text(other),
    }
}

/// A cell as a whole number: a number, or a string of digits (the API writes
/// both).
fn cell_count(cell: Option<&Json>) -> Option<u64> {
    let cell = cell?;
    cell.as_u64().or_else(|| cell.as_str()?.trim().parse().ok())
}

/// A cell as an instant: milliseconds since the epoch, as a number or a string
/// of digits, or an RFC 3339 string.
fn cell_time(cell: Option<&Json>) -> Option<Timestamp> {
    let cell = cell?;
    if let Some(millis) = cell.as_i64().or_else(|| cell.as_str()?.trim().parse().ok()) {
        return Timestamp::from_millisecond(millis).ok();
    }
    cell.as_str()?.parse().ok()
}

/// What a row without a readable time or count says.
fn unreadable(tenant: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!(
            "Next-Gen SIEM answered the backtest's search on {tenant} with a result that has no readable time or count"
        ),
        None,
    )
}

/// The span the oldest event is looked for in: [`RETENTION_LOOKBACK`] up to
/// `now`.
pub fn retention_span(now: Timestamp) -> TimeWindow {
    TimeWindow {
        start: now
            .checked_sub(jiff::SignedDuration::try_from(RETENTION_LOOKBACK).unwrap_or_default())
            .unwrap_or(now),
        end: now,
    }
}

/// The age of the oldest event, `now - oldest`, never negative.
pub fn age(oldest: Timestamp, now: Timestamp) -> Duration {
    Duration::try_from(now.duration_since(oldest)).unwrap_or_default()
}

impl Backtester for CrowdstrikeBacktest {
    fn settle(&self) -> BoxFuture<'_, Vec<String>> {
        Box::pin(async {
            self.wait_for_stops().await;
            // A job whose stop failed is not named: nobody polls it, so the
            // tenant ends it within a minute.
            Vec::new()
        })
    }

    fn limits(&self) -> Limits {
        Limits {
            max_span: MAX_SPAN,
            max_rows: MAX_ROWS,
            native_chunk: None,
            concurrency: CONCURRENCY,
            per_minute: u32::try_from(STARTS as u64 * 60 / PACE_WINDOW.as_secs()).ok(),
            request_timeout: REQUEST_TIMEOUT,
        }
    }

    fn retention<'a>(
        &'a self,
        cx: TenantContext<'a>,
        now: Timestamp,
        _sources: &'a [String],
    ) -> BoxFuture<'a, Result<Option<Duration>, ConnectorError>> {
        Box::pin(async move {
            let done = self.job(cx, OLDEST_QUERY, retention_span(now)).await?;
            // A partial or cut answer holds the oldest event of what was read:
            // a shorter retention, and a silent clip. It is "cannot say".
            if done.extent.lower_bound() {
                return Ok(None);
            }
            let tenant = &cx.tenant.label.tenant;
            let Some(event) = done.events.first() else {
                return Ok(None);
            };
            match event.get(OLDEST) {
                None | Some(Json::Null) => Ok(None),
                Some(_) => cell_time(event.get(OLDEST))
                    .map(|oldest| Some(age(oldest, now)))
                    .ok_or_else(|| unreadable(tenant)),
            }
        })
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
            if request.language != LanguageId::Cql || request.filter.count_query.trim().is_empty() {
                return Err(ConnectorError::refused(
                    PLATFORM,
                    &tenant,
                    None,
                    format!("the backtest has no CQL count query for the sources on {tenant}"),
                    None,
                ));
            }
            let text = staged(&request.filter.count_query, &[], 0)
                .map(|_| request.filter.count_query.trim().to_owned())
                .ok_or_else(|| unplaceable(&tenant))?;
            let mut events = 0_u64;
            let parts = chunks(request.span, MAX_SPAN);
            let mut read = Parts::new(parts.len());
            for part in parts {
                let done = self.job(cx, &text, part).await?;
                // A job the server cut or the tenant cancelled counts what it
                // read: a lower bound.
                read.add(done.extent);
                for event in &done.events {
                    let count =
                        cell_count(event.get(SOURCE_COUNT)).ok_or_else(|| unreadable(&tenant))?;
                    events = events.saturating_add(count);
                }
            }
            Ok(SourceEvents {
                events,
                partial: read.extent().lower_bound(),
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
                format!("CrowdStrike has no native backtest to run on {tenant}"),
                None,
            ))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A tenant's pacer key is its own: two tenants never share a pacer's
    /// window, the same tenant always finds its own, and the key is a digest
    /// (the pacer holds no name).
    #[test]
    fn a_tenants_pacer_key_is_its_own_and_stable() {
        assert_eq!(key_of("prod"), key_of("prod"));
        assert_ne!(key_of("prod"), key_of("lab"));
        assert_ne!(key_of("lab"), key_of(""));
        // Neither of the constants a stubbed key would be.
        for tenant in ["prod", "lab", "", "eu-1"] {
            assert!(![0, 1].contains(&key_of(tenant)), "{tenant}");
        }
    }

    fn rows(text: &str, columns: &[&str]) -> RowsRequest {
        RowsRequest {
            scope: Vec::new(),
            text: text.into(),
            language: LanguageId::Cql,
            span: TimeWindow {
                start: "2026-12-01T00:00:00Z".parse().unwrap(),
                end: "2026-12-02T00:00:00Z".parse().unwrap(),
            },
            columns: columns.iter().map(|c| (*c).to_owned()).collect(),
            chunk_hint: None,
            clock: Clock::Event,
        }
    }

    /// A job of `backtest` whose stop goes to a port nothing listens on.
    fn running(backtest: &CrowdstrikeBacktest, slots: &Arc<Semaphore>) -> Running {
        let setup: opentide_core::json::Object = toml::from_str(
            "ssl = true\napi = \"EU-1\"\nclient_id = \"c\"\n\
             client_secret = \"$SECRET\"\ncustomer_id = \"0123456789ABCDEF-12\"\n",
        )
        .unwrap();
        let env = crate::Environment::default().with("SECRET", "s");
        let settings = crate::HttpSettings::default();
        let tenant = Tenant::from_setup(
            "crowdstrike",
            "soc",
            &setup,
            &env,
            crate::credentials::Mode::Required,
            &settings,
        )
        .unwrap();
        let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
        Running(Some(Job {
            backtest: backtest.clone(),
            tenant,
            http,
            base: "http://127.0.0.1:9".into(),
            url: "http://127.0.0.1:9/job".into(),
            _slot: Arc::clone(slots).try_acquire_owned().unwrap(),
        }))
    }

    /// The stops are spawned on this test's one thread, so none has run when
    /// the list is read.
    #[tokio::test]
    async fn a_dropped_job_is_stopped_once_and_an_ended_one_never() {
        let backtest = CrowdstrikeBacktest::new(Arc::new(TokenCache::new()));
        let slots = Arc::new(Semaphore::new(2));
        running(&backtest, &slots).ended();
        assert_eq!(lock(&backtest.stops).len(), 0);
        drop(running(&backtest, &slots));
        drop(running(&backtest, &slots));
        // The first is not finished, so the second leaves it in the list.
        assert_eq!(lock(&backtest.stops).len(), 2);
    }

    #[test]
    fn a_plain_name_is_a_field_name_and_nothing_else_is() {
        for plain in [
            "user",
            "@timestamp",
            "#event_simpleName",
            "aid.id",
            "_x",
            "a1",
        ] {
            assert!(is_plain(plain), "{plain}");
        }
        for odd in ["", "1a", "a b", "a-b", "a]", "é", "a,b", ".a", "a\"b"] {
            assert!(!is_plain(odd), "{odd:?}");
        }
    }

    #[test]
    fn stages_follow_the_text_after_a_pipe_and_the_limit_is_last() {
        assert_eq!(
            staged(
                "#event_simpleName=ProcessRollup2",
                &["select([a])".into()],
                9
            )
            .unwrap(),
            "#event_simpleName=ProcessRollup2\n| select([a])\n| head(limit=10)"
        );
    }

    #[test]
    fn a_text_that_ends_in_a_pipe_takes_its_first_stage_without_another() {
        assert_eq!(
            staged(
                "#event_simpleName=ProcessRollup2 |",
                &["select([a])".into()],
                9
            )
            .unwrap(),
            "#event_simpleName=ProcessRollup2 |\nselect([a])\n| head(limit=10)"
        );
    }

    #[test]
    fn a_rule_that_limits_itself_gets_no_limit_of_ours() {
        assert_eq!(
            staged("x=1 | head(limit=5)", &["select([a])".into()], 9).unwrap(),
            "x=1 | head(limit=5)\n| select([a])"
        );
        assert_eq!(staged("x=1 | tail(5)", &[], 9).unwrap(), "x=1 | tail(5)");
    }

    #[test]
    fn a_string_or_a_comment_that_mentions_head_is_no_limit() {
        assert_eq!(
            staged("x=\"| head(limit=3)\"", &[], 4).unwrap(),
            "x=\"| head(limit=3)\"\n| head(limit=5)"
        );
    }

    #[test]
    fn a_text_that_does_not_parse_or_is_empty_is_not_staged() {
        assert_eq!(staged("x=1 | groupBy(", &[], 1), None);
        assert_eq!(staged("   ", &[], 1), None);
        assert_eq!(staged("", &[], 1), None);
    }

    #[test]
    fn the_budget_saturates() {
        assert_eq!(
            staged("x=1", &[], usize::MAX).unwrap(),
            format!("x=1\n| head(limit={})", usize::MAX)
        );
    }

    #[test]
    fn rows_project_the_time_and_the_columns_when_every_name_is_plain() {
        assert_eq!(
            rows_text(&rows("x=1", &["user", "aid"]), 100).unwrap(),
            "x=1\n| select([@timestamp, user, aid])\n| head(limit=101)"
        );
        assert_eq!(
            rows_text(&rows("x=1", &[]), 100).unwrap(),
            "x=1\n| select([@timestamp])\n| head(limit=101)"
        );
    }

    #[test]
    fn rows_are_read_whole_when_a_name_is_not_plain() {
        assert_eq!(
            rows_text(&rows("x=1", &["user", "a b"]), 100).unwrap(),
            "x=1\n| head(limit=101)"
        );
    }

    #[test]
    fn bins_are_a_bucket_of_every_by_the_columns() {
        let request = BinsRequest {
            scope: Vec::new(),
            text: "x=1".into(),
            language: LanguageId::Cql,
            span: rows("x", &[]).span,
            columns: vec!["user".into(), "aid".into()],
            chunk_hint: None,
            bin: Duration::from_mins(5),
            clock: Clock::Event,
        };
        assert_eq!(
            bins_text(&request, 7).unwrap(),
            "x=1\n| bucket(span=300s, field=[user, aid], function=count(as=opentide_count))\n| head(limit=8)"
        );
        let whole = BinsRequest {
            columns: Vec::new(),
            ..request.clone()
        };
        assert_eq!(
            bins_text(&whole, 7).unwrap(),
            "x=1\n| bucket(span=300s, function=count(as=opentide_count))\n| head(limit=8)"
        );
        let odd = BinsRequest {
            columns: vec!["a b".into()],
            ..request.clone()
        };
        assert_eq!(bins_text(&odd, 7), None);
        let none = BinsRequest {
            bin: Duration::ZERO,
            ..request.clone()
        };
        assert_eq!(bins_text(&none, 7), None);
        let fine = BinsRequest {
            bin: Duration::from_millis(1500),
            columns: Vec::new(),
            ..request
        };
        assert_eq!(
            bins_text(&fine, 7).unwrap(),
            "x=1\n| bucket(span=1500ms, function=count(as=opentide_count))\n| head(limit=8)"
        );
    }

    #[test]
    fn what_is_sent_parses() {
        let request = rows("#event_simpleName=ProcessRollup2 | user=\"a\"", &["user"]);
        assert!(opentide_cql::parses(&rows_text(&request, 3).unwrap()));
        assert!(opentide_cql::parses(OLDEST_QUERY));
    }

    #[test]
    fn a_chunk_is_the_hint_or_the_span_cap_in_whole_bins() {
        let day = Duration::from_hours(24);
        assert_eq!(chunk_length(None, Duration::ZERO), MAX_SPAN);
        assert_eq!(chunk_length(Some(day), Duration::ZERO), day);
        assert_eq!(chunk_length(Some(MAX_SPAN * 2), Duration::ZERO), MAX_SPAN);
        assert_eq!(
            chunk_length(Some(Duration::from_secs(1000)), Duration::from_mins(5)),
            Duration::from_mins(15)
        );
        assert_eq!(
            chunk_length(Some(Duration::from_secs(100)), Duration::from_mins(5)),
            Duration::from_mins(5)
        );
    }

    #[test]
    fn a_time_is_milliseconds_as_a_number_or_digits_or_rfc_3339() {
        let at: Timestamp = "2026-12-01T10:00:00Z".parse().unwrap();
        let millis = at.as_millisecond();
        assert_eq!(cell_time(Some(&Json::from(millis))), Some(at));
        assert_eq!(cell_time(Some(&Json::Str(millis.to_string()))), Some(at));
        assert_eq!(
            cell_time(Some(&Json::Str("2026-12-01T10:00:00Z".into()))),
            Some(at)
        );
        assert_eq!(cell_time(Some(&Json::Str("later".into()))), None);
        assert_eq!(cell_time(None), None);
    }

    #[test]
    fn a_count_is_a_number_or_digits_and_nothing_else() {
        assert_eq!(cell_count(Some(&Json::from(7_u64))), Some(7));
        assert_eq!(cell_count(Some(&Json::Str("7".into()))), Some(7));
        assert_eq!(cell_count(Some(&Json::Str("seven".into()))), None);
        assert_eq!(cell_count(Some(&Json::from(-1_i64))), None);
        assert_eq!(cell_count(None), None);
    }

    #[test]
    fn the_age_is_never_negative() {
        let now: Timestamp = "2026-12-14T00:00:00Z".parse().unwrap();
        assert_eq!(
            age("2026-12-13T00:00:00Z".parse().unwrap(), now),
            Duration::from_hours(24)
        );
        assert_eq!(
            age("2026-12-15T00:00:00Z".parse().unwrap(), now),
            Duration::ZERO
        );
    }

    #[test]
    fn a_pace_never_exceeds_the_tenants_searches() {
        assert_eq!(
            Pace::new(1, 1, PACE_WINDOW, 500).slots.available_permits(),
            TENANT_SEARCHES
        );
        assert_eq!(Pace::default().slots.available_permits(), 2);
    }

    #[test]
    fn the_request_timeout_is_longer_than_the_job_wait() {
        assert!(REQUEST_TIMEOUT > MAX_JOB);
        assert!(REQUEST_TIMEOUT > crate::crowdstrike::http_defaults().timeout);
    }

    #[test]
    fn the_limits_are_two_jobs_and_the_pace() {
        let limits = CrowdstrikeBacktest::default().limits();
        assert_eq!(limits.concurrency, 2);
        assert_eq!(limits.max_rows, 500_000);
        assert_eq!(limits.max_span, Duration::from_hours(168));
        assert_eq!(limits.native_chunk, None);
        assert_eq!(limits.per_minute, Some(30));
    }
}
