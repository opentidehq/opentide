//! Google SecOps's backtester (`specs/backtest.md`, Platforms; issue 11h of
//! epic #3632): **native**. The test rule (`legacy:legacyRunTestRule`) runs the
//! rule's text over a window and streams its detections without persisting
//! them. A retrohunt persists detections and raises SOAR alerts, so it is never
//! used.
//!
//! The request and answer shapes below are **synthetic** (read from the API
//! reference, not recorded from a tenant), so the platform's capability stays
//! `no` until issue 18's probe.
//!
//! # The call
//!
//! One `POST v1alpha/<instance>/legacy:legacyRunTestRule` with the rule
//! `text`, a `timeRange`, `maxResults` ([`MAX_DETECTIONS`]) and the tenant's
//! `scope` when it names one. [`Backtester::native`] gets a window of up to
//! [`NATIVE_CHUNK`] (14 days, which the planner aligns to UTC days) and cuts it
//! into calls of at most that many days itself: a window of 14 days is one
//! call, 14 days and a second is two. Each boundary inside the request is a
//! `state_reset` (the test rule carries no suppression state from one call to
//! the next), and so is the start of every chunk after the first.
//!
//! - **Clamped, and overlapped.** A detection counts at its `detectionTime`
//!   (else the end of its `timeWindow`) and only inside the call's own
//!   `[start, end)`, which tile the window: a detection at the boundary
//!   counts once, in the call that starts there. A rule with a `match` window
//!   (`opentide_analysis::backtest::yaral::lookback`) could have its events on
//!   both sides of a boundary, and neither call would see the match whole, so a
//!   call that continues another also asks for the rule's window *before* its
//!   own start (its own part is that much shorter, so no call is over 14
//!   days) and keeps only the detections in its own part. A window that cannot
//!   be read leaves no overlap and, where there is a boundary, makes the count
//!   `truncated`, a lower bound (`NativeAlerts` has no `partial`). A detection
//!   seen twice (one `id`) is one.
//! - **Truncated.** `tooManyDetections`, or [`MAX_DETECTIONS`] detections or
//!   more in one call, is `truncated`: a lower bound, never complete. The API
//!   coerces `maxResults` to its cap, so a call that returns exactly the cap may
//!   have been cut with no flag (a probe for 18).
//! - **The answer is read whole.** The streamed answer is a JSON array of
//!   messages; the transport bounds its body at 64 MiB and rejects a larger
//!   one, so memory is bounded, but it is not parsed incrementally. A call
//!   that reaches the cap keeps [`MAX_DETECTIONS`] detections and drops the
//!   rest.
//! - **Every message is read.** An `error` in any message, a `warnings` entry
//!   (the rule matched nothing because its data is missing, a shard that did not
//!   answer), or a stream that ended before `progressPercent` reached 100 is
//!   never a complete count: an error is classed by its `code` (the gRPC
//!   status), never by its message words; a warning or a cut stream is
//!   [`ConnectorError::Inconclusive`] in fixed words, so a count of 0 over a
//!   source that does not exist is not a complete 0. `NativeAlerts` has no
//!   `partial` flag.
//! - **Alerting off** is not this file's: the extraction marks the rule
//!   `not_counted` (`alerting_on`) and the executor reports the detections
//!   beside the budget. The test rule is the same call either way.
//! - **Late data** (RFC question 15: whether the test rule applies the
//!   late-arriving-data re-runs) is open: the detections are counted once each
//!   and the plan prints `unverified`.
//! - **Per-day guardrail.** 10,000 detections a day for one rule version is the
//!   simulator's `would_deactivate`; this file only returns the detections.
//!
//! # Time, pace and retries
//!
//! The tenant's transport must not cut a request sooner than
//! [`Limits::request_timeout`] ([`REQUEST_TIMEOUT`]: [`SERVER_WAIT`] and a
//! margin): a backtest connection is built with
//! [`exec::read_timeout`](super::exec::read_timeout), because a request's own
//! timeout cannot lengthen the client's read timeout (the connect timeout plus
//! the read timeout bound the wait for the answer's head). A tenant
//! connected without it cuts a test run longer than its own timeout, and ends
//! `incomplete`, never a count. A timeout, a
//! `504` and a stream that stops early cut the call:
//! [`ConnectorError::Inconclusive`], and the executor ends the tenant
//! `incomplete`, never `within`. Nothing here is idempotent for the
//! transport: **the retry loop is ours**, and each send takes a slot and a place
//! in the window of [`CALLS_PER_MINUTE`] (3 a minute, shared by the process and
//! queued, not refused): a resend after a `429`, a `502`, a `503` or a `408`
//! (this file's own policy, [`RESENDS`] times, `Retry-After` honoured) goes
//! through the pacer.
//! A `504` is not sent again: a long run would run again. A call still failing
//! is `Inconclusive`.
//!
//! # Data presence
//!
//! The rule's own source is `opentide_analysis::backtest::source_filter` for
//! YARA-L (read off the `events` block of the syntax tree, `opentide_yaral::
//! inspect`): the UDM event types and log types each event variable is bound
//! to, as one UDM filter per variable. [`Backtester::source_events`] counts
//! each source with `udmSearch` and **sums** them (a filter of one source runs
//! its `count_query`), by returned events. The API returns at most 10,000
//! (more is coerced to it): a search that returns that many, or says
//! `moreDataAvailable` or `stats.tooManyResults`, is `partial`, a lower bound
//! that is still not zero. An `events` that is neither a list nor an object
//! holding one is unreadable, never 0. A filter with no source (a variable the
//! rule binds to no literal) is `Inconclusive`: cannot say, never 0.
//!
//! # What a failure says
//!
//! The error class and the HTTP status or the status code, with fixed text,
//! never the vendor's message (which can quote the rule or a credential):
//! drift's rule (`docs/cli/drift.md`, "What a report prints").
//!
//! Read-only: `FORBIDDEN` lists what this file must never name and
//! `tests/backtest_read_only.rs` holds it to that.

use std::collections::HashSet;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash as _, Hasher as _};
use std::sync::atomic::{AtomicU16, Ordering};
use std::sync::{Arc, OnceLock};
use std::time::Duration;

use jiff::Timestamp;
use opentide_analysis::backtest::yaral::{Lookback, lookback};
use opentide_compile::Json;
use opentide_compile::backtest::Alert;
use opentide_compile::json::Object;
use serde_json::Value;
use tokio::sync::Semaphore;

use super::extent::{Extent, Parts};
use super::{
    Backtester, Bins, BinsRequest, Limits, NativeAlerts, NativeRequest, Rows, RowsRequest,
    SourceEvents, SourceRequest,
};
use crate::answer::Answer;
use crate::connector::{BoxFuture, CodedError, TenantContext, TimeWindow};
use crate::error::ConnectorError;
use crate::google_secops::search::MAX_UDM_LIMIT;
use crate::google_secops::{GoogleSecops, Instance, PLATFORM};
use crate::pace::Pacer;
use crate::retry::{Attempt, RetryPolicy};

/// What this file's code must not contain: the names of the platform's write
/// endpoints. Read by `tests/backtest_read_only.rs`; the strings inside this
/// constant are not checked against themselves.
pub(crate) const FORBIDDEN: &[&str] = &[
    // Google SecOps `retrohunts.create`: a retrohunt persists detections and raises SOAR alerts.
    "retrohunts",
    "legacyCreateRetrohunt",
    // Alert status and SOAR case writes.
    "legacyUpdateAlert",
    "/cases",
    // Rule create, update, archive and deployment writes: the paths, and the
    // helpers of the connector that send them.
    "/rules",
    "legacyCreateOrUpdateRule",
    "create_request",
    "update_text_request",
    "update_scope_request",
    "deployment_request",
    "archived_request",
    "delete_request",
    ".create(",
    ".update_text(",
    ".update_scope(",
    ".update_deployment(",
    ".set_archived(",
    ".delete(",
    // Reference lists and data tables hold what rules read.
    "referenceLists",
    "dataTables",
    // A read is a `POST` or a `GET`; these verbs are never one.
    "Method::PUT",
    "Method::DELETE",
    "Method::PATCH",
];

/// The longest window one test-rule call covers (RFC 0023 Appendix A.5): 14
/// days. It is also [`Limits::native_chunk`]: the planner hands one `native`
/// request up to this much, and the backtester cuts longer ones into calls.
pub const NATIVE_CHUNK: Duration = Duration::from_hours(14 * 24);

/// `maxResults` of a call, the most the API takes: more detections are
/// `truncated`.
pub const MAX_DETECTIONS: usize = 10_000;

/// Test-rule calls a minute (the vendor's limit); the pacer queues the rest.
pub const CALLS_PER_MINUTE: usize = 3;

/// `udmSearch` calls a minute for the data-presence count, below the vendor's
/// (unverified) limit and shared with production.
pub const SEARCHES_PER_MINUTE: usize = 30;

/// How long opentide expects a test run to take at most (the API states no
/// bound; unverified until the probe of issue 18).
pub const SERVER_WAIT: Duration = Duration::from_mins(10);

/// What the client waits beyond [`SERVER_WAIT`] for the answer to arrive.
pub const REQUEST_MARGIN: Duration = Duration::from_mins(2);

/// The longest one request may wait for its answer: [`SERVER_WAIT`] and a
/// margin. It is [`Limits::request_timeout`], which the executor builds the
/// tenant's transport from (`backtest::exec::read_timeout`).
pub const REQUEST_TIMEOUT: Duration = SERVER_WAIT.saturating_add(REQUEST_MARGIN);

const _: () = assert!(REQUEST_TIMEOUT.as_secs() > SERVER_WAIT.as_secs());

/// How many times a rate-limited call is sent again, and the wait when the
/// answer names none (`Retry-After` is honoured, at most two minutes). The
/// tenant's own retry policy is not used: the connector waits out `429` and
/// `503` itself (`google_secops::client`) and mounts no transport retry.
pub const RESENDS: u32 = 3;

/// See [`RESENDS`].
pub const RESEND_WAIT: Duration = Duration::from_secs(20);

/// How fast a backtest may call: test runs a minute, one at a time, and the
/// searches of the data-presence count.
#[derive(Debug)]
pub struct Pace {
    test_rule: Pacer,
    search: Pacer,
    slot: Semaphore,
    retry: RetryPolicy,
}

impl Default for Pace {
    fn default() -> Self {
        Self::new(
            CALLS_PER_MINUTE,
            SEARCHES_PER_MINUTE,
            Duration::from_secs(60),
        )
    }
}

/// The pace every [`GoogleSecops`] shares unless it is given its own.
static SHARED: OnceLock<Arc<Pace>> = OnceLock::new();

impl Pace {
    /// The process's own pace: the vendor's limits are the tenant's, however
    /// many connectors a process makes (an MCP server and a command line run),
    /// so every connector shares one, keyed by tenant.
    pub fn shared() -> Arc<Self> {
        Arc::clone(SHARED.get_or_init(|| Arc::new(Self::default())))
    }

    /// `runs` test-rule calls and `searches` searches per `window`, on the
    /// system clock.
    pub fn new(runs: usize, searches: usize, window: Duration) -> Self {
        Self::on(Pacer::new(runs, window), Pacer::new(searches, window))
    }

    /// The test rule's calls on `test_rule` and the searches on `search`; one
    /// test run at a time.
    pub fn on(test_rule: Pacer, search: Pacer) -> Self {
        Self {
            test_rule,
            search,
            slot: Semaphore::new(1),
            retry: RetryPolicy::rate_limited(RESENDS, RESEND_WAIT),
        }
    }

    /// The pacer of the test rule's calls.
    pub fn runs(&self) -> &Pacer {
        &self.test_rule
    }

    /// The pacer of the data-presence searches.
    pub fn searches(&self) -> &Pacer {
        &self.search
    }

    /// The same pace resending a rate-limited call under `retry` (each resend
    /// takes its place in the window again).
    #[must_use]
    pub fn retrying(mut self, retry: RetryPolicy) -> Self {
        self.retry = retry;
        self
    }
}

/// Google SecOps's backtester is [`GoogleSecops`]'s.
impl Backtester for GoogleSecops {
    fn limits(&self) -> Limits {
        Limits {
            // `rows` and `bins` are not this platform's: the plan is native.
            max_span: NATIVE_CHUNK,
            max_rows: u64::try_from(MAX_DETECTIONS).unwrap_or(u64::MAX),
            native_chunk: Some(NATIVE_CHUNK),
            // One test run at a time: 3 a minute is the limit.
            concurrency: 1,
            per_minute: Some(u32::try_from(CALLS_PER_MINUTE).unwrap_or(u32::MAX)),
            request_timeout: REQUEST_TIMEOUT,
        }
    }

    /// SecOps keeps 12 months by default (the extraction says so); this
    /// credential is not asked to read the tenant's setting: not known.
    fn retention<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        _now: Timestamp,
        _sources: &'a [String],
    ) -> BoxFuture<'a, Result<Option<Duration>, ConnectorError>> {
        Box::pin(async { Ok(None) })
    }

    fn rows<'a>(
        &'a self,
        cx: TenantContext<'a>,
        _request: &'a RowsRequest,
    ) -> BoxFuture<'a, Result<Rows, ConnectorError>> {
        Box::pin(async move { Err(unsupported(&cx.tenant.label.tenant, "a row query")) })
    }

    fn bins<'a>(
        &'a self,
        cx: TenantContext<'a>,
        _request: &'a BinsRequest,
    ) -> BoxFuture<'a, Result<Bins, ConnectorError>> {
        Box::pin(async move { Err(unsupported(&cx.tenant.label.tenant, "a count query")) })
    }

    fn source_events<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a SourceRequest,
    ) -> BoxFuture<'a, Result<SourceEvents, ConnectorError>> {
        Box::pin(self.read_source_events(cx, request))
    }

    fn native<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a NativeRequest,
    ) -> BoxFuture<'a, Result<NativeAlerts, ConnectorError>> {
        Box::pin(self.run_test_rule(cx, request))
    }
}

// ---- failures ----

/// A refusal of the backtester's own, in fixed words.
fn unsupported(tenant: &str, what: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!("{what} is not a Google SecOps backtest (google_secops '{tenant}'): it is native"),
        None,
    )
}

/// An answer that is not the shape its API has.
fn unreadable(tenant: &str, what: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
        None,
        format!("Google SecOps answered the {what} on {tenant} with a body that cannot be read"),
        None,
    )
}

/// The call was cut or its count may be short: the tenant answered, the answer
/// cannot be counted as complete.
fn inconclusive(tenant: &str, status: u16, why: &str) -> ConnectorError {
    ConnectorError::inconclusive(
        PLATFORM,
        tenant,
        status,
        format!("Google SecOps {why} on {tenant}, so its count may be incomplete"),
        None,
    )
}

/// The credential was refused or is not usable: the executor ends the tenant
/// `unreachable`. Fixed words: the vendor's and the loader's own text (a file
/// path, an account) never reach a result.
fn refused_credential(tenant: &str, status: Option<u16>) -> ConnectorError {
    ConnectorError::authentication(
        PLATFORM,
        tenant,
        status,
        format!("Google SecOps refused the backtest's credentials for {tenant}"),
    )
}

/// What went wrong with an HTTP answer, in fixed words: the class and the
/// status, never the tenant's text.
fn failure(tenant: &str, what: &str, status: u16) -> ConnectorError {
    match status {
        401 | 403 => ConnectorError::authentication(
            PLATFORM,
            tenant,
            Some(status),
            format!(
                "Google SecOps refused the credential for the {what} on {tenant} (HTTP {status})"
            ),
        ),
        status if crate::error::is_inconclusive(status) => ConnectorError::inconclusive(
            PLATFORM,
            tenant,
            status,
            format!("Google SecOps answered the {what} on {tenant} with HTTP {status}"),
            None,
        ),
        status => ConnectorError::refused(
            PLATFORM,
            tenant,
            Some(status),
            format!("Google SecOps refused the {what} on {tenant} (HTTP {status})"),
            None,
        ),
    }
}

/// A coded failure of the connector (the credentials, the sign-in): a refused
/// credential in fixed words, any other error as it is.
fn tenant_failure(tenant: &str, error: CodedError) -> ConnectorError {
    match *error.error {
        ConnectorError::Authentication { status, .. } => refused_credential(tenant, status),
        other => other,
    }
}

/// The gRPC status a name stands for.
fn status_named(name: &str) -> Option<i64> {
    match name {
        "UNAUTHENTICATED" => Some(16),
        "PERMISSION_DENIED" => Some(7),
        "RESOURCE_EXHAUSTED" => Some(8),
        "DEADLINE_EXCEEDED" => Some(4),
        "UNAVAILABLE" => Some(14),
        "INTERNAL" => Some(13),
        "ABORTED" => Some(10),
        _ => None,
    }
}

/// The error of an answer's `error` object, by its `code` (a number, or a
/// string of digits), else its `status` name, never by the words of its
/// message. A number below 100 is a gRPC status, above it an HTTP one.
fn error_of_code(tenant: &str, error: &Value) -> ConnectorError {
    let code = match error.get("code").or_else(|| error.get("status")) {
        Some(Value::Number(number)) => number.as_i64(),
        Some(Value::String(text)) => text
            .trim()
            .parse::<i64>()
            .ok()
            .or_else(|| status_named(text)),
        _ => None,
    };
    match code {
        // The credential: unauthenticated and permission denied, and their
        // HTTP numbers.
        // The status is the HTTP one the code stands for (16 is 401, 7 is 403).
        Some(16 | 401) => refused_credential(tenant, Some(401)),
        Some(7 | 403) => refused_credential(tenant, Some(403)),
        // The service could not finish, with the HTTP status the code stands
        // for: resource exhausted, unavailable, deadline exceeded, internal,
        // aborted, or the HTTP number itself.
        Some(8 | 429) => inconclusive(tenant, 429, "reported an error running the test rule"),
        Some(14 | 503) => inconclusive(tenant, 503, "reported an error running the test rule"),
        Some(4 | 504) => inconclusive(tenant, 504, "reported an error running the test rule"),
        Some(13 | 500) => inconclusive(tenant, 500, "reported an error running the test rule"),
        Some(502) => inconclusive(tenant, 502, "reported an error running the test rule"),
        Some(10) => inconclusive(tenant, 409, "reported an error running the test rule"),
        // Anything else is a rule the test rule refuses (invalid argument,
        // not found, failed precondition, a code not known).
        _ => ConnectorError::refused(
            PLATFORM,
            tenant,
            code.and_then(|code| u16::try_from(code).ok())
                .filter(|code| *code >= 100),
            format!("Google SecOps reported an error running the rule on {tenant}"),
            None,
        ),
    }
}

// ---- time ----

/// One call of a backtest: the window it asks the test rule for, and the
/// part of it whose detections it keeps.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Part {
    /// What the call asks for: `keep`, and `overlap` before it when the call
    /// continues one before it.
    ask: TimeWindow,
    /// The call's own half-open window. The keeps of a backtest tile its
    /// window, so a detection belongs to exactly one.
    keep: TimeWindow,
}

/// `window` cut into calls of at most [`NATIVE_CHUNK`] asked for. A call that
/// continues one before it (every call but the first of a window that does not
/// continue another request) also asks for `overlap` before its own window, so
/// a match whose events fall on both sides of the boundary is seen whole by
/// the call that keeps its detection; its own window is `overlap` shorter, so
/// that the call is never longer than the vendor's 14 days. An empty window
/// has no calls.
fn parts(window: TimeWindow, continues: bool, overlap: Duration) -> Vec<Part> {
    let (Ok(full), Ok(overlap)) = (
        jiff::SignedDuration::try_from(NATIVE_CHUNK),
        jiff::SignedDuration::try_from(overlap),
    ) else {
        return vec![Part {
            ask: window,
            keep: window,
        }];
    };
    let mut out = Vec::new();
    let mut start = window.start;
    while start < window.end {
        let overlapped = continues || !out.is_empty();
        let length = if overlapped { full - overlap } else { full };
        let end = start
            .checked_add(length)
            .map_or(window.end, |end| end.min(window.end));
        let ask_start = if overlapped {
            start.checked_sub(overlap).unwrap_or(start)
        } else {
            start
        };
        out.push(Part {
            ask: TimeWindow {
                start: ask_start,
                end,
            },
            keep: TimeWindow { start, end },
        });
        start = end;
    }
    out
}

/// The pacer's key for a tenant: a digest, so the pacer holds no name.
fn key_of(tenant: &str) -> u64 {
    let mut hasher = DefaultHasher::new();
    tenant.hash(&mut hasher);
    hasher.finish()
}

// ---- the call ----

/// What one send came to.
enum Sent {
    /// An answer.
    Done(Answer),
    /// The call was cut: the client's timeout (`408`) or a gateway's (`504`).
    Cut(u16),
    /// The tenant took none of it: a status the retry policy resends.
    Limited(u16, Option<String>),
}

/// The test rule's answer to one call.
struct Call {
    detections: Vec<(String, Timestamp)>,
    truncated: bool,
}

/// What the tenant's setup and credentials come to.
struct Setup {
    instance: Instance,
    scope: Option<String>,
}

impl GoogleSecops {
    /// The instance and its credentials, loaded; a credential that is not
    /// set or cannot be read is the tenant's, in fixed words.
    fn backtest_setup(
        &self,
        cx: TenantContext<'_>,
    ) -> Result<(Setup, Arc<crate::google_secops::auth::Authorizer>), ConnectorError> {
        let tenant = cx.tenant.label.tenant.as_str();
        let instance = Instance::of(cx.tenant)?;
        let authorizer = self
            .authorizer(cx.tenant)
            .map_err(|error| tenant_failure(tenant, error))?;
        let scope = instance.scope(cx.tenant);
        Ok((Setup { instance, scope }, authorizer))
    }

    /// One send of a request: a place in the window of `pacer`, the token, the
    /// request, and what the status makes of it.
    async fn send_once(
        &self,
        cx: TenantContext<'_>,
        pacer: &Pacer,
        authorizer: &crate::google_secops::auth::Authorizer,
        request: crate::transport::RequestBuilder,
    ) -> Result<Sent, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        pacer.wait(key_of(&tenant), cx.cancel).await?;
        let headers = authorizer
            .headers(cx)
            .await
            .map_err(|error| tenant_failure(&tenant, error))?;
        let mut request = request.header("Accept", "application/json").read_only();
        for (name, value) in headers {
            // The bearer token is a credential, marked so its echo is masked;
            // the only other header is the quota project, an identifier.
            request = match name {
                n if n.eq_ignore_ascii_case("authorization") => {
                    request.secret_header("Authorization", value)
                }
                n if n.eq_ignore_ascii_case("x-goog-user-project") => {
                    request.header("x-goog-user-project", value)
                }
                // Any other header the authorizer may add is not sent until
                // it is named here and classed.
                _ => request,
            };
        }
        let built = request.build().map_err(|error| ConnectorError::Setup {
            platform: PLATFORM.into(),
            tenant: tenant.clone(),
            message: error.describe(),
        })?;
        let credentials = crate::answer::Credentials::of(&built);
        let started = std::time::Instant::now();
        let response = match cx.http.send(built, cx.cancel).await {
            Ok(response) => response,
            Err(ConnectorError::Timeout { .. }) => return Ok(Sent::Cut(408)),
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
            Err(ConnectorError::Timeout { .. }) => return Ok(Sent::Cut(408)),
            Err(error) => return Err(error),
        };
        Ok(match status {
            // The server's own limit: nothing to count, and a run that long is
            // not run again.
            504 => Sent::Cut(504),
            408 | 429 | 502 | 503 => Sent::Limited(status, retry_after),
            _ => Sent::Done(Answer::new(
                status,
                content_type,
                body,
                started.elapsed(),
                &credentials,
            )),
        })
    }

    /// Sends the request `build` makes until it is answered, each send through
    /// `pacer` (and, with `slot`, one at a time): the retry loop is ours, the
    /// transport retries nothing (no request is marked idempotent).
    async fn send(
        &self,
        cx: TenantContext<'_>,
        pacer: &Pacer,
        slot: Option<&Semaphore>,
        authorizer: &crate::google_secops::auth::Authorizer,
        what: &str,
        build: impl Fn() -> crate::transport::RequestBuilder,
    ) -> Result<Answer, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        let _slot = match slot {
            Some(slot) => Some(tokio::select! {
                slot = slot.acquire() => slot.map_err(|_| ConnectorError::Cancelled)?,
                () = cx.cancel.cancelled() => return Err(ConnectorError::Cancelled),
            }),
            None => None,
        };
        let last = AtomicU16::new(0);
        let fetched = self
            .pace
            .retry
            .wait_out(pacer.clock(), cx.cancel, || async {
                match self.send_once(cx, pacer, authorizer, build()).await? {
                    Sent::Done(answer) => Ok::<_, ConnectorError>(Attempt::Done(Ok(answer))),
                    Sent::Cut(status) => Ok(Attempt::Done(Err(status))),
                    Sent::Limited(status, retry_after) => {
                        last.store(status, Ordering::Relaxed);
                        Ok(Attempt::RateLimited(retry_after))
                    }
                }
            })
            .await?;
        match fetched {
            Some(Ok(answer)) => Ok(answer),
            Some(Err(status)) => Err(inconclusive(
                &tenant,
                status,
                &format!("cut the {what} (HTTP {status} or the client's timeout)"),
            )),
            None => Err(failure(&tenant, what, last.load(Ordering::Relaxed))),
        }
    }

    /// One test-rule call over `part`.
    async fn test_rule(
        &self,
        cx: TenantContext<'_>,
        setup: &Setup,
        authorizer: &crate::google_secops::auth::Authorizer,
        text: &str,
        part: TimeWindow,
    ) -> Result<Call, ConnectorError> {
        let tenant = cx.tenant.label.tenant.as_str();
        let body = test_rule_body(text, part, setup.scope.as_deref(), tenant)?;
        let url = format!(
            "{}/v1alpha/{}/legacy:legacyRunTestRule",
            setup.instance.endpoint.trim_end_matches('/'),
            setup.instance.resource
        );
        let answer = self
            .send(
                cx,
                &self.pace.test_rule,
                Some(&self.pace.slot),
                authorizer,
                "test rule",
                || {
                    cx.http
                        .request(crate::transport::Method::POST, &url)
                        .header("Content-Type", "application/json")
                        .body(body.clone())
                },
            )
            .await?;
        if answer.status != 200 {
            return Err(failure(tenant, "test rule", answer.status));
        }
        read_call(&answer.body, tenant)
    }

    async fn run_test_rule(
        &self,
        cx: TenantContext<'_>,
        request: &NativeRequest,
    ) -> Result<NativeAlerts, ConnectorError> {
        let tenant = cx.tenant.label.tenant.as_str();
        let Some(text) = request
            .compiled
            .get("text")
            .and_then(Json::as_str)
            .filter(|text| !text.trim().is_empty())
        else {
            return Err(ConnectorError::refused(
                PLATFORM,
                tenant,
                None,
                format!("the compiled rule for Google SecOps '{tenant}' has no text to test"),
                None,
            ));
        };
        let (setup, authorizer) = self.backtest_setup(cx)?;
        // How far back a match reaches: the overlap of every call that
        // continues one before it. A window that cannot be read leaves no
        // overlap, and a count that has a boundary is a lower bound.
        let (overlap, known) = match lookback(text) {
            Lookback::None => (Duration::ZERO, true),
            Lookback::Window(window) if window < NATIVE_CHUNK => (window, true),
            Lookback::Window(_) | Lookback::Unknown => (Duration::ZERO, false),
        };
        let continues = request.invocation.chunk > 0;
        let calls = parts(request.window, continues, overlap);
        let mut out = NativeAlerts::default();
        if continues {
            out.state_resets.push(request.window.start);
        }
        // A boundary a match may straddle, and no way to say how far: what
        // the count lacks cannot be told. `NativeAlerts` has no `partial`;
        // `truncated` is its lower bound.
        if !known && (continues || calls.len() > 1) {
            out.truncated = true;
        }
        let mut read = Parts::new(calls.len());
        let mut seen: HashSet<String> = HashSet::new();
        for (index, part) in calls.into_iter().enumerate() {
            if index > 0 {
                out.state_resets.push(part.keep.start);
            }
            let call = self
                .test_rule(cx, &setup, &authorizer, text, part.ask)
                .await?;
            read.add(Extent::of(false, call.truncated));
            for (id, at) in call.detections {
                // Only the call's own `[start, end)`. What lies before it (the
                // overlap) was the call before's, which kept it; what lies
                // past it is never asked for. Dropping them is right because
                // the overlap makes each call see its matches whole: a
                // detection is counted by the call whose window holds its
                // time, once.
                if at < part.keep.start || at >= part.keep.end {
                    continue;
                }
                if !id.is_empty() && !seen.insert(id) {
                    continue;
                }
                out.alerts.push(Alert::new(at));
            }
        }
        out.truncated |= read.extent().lower_bound();
        Ok(out)
    }

    async fn read_source_events(
        &self,
        cx: TenantContext<'_>,
        request: &SourceRequest,
    ) -> Result<SourceEvents, ConnectorError> {
        let tenant = cx.tenant.label.tenant.as_str();
        // The rule's sources are counted each and summed (the spec); a filter
        // of one source is its `count_query`.
        let filter = &request.filter;
        let queries: Vec<&str> = if filter.sources.len() > 1 {
            filter.sources.iter().map(|source| source.trim()).collect()
        } else {
            vec![filter.count_query.trim()]
        };
        if filter.sources.is_empty() || queries.iter().any(|query| query.is_empty()) {
            return Err(inconclusive(
                tenant,
                200,
                "cannot tell which events the rule reads",
            ));
        }
        let (setup, authorizer) = self.backtest_setup(cx)?;
        let mut events = 0_u64;
        let mut read = Parts::new(queries.len());
        for query in queries {
            let found = self
                .count_events(cx, &setup, &authorizer, query, request.span)
                .await?;
            events = events.saturating_add(found.events);
            read.add(Extent::of(found.partial, false));
        }
        Ok(SourceEvents {
            events,
            partial: read.extent().lower_bound(),
        })
    }

    /// The events matching the UDM filter `query` over `span`, one search.
    async fn count_events(
        &self,
        cx: TenantContext<'_>,
        setup: &Setup,
        authorizer: &crate::google_secops::auth::Authorizer,
        query: &str,
        span: TimeWindow,
    ) -> Result<SourceEvents, ConnectorError> {
        let tenant = cx.tenant.label.tenant.as_str();
        // The API takes at most 10,000: more is coerced to it, so a search
        // that returns that many is capped, and said so.
        let params = [
            ("query", query.to_owned()),
            ("queryDialect", "YL2".to_owned()),
            ("timeRange.startTime", TimeWindow::utc_z(span.start)),
            ("timeRange.endTime", TimeWindow::utc_z(span.end)),
            ("limit", MAX_UDM_LIMIT.to_string()),
        ];
        let url = format!(
            "{}/v1/{}:udmSearch?{}",
            setup.instance.endpoint.trim_end_matches('/'),
            setup.instance.resource,
            url::form_urlencoded::Serializer::new(String::new())
                .extend_pairs(params.iter().map(|(key, value)| (*key, value.as_str())))
                .finish()
        );
        let answer = self
            .send(cx, &self.pace.search, None, authorizer, "search", || {
                cx.http.request(crate::transport::Method::GET, &url)
            })
            .await?;
        if answer.status != 200 {
            return Err(failure(tenant, "search", answer.status));
        }
        read_search(&answer.body, tenant)
    }
}

/// The body of a test-rule call: the rule's text, the window, `maxResults` and
/// the scope when the tenant names one.
fn test_rule_body(
    text: &str,
    part: TimeWindow,
    scope: Option<&str>,
    tenant: &str,
) -> Result<Vec<u8>, ConnectorError> {
    let mut range = Object::new();
    range.insert("startTime".into(), Json::Str(TimeWindow::utc_z(part.start)));
    range.insert("endTime".into(), Json::Str(TimeWindow::utc_z(part.end)));
    let mut body = Object::new();
    body.insert("text".into(), Json::Str(text.to_owned()));
    body.insert("timeRange".into(), Json::Object(range));
    body.insert(
        "maxResults".into(),
        Json::Int(i64::try_from(MAX_DETECTIONS).unwrap_or(i64::MAX)),
    );
    if let Some(scope) = scope {
        body.insert("scope".into(), Json::Str(scope.to_owned()));
    }
    serde_json::to_vec(&Json::Object(body)).map_err(|_| ConnectorError::Setup {
        platform: PLATFORM.into(),
        tenant: tenant.to_owned(),
        message: "the backtest's request cannot be written".into(),
    })
}

/// The detections of a test-rule answer: every message read. An `error`, a
/// warning or a stream that stopped before 100 percent is no complete count.
fn read_call(body: &[u8], tenant: &str) -> Result<Call, ConnectorError> {
    let value: Value = serde_json::from_slice(body).map_err(|_| unreadable(tenant, "test rule"))?;
    let messages: Vec<&Value> = match &value {
        Value::Array(items) => items.iter().collect(),
        Value::Object(_) => vec![&value],
        _ => return Err(unreadable(tenant, "test rule")),
    };
    let mut call = Call {
        detections: Vec::new(),
        truncated: false,
    };
    let mut progress = 0_u64;
    let mut warned = false;
    for message in messages {
        // An error in any message, before or after detections, is the call's:
        // the first one is read, by its code.
        if let Some(error) = message.get("error").filter(|error| !error.is_null()) {
            return Err(error_of_code(tenant, error));
        }
        if message
            .get("warnings")
            .and_then(Value::as_array)
            .is_some_and(|warnings| warnings.iter().any(|w| !is_blank(w)))
        {
            warned = true;
        }
        if says_more(message.get("tooManyDetections")) {
            call.truncated = true;
        }
        if let Some(percent) = message.get("progressPercent").and_then(Value::as_u64) {
            progress = progress.max(percent);
        }
        let listed = message
            .get("detections")
            .and_then(Value::as_array)
            .map_or(&[][..], Vec::as_slice);
        for detection in listed {
            let at = detection_time(detection).ok_or_else(|| unreadable(tenant, "test rule"))?;
            let id = detection
                .get("id")
                .and_then(Value::as_str)
                .unwrap_or_default()
                .to_owned();
            call.detections.push((id, at));
        }
    }
    // The API coerces `maxResults` to its cap, so a call that returns that many
    // may have been cut with no flag: a lower bound, never complete.
    if call.detections.len() >= MAX_DETECTIONS {
        call.detections.truncate(MAX_DETECTIONS);
        call.truncated = true;
    }
    if warned {
        return Err(inconclusive(
            tenant,
            200,
            "reported warnings running the test rule",
        ));
    }
    // A stream that stops early is cut; one that stopped because it holds all
    // it will give (`tooManyDetections`) is complete as far as it goes.
    if progress < 100 && !call.truncated {
        return Err(inconclusive(
            tenant,
            200,
            "ended the test rule's stream before it finished",
        ));
    }
    Ok(call)
}

fn is_blank(value: &Value) -> bool {
    value.as_str().is_some_and(|text| text.trim().is_empty())
}

/// A detection's time: its `detectionTime`, else the end of its `timeWindow`.
fn detection_time(detection: &Value) -> Option<Timestamp> {
    detection
        .get("detectionTime")
        .or_else(|| detection.pointer("/timeWindow/endTime"))?
        .as_str()?
        .parse()
        .ok()
}

/// Whether `flag` says there is more than the answer holds, as
/// `reply::says_more` reads it: one that can't be read is no proof of a whole
/// answer.
fn says_more(flag: Option<&Value>) -> bool {
    !matches!(flag, None | Some(Value::Null | Value::Bool(false)))
}

/// A `udmSearch` answer as the events it holds: its `events` (a list, or an
/// object whose own `events` are the list, as `google_secops::search` reads
/// it; absent or null is none), `partial` when it says more are available
/// (`moreDataAvailable`, `stats.tooManyResults`) or holds as many as the API
/// returns ([`MAX_UDM_LIMIT`], which it caps a search at). Any other `events`
/// is unreadable, never zero.
fn read_search(body: &[u8], tenant: &str) -> Result<SourceEvents, ConnectorError> {
    let value: Value = serde_json::from_slice(body).map_err(|_| unreadable(tenant, "search"))?;
    if !value.is_object() {
        return Err(unreadable(tenant, "search"));
    }
    let listed = |member: Option<&Value>| match member {
        None | Some(Value::Null) => Some(0),
        Some(Value::Array(items)) => Some(items.len()),
        Some(_) => None,
    };
    let events = match value.get("events") {
        Some(Value::Object(nested)) => listed(nested.get("events")),
        other => listed(other),
    }
    .ok_or_else(|| unreadable(tenant, "search"))?;
    let flagged = ["/moreDataAvailable", "/stats/tooManyResults"]
        .iter()
        .any(|pointer| says_more(value.pointer(pointer)));
    Ok(SourceEvents {
        events: u64::try_from(events).unwrap_or(u64::MAX),
        partial: flagged || events >= MAX_UDM_LIMIT,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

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
    fn the_default_pace_waits_longer_than_the_server_and_sends_three_runs_a_minute() {
        let pace = Pace::default();
        assert!(REQUEST_TIMEOUT > SERVER_WAIT);
        assert_eq!(pace.runs().limit(), 3);
        assert_eq!(pace.runs().window(), Duration::from_secs(60));
        assert_eq!(pace.searches().limit(), SEARCHES_PER_MINUTE);
        assert_eq!(pace.slot.available_permits(), 1);
    }

    fn part(ask: &str, from: &str, to: &str) -> Part {
        Part {
            ask: window(ask, to),
            keep: window(from, to),
        }
    }

    #[test]
    fn a_window_is_cut_into_calls_of_at_most_14_days_asked_for() {
        let none = Duration::ZERO;
        let calls = |to: &str, continues, overlap| {
            parts(window("2026-12-01T00:00:00Z", to), continues, overlap)
        };
        assert_eq!(calls("2026-12-01T00:00:00Z", false, none), Vec::new());
        assert_eq!(
            calls("2026-12-14T23:59:59Z", false, none),
            vec![part(
                "2026-12-01T00:00:00Z",
                "2026-12-01T00:00:00Z",
                "2026-12-14T23:59:59Z"
            )]
        );
        assert_eq!(
            calls("2026-12-15T00:00:00Z", false, none),
            vec![part(
                "2026-12-01T00:00:00Z",
                "2026-12-01T00:00:00Z",
                "2026-12-15T00:00:00Z"
            )]
        );
        assert_eq!(
            calls("2026-12-15T00:00:01Z", false, none),
            vec![
                part(
                    "2026-12-01T00:00:00Z",
                    "2026-12-01T00:00:00Z",
                    "2026-12-15T00:00:00Z"
                ),
                part(
                    "2026-12-15T00:00:00Z",
                    "2026-12-15T00:00:00Z",
                    "2026-12-15T00:00:01Z"
                ),
            ]
        );
    }

    #[test]
    fn a_call_that_continues_another_asks_from_the_overlap_and_keeps_less() {
        let five = Duration::from_mins(5);
        let calls =
            |to: &str, continues| parts(window("2026-12-01T00:00:00Z", to), continues, five);
        // The first call of a window that begins a backtest has nothing before
        // it; the second asks from five minutes earlier.
        assert_eq!(
            calls("2026-12-15T00:00:01Z", false),
            vec![
                part(
                    "2026-12-01T00:00:00Z",
                    "2026-12-01T00:00:00Z",
                    "2026-12-15T00:00:00Z"
                ),
                part(
                    "2026-12-14T23:55:00Z",
                    "2026-12-15T00:00:00Z",
                    "2026-12-15T00:00:01Z"
                ),
            ]
        );
        // A window that continues one before it asks from before its start,
        // and keeps five minutes less than 14 days a call: 3 calls here.
        let continued = calls("2026-12-29T00:00:00Z", true);
        assert_eq!(continued.len(), 3);
        assert_eq!(
            continued[0],
            part(
                "2026-11-30T23:55:00Z",
                "2026-12-01T00:00:00Z",
                "2026-12-14T23:55:00Z"
            )
        );
        assert_eq!(continued[1].keep.start, continued[0].keep.end);
        assert_eq!(continued[2].keep.end, at("2026-12-29T00:00:00Z"));
        // Never a call over 14 days asked for.
        for call in continued {
            assert!(call.ask.end.duration_since(call.ask.start).as_secs() <= 14 * 86_400);
        }
    }

    #[test]
    fn a_status_code_is_classed_by_number_or_name() {
        let class = |error: serde_json::Value| match error_of_code("t", &error) {
            ConnectorError::Authentication { .. } => "authentication",
            ConnectorError::Inconclusive { status, .. } => {
                Box::leak(format!("inconclusive {status}").into_boxed_str())
            }
            ConnectorError::Refused { .. } => "refused",
            other => panic!("{other:?}"),
        };
        for (code, expected) in [
            (16, "authentication"),
            (7, "authentication"),
            (401, "authentication"),
            (403, "authentication"),
            (8, "inconclusive 429"),
            (10, "inconclusive 409"),
            (4, "inconclusive 504"),
            (13, "inconclusive 500"),
            (14, "inconclusive 503"),
            (429, "inconclusive 429"),
            (500, "inconclusive 500"),
            (502, "inconclusive 502"),
            (503, "inconclusive 503"),
            (504, "inconclusive 504"),
            (3, "refused"),
            (5, "refused"),
            (0, "refused"),
            (400, "refused"),
        ] {
            assert_eq!(class(serde_json::json!({"code": code})), expected, "{code}");
        }
        for (name, expected) in [
            ("UNAUTHENTICATED", "authentication"),
            ("PERMISSION_DENIED", "authentication"),
            ("RESOURCE_EXHAUSTED", "inconclusive 429"),
            ("DEADLINE_EXCEEDED", "inconclusive 504"),
            ("UNAVAILABLE", "inconclusive 503"),
            ("INTERNAL", "inconclusive 500"),
            ("ABORTED", "inconclusive 409"),
            ("INVALID_ARGUMENT", "refused"),
            ("A TIMEOUT IN WORDS", "refused"),
        ] {
            assert_eq!(
                class(serde_json::json!({"status": name})),
                expected,
                "{name}"
            );
        }
        // A string of digits is a number.
        assert_eq!(class(serde_json::json!({"code": "16"})), "authentication");
        assert_eq!(
            class(serde_json::json!({"code": " 14 "})),
            "inconclusive 503"
        );
        // The code wins over the name; neither is a refusal of the rule.
        assert_eq!(
            class(serde_json::json!({"code": 3, "status": "UNAVAILABLE"})),
            "refused"
        );
        assert_eq!(
            class(serde_json::json!({"message": "unavailable"})),
            "refused"
        );
    }

    #[test]
    fn a_detections_time_is_its_own_then_its_windows_end() {
        let time = |value: serde_json::Value| detection_time(&value);
        assert_eq!(
            time(serde_json::json!({"detectionTime": "2026-12-01T10:00:00Z"})),
            Some(at("2026-12-01T10:00:00Z"))
        );
        assert_eq!(
            time(serde_json::json!({"timeWindow": {"endTime": "2026-12-01T10:05:00Z"}})),
            Some(at("2026-12-01T10:05:00Z"))
        );
        assert_eq!(
            time(serde_json::json!({
                "detectionTime": "2026-12-01T10:00:00Z",
                "timeWindow": {"endTime": "2026-12-01T10:05:00Z"},
            })),
            Some(at("2026-12-01T10:00:00Z"))
        );
        assert_eq!(
            time(serde_json::json!({"detectionTime": "yesterday"})),
            None
        );
        assert_eq!(time(serde_json::json!({"detectionTime": 5})), None);
        assert_eq!(time(serde_json::json!({})), None);
    }

    #[test]
    fn the_production_connector_uses_the_process_wide_pace() {
        use crate::Environment;
        // Two connectors, as an MCP server and a command line run make, share
        // the one pace and so the vendor's 3 calls a minute; a private pace
        // there would give each its own.
        let first = GoogleSecops::new(Environment::default());
        let second = GoogleSecops::new(Environment::default());
        assert!(Arc::ptr_eq(&first.pace, &second.pace));
        assert!(Arc::ptr_eq(&first.pace, &Pace::shared()));
        // A connector given its own pace is not on the shared one.
        let own = GoogleSecops::new(Environment::default()).paced(Pace::default());
        assert!(!Arc::ptr_eq(&own.pace, &Pace::shared()));
        // A call counted on one is counted on the other.
        let key = key_of("tenant-shared-pace-test");
        let held: Vec<_> = (0..3).map(|_| first.pace.runs().reserve(key)).collect();
        assert_eq!(held, vec![None, None, None]);
        assert!(second.pace.runs().reserve(key).is_some());
    }

    #[test]
    fn a_pacers_key_is_the_tenants_and_holds_no_name() {
        assert_eq!(key_of("soc"), key_of("soc"));
        assert_ne!(key_of("soc"), key_of("soc-eu"));
    }

    #[test]
    fn the_body_names_the_scope_only_when_there_is_one() {
        let span = window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z");
        let body = |scope| {
            serde_json::from_slice::<serde_json::Value>(
                &test_rule_body("rule r {}", span, scope, "t").unwrap(),
            )
            .unwrap()
        };
        assert_eq!(body(None).get("scope"), None);
        assert_eq!(body(Some("s"))["scope"], "s");
        assert_eq!(body(None)["maxResults"], 10_000);
    }

    #[test]
    fn only_a_false_flag_says_a_test_run_gave_every_detection() {
        for (flag, truncated) in [
            ("true", true),
            (r#""true""#, true),
            ("false", false),
            ("null", false),
        ] {
            let body = format!(r#"[{{"tooManyDetections": {flag}, "progressPercent": 100}}]"#);
            let call = read_call(body.as_bytes(), "t").unwrap();
            assert_eq!(call.truncated, truncated, "{flag}");
        }
    }

    #[test]
    fn a_search_counts_its_events_and_says_when_more_remain() {
        let read = |body: &str| read_search(body.as_bytes(), "t").unwrap();
        assert_eq!(
            read(r#"{"events": [{}, {}]}"#),
            SourceEvents {
                events: 2,
                partial: false
            }
        );
        assert_eq!(
            read(r#"{"events": [{}], "moreDataAvailable": true}"#),
            SourceEvents {
                events: 1,
                partial: true
            }
        );
        assert_eq!(
            read(r#"{"events": [{}], "moreDataAvailable": "true"}"#),
            SourceEvents {
                events: 1,
                partial: true
            }
        );
        assert_eq!(
            read(r#"{"moreDataAvailable": false}"#),
            SourceEvents {
                events: 0,
                partial: false
            }
        );
        assert!(read_search(b"[]", "t").is_err());
        assert!(read_search(b"no", "t").is_err());
    }
}
