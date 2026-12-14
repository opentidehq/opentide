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
//! - **Clamped.** A detection counts at its `detectionTime` (else the end of
//!   its `timeWindow`) and only inside the call's own `[start, end)`. Adjacent
//!   calls tile, so a detection at the boundary counts once, in the call that
//!   starts there. A detection seen twice (one `id`) is one.
//! - **Truncated.** `tooManyDetections`, or more than [`MAX_DETECTIONS`]
//!   detections in one call, is `truncated`: a lower bound, never complete.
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
//! The request is given up after [`REQUEST_TIMEOUT`], longer than the wait
//! [`SERVER_WAIT`] opentide allows the server, so the tenant's shorter read
//! timeout never cuts a long run. A timeout, a `504` and a stream that stops
//! early cut the call: [`ConnectorError::Inconclusive`], and the executor ends
//! the tenant `incomplete`, never `within`. Nothing here is idempotent for the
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
//! `source_filter` returns `None` for YARA-L ([`opentide_analysis`], 06b), so
//! this file reads the rule's own `events` block ([`source_filter`], on the
//! syntax tree, `opentide-yaral`): the UDM event types and log types each
//! event variable is bound to. [`Backtester::source_events`] counts the events
//! of that filter with `udmSearch`, by returned events (at most 10,000: a
//! search that has more says `moreDataAvailable`, and the count is then
//! `partial`, a lower bound that is still not zero). A rule whose source cannot
//! be determined (an event variable with no literal `metadata.event_type` or
//! `metadata.log_type`) has no filter, and a request with none is
//! `Inconclusive`: cannot say, never 0.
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
use std::sync::Arc;
use std::sync::atomic::{AtomicU16, Ordering};
use std::time::Duration;

use jiff::Timestamp;
use opentide_analysis::backtest::SourceFilter;
use opentide_compile::Json;
use opentide_compile::backtest::Alert;
use opentide_compile::json::Object;
use opentide_yaral::syntax::{SyntaxKind, SyntaxNode};
use serde_json::Value;
use tokio::sync::Semaphore;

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

/// How long the client waits for one call: longer than [`SERVER_WAIT`], or the
/// tenant's read timeout would cut a run the server is still making. The
/// executor's `Limits.request_timeout` (#3698) replaces it when it lands.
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
    timeout: Duration,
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

impl Pace {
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
            timeout: REQUEST_TIMEOUT,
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

    /// The same pace giving up on a call after `timeout`: by default
    /// [`REQUEST_TIMEOUT`].
    #[must_use]
    pub fn timeout(mut self, timeout: Duration) -> Self {
        self.timeout = timeout;
        self
    }
}

/// Google SecOps's backtester is [`GoogleSecops`]'s.
impl Backtester for GoogleSecops {
    fn limits(&self) -> Limits {
        Limits {
            // `rows` and `bins` are not this platform's: the plan is native.
            max_span: NATIVE_CHUNK,
            max_rows: MAX_DETECTIONS as u64,
            native_chunk: Some(NATIVE_CHUNK),
            // One test run at a time: 3 a minute is the limit.
            concurrency: 1,
            per_minute: Some(u32::try_from(CALLS_PER_MINUTE).unwrap_or(u32::MAX)),
        }
    }

    /// SecOps keeps 12 months by default (the extraction says so); this
    /// credential is not asked to read the tenant's setting: not known.
    fn retention<'a>(
        &'a self,
        _cx: TenantContext<'a>,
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
        format!("{what} is not a Google SecOps backtest (google_secops '{tenant}'): it is native"),
        None,
    )
}

/// An answer that is not the shape its API has.
fn unreadable(tenant: &str, what: &str) -> ConnectorError {
    ConnectorError::refused(
        PLATFORM,
        tenant,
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
fn refused_credential(tenant: &str) -> ConnectorError {
    ConnectorError::authentication(
        PLATFORM,
        tenant,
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
            format!("Google SecOps refused the {what} on {tenant} (HTTP {status})"),
            None,
        ),
    }
}

/// A coded failure of the connector (the credentials, the sign-in): a refused
/// credential in fixed words, any other error as it is.
fn tenant_failure(tenant: &str, error: CodedError) -> ConnectorError {
    match *error.error {
        ConnectorError::Authentication { .. } => refused_credential(tenant),
        other => other,
    }
}

/// The error of an answer's `error` object, by its gRPC status `code` (a
/// number, else the `status` name), never by the words of its message.
fn error_of_code(tenant: &str, error: &Value) -> ConnectorError {
    let number = match error.get("code").or_else(|| error.get("status")) {
        Some(Value::Number(number)) => number.as_i64(),
        Some(Value::String(name)) => match name.as_str() {
            "UNAUTHENTICATED" => Some(16),
            "PERMISSION_DENIED" => Some(7),
            "RESOURCE_EXHAUSTED" => Some(8),
            "DEADLINE_EXCEEDED" => Some(4),
            "UNAVAILABLE" => Some(14),
            "INTERNAL" => Some(13),
            "ABORTED" => Some(10),
            _ => None,
        },
        _ => None,
    };
    match number {
        // The credential: unauthenticated and permission denied, and their
        // HTTP numbers.
        Some(16 | 7 | 401 | 403) => refused_credential(tenant),
        // The service could not finish: resource exhausted, aborted,
        // deadline exceeded, internal, unavailable (and their HTTP numbers).
        Some(8 | 10 | 4 | 13 | 14 | 429 | 500 | 502 | 503 | 504) => {
            inconclusive(tenant, 0, "reported an error running the test rule")
        }
        // Anything else is a rule the test rule refuses (invalid argument,
        // not found, failed precondition, a code not known).
        _ => ConnectorError::refused(
            PLATFORM,
            tenant,
            format!("Google SecOps reported an error running the rule on {tenant}"),
            None,
        ),
    }
}

// ---- time ----

/// `window` cut into spans of at most `length`, in order: the last is the
/// rest. An empty window has none.
fn chunks(window: TimeWindow, length: Duration) -> Vec<TimeWindow> {
    let step = match jiff::SignedDuration::try_from(length) {
        Ok(step) if !step.is_zero() => step,
        _ => return vec![window],
    };
    let mut parts = Vec::new();
    let mut start = window.start;
    while start < window.end {
        let end = start
            .checked_add(step)
            .map_or(window.end, |end| end.min(window.end));
        parts.push(TimeWindow { start, end });
        start = end;
    }
    parts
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
            request = if name.eq_ignore_ascii_case("authorization") {
                request.secret_header("Authorization", value)
            } else {
                request.header("x-goog-user-project", value)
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
                        .timeout(self.pace.timeout)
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
                format!("the compiled rule for Google SecOps '{tenant}' has no text to test"),
                None,
            ));
        };
        let (setup, authorizer) = self.backtest_setup(cx)?;
        let mut out = NativeAlerts::default();
        if request.invocation.chunk > 0 {
            out.state_resets.push(request.window.start);
        }
        let mut seen: HashSet<String> = HashSet::new();
        for (index, part) in chunks(request.window, NATIVE_CHUNK).into_iter().enumerate() {
            if index > 0 {
                out.state_resets.push(part.start);
            }
            let call = self.test_rule(cx, &setup, &authorizer, text, part).await?;
            out.truncated |= call.truncated;
            for (id, at) in call.detections {
                // The call's own `[start, end)`: a detection outside it is
                // another call's, never this one's.
                if at < part.start || at >= part.end {
                    continue;
                }
                if !id.is_empty() && !seen.insert(id) {
                    continue;
                }
                out.alerts.push(Alert::new(at));
            }
        }
        Ok(out)
    }

    async fn read_source_events(
        &self,
        cx: TenantContext<'_>,
        request: &SourceRequest,
    ) -> Result<SourceEvents, ConnectorError> {
        let tenant = cx.tenant.label.tenant.as_str();
        let query = request.filter.count_query.trim();
        if query.is_empty() || request.filter.sources.is_empty() {
            return Err(inconclusive(
                tenant,
                200,
                "cannot tell which events the rule reads",
            ));
        }
        let (setup, authorizer) = self.backtest_setup(cx)?;
        let params = [
            ("query", query.to_owned()),
            ("queryDialect", "YL2".to_owned()),
            ("timeRange.startTime", TimeWindow::utc_z(request.span.start)),
            ("timeRange.endTime", TimeWindow::utc_z(request.span.end)),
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
            .send(cx, &self.pace.search, None, &authorizer, "search", || {
                cx.http
                    .request(crate::transport::Method::GET, &url)
                    .timeout(self.pace.timeout)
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
        if message.get("tooManyDetections").and_then(Value::as_bool) == Some(true) {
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
    if call.detections.len() > MAX_DETECTIONS {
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

/// A `udmSearch` answer as the events it holds: its events, `partial` when it
/// says more data is available.
fn read_search(body: &[u8], tenant: &str) -> Result<SourceEvents, ConnectorError> {
    let value: Value = serde_json::from_slice(body).map_err(|_| unreadable(tenant, "search"))?;
    if !value.is_object() {
        return Err(unreadable(tenant, "search"));
    }
    let events = value
        .get("events")
        .and_then(Value::as_array)
        .map_or(0, Vec::len);
    let more = value.get("moreDataAvailable").and_then(Value::as_bool) == Some(true);
    Ok(SourceEvents {
        events: u64::try_from(events).unwrap_or(u64::MAX),
        partial: more,
    })
}

// ---- data presence: the rule's own source ----

/// A rule's source filter: what its `events` block binds each event variable
/// to, read off the syntax tree.
///
/// Each event variable (`$e`) of the block must be bound to at least one
/// literal `metadata.event_type` or `metadata.log_type` (`=`, alone or in an
/// `or` of them on one field); its conditions are anded. The filter's sources
/// are the variables' conditions, and its count query is a UDM search filter
/// matching the events of any of them (a union, so an event two variables
/// read is counted once: the status `no_data` only needs zero).
///
/// `None` when the source cannot be determined: no event variable, a variable
/// with no such literal (`= $name`, a regular expression, a reference list), a
/// rule that does not parse. The caller must say "cannot say", never 0.
#[must_use]
pub fn source_filter(rule_text: &str) -> Option<SourceFilter> {
    let root = opentide_yaral::parse_facts::tree(rule_text);
    let rule = root
        .descendants()
        .find(|node| node.kind() == SyntaxKind::RULE_DECLARATION)?;
    let events = rule
        .descendants()
        .find(|node| node.kind() == SyntaxKind::EVENTS_SECTION)?;
    // A rule that does not parse says nothing sure about its source.
    if opentide_yaral::parse_facts::parse_error_count(rule_text) > 0 {
        return None;
    }
    let mut variables: Vec<Source> = Vec::new();
    for statement in events.children() {
        for expr in conjuncts(&statement) {
            collect(&expr, &mut variables);
        }
    }
    if variables.is_empty() || variables.iter().any(Source::is_open) {
        return None;
    }
    let sources: Vec<String> = variables.iter().map(Source::condition).collect();
    let count_query = match sources.as_slice() {
        [only] => only.clone(),
        many => many
            .iter()
            .map(|source| format!("({source})"))
            .collect::<Vec<_>>()
            .join(" or "),
    };
    Some(SourceFilter::new(sources, count_query))
}

/// What one event variable is bound to.
struct Source {
    variable: String,
    event_types: Vec<String>,
    log_types: Vec<String>,
}

impl Source {
    /// A variable is open while it is bound to neither field: its source is
    /// everything, which the count cannot say.
    fn is_open(&self) -> bool {
        self.event_types.is_empty() && self.log_types.is_empty()
    }

    /// The conditions, as a UDM search filter.
    fn condition(&self) -> String {
        let one = |field: &str, values: &[String]| match values {
            [] => None,
            [value] => Some(format!("{field} = {value}")),
            values => Some(format!(
                "({})",
                values
                    .iter()
                    .map(|value| format!("{field} = {value}"))
                    .collect::<Vec<_>>()
                    .join(" or ")
            )),
        };
        [
            one("metadata.event_type", &self.event_types),
            one("metadata.log_type", &self.log_types),
        ]
        .into_iter()
        .flatten()
        .collect::<Vec<_>>()
        .join(" and ")
    }
}

/// The operands of an `and` chain, parentheses opened; any other node alone.
fn conjuncts(node: &SyntaxNode) -> Vec<SyntaxNode> {
    match node.kind() {
        SyntaxKind::AND_EXPR => node
            .children()
            .flat_map(|child| conjuncts(&child))
            .collect(),
        SyntaxKind::PAREN_EXPR => node
            .children()
            .flat_map(|child| conjuncts(&child))
            .collect(),
        _ => vec![node.clone()],
    }
}

/// The variable of an event field `$e.metadata.event_type`, the field's path
/// and the literal a comparison binds it to, when `node` is such a comparison:
/// `$e.field = "value"` (the string with its quotes, `nocase` kept).
fn binding(node: &SyntaxNode) -> Option<(String, String, String)> {
    if node.kind() != SyntaxKind::COMPARISON {
        return None;
    }
    let mut operands = node.children();
    let (left, right) = (operands.next()?, operands.next()?);
    let is_equal = node
        .children_with_tokens()
        .filter_map(|element| element.into_token())
        .any(|token| token.text() == "=");
    if left.kind() != SyntaxKind::UDM_FIELD || right.kind() != SyntaxKind::LITERAL || !is_equal {
        return None;
    }
    let variable = left
        .children()
        .find(|child| child.kind() == SyntaxKind::VARIABLE)?
        .text()
        .to_string();
    let path: Vec<String> = left
        .children()
        .filter(|child| child.kind() == SyntaxKind::MEMBER)
        .filter_map(|member| {
            member
                .children_with_tokens()
                .filter_map(|element| element.into_token())
                .find(|token| token.kind() == SyntaxKind::FIELD_NAME)
                .map(|token| token.text().to_owned())
        })
        .collect();
    let literal = right.text().to_string();
    if !literal.starts_with('"') {
        return None;
    }
    let nocase = node
        .children_with_tokens()
        .filter_map(|element| element.into_token())
        .any(|token| token.text().eq_ignore_ascii_case("nocase"));
    let value = if nocase {
        format!("{literal} nocase")
    } else {
        literal
    };
    Some((variable, path.join("."), value))
}

/// Records the event types and log types `node` binds, to its variable. An
/// `or` of bindings of one variable and field is a list of values; a binding
/// under any other construct narrows the events further and says nothing the
/// count needs.
fn collect(node: &SyntaxNode, variables: &mut Vec<Source>) {
    let mut record = |variable: String, path: &str, values: Vec<String>| {
        let index = variables
            .iter()
            .position(|source| source.variable == variable)
            .unwrap_or_else(|| {
                variables.push(Source {
                    variable,
                    event_types: Vec::new(),
                    log_types: Vec::new(),
                });
                variables.len() - 1
            });
        match path {
            "metadata.event_type" => variables[index].event_types.extend(values),
            "metadata.log_type" => variables[index].log_types.extend(values),
            _ => {}
        }
    };
    if let Some((variable, path, value)) = binding(node) {
        record(variable, &path, vec![value]);
        return;
    }
    if node.kind() == SyntaxKind::OR_EXPR {
        let alternatives: Vec<_> = node.children().map(|child| binding(&child)).collect();
        if let Some(Some((variable, path, _))) = alternatives.first()
            && alternatives.iter().all(|found| {
                found
                    .as_ref()
                    .is_some_and(|(v, p, _)| v == variable && p == path)
            })
        {
            let values = alternatives
                .iter()
                .flatten()
                .map(|(_, _, value)| value.clone())
                .collect();
            record(variable.clone(), path, values);
        }
    }
    // Any variable named in the events block is one the rule reads, even if
    // this statement binds nothing about it: it stays open.
    for field in node
        .descendants()
        .filter(|descendant| descendant.kind() == SyntaxKind::UDM_FIELD)
    {
        if let Some(variable) = field
            .children()
            .find(|child| child.kind() == SyntaxKind::VARIABLE)
            .map(|variable| variable.text().to_string())
            && !variables.iter().any(|source| source.variable == variable)
        {
            variables.push(Source {
                variable,
                event_types: Vec::new(),
                log_types: Vec::new(),
            });
        }
    }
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
        assert_eq!(pace.timeout, REQUEST_TIMEOUT);
        assert!(pace.timeout > SERVER_WAIT);
        assert_eq!(pace.runs().limit(), 3);
        assert_eq!(pace.runs().window(), Duration::from_secs(60));
        assert_eq!(pace.searches().limit(), SEARCHES_PER_MINUTE);
        assert_eq!(pace.slot.available_permits(), 1);
    }

    #[test]
    fn a_window_is_cut_into_spans_of_at_most_the_length() {
        let day = Duration::from_hours(24);
        let spans = |to: &str| chunks(window("2026-12-01T00:00:00Z", to), day);
        assert_eq!(spans("2026-12-01T00:00:00Z"), Vec::new());
        assert_eq!(
            spans("2026-12-01T23:59:59Z"),
            vec![window("2026-12-01T00:00:00Z", "2026-12-01T23:59:59Z")]
        );
        assert_eq!(
            spans("2026-12-02T00:00:00Z"),
            vec![window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z")]
        );
        assert_eq!(
            spans("2026-12-02T00:00:01Z"),
            vec![
                window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
                window("2026-12-02T00:00:00Z", "2026-12-02T00:00:01Z"),
            ]
        );
        // A zero length cannot cut: the window is whole, never a loop.
        assert_eq!(
            chunks(
                window("2026-12-01T00:00:00Z", "2026-12-03T00:00:00Z"),
                Duration::ZERO
            ),
            vec![window("2026-12-01T00:00:00Z", "2026-12-03T00:00:00Z")]
        );
    }

    #[test]
    fn a_status_code_is_classed_by_number_or_name() {
        let class = |error: serde_json::Value| match error_of_code("t", &error) {
            ConnectorError::Authentication { .. } => "authentication",
            ConnectorError::Inconclusive { .. } => "inconclusive",
            ConnectorError::Refused { .. } => "refused",
            other => panic!("{other:?}"),
        };
        for (code, expected) in [
            (16, "authentication"),
            (7, "authentication"),
            (401, "authentication"),
            (403, "authentication"),
            (8, "inconclusive"),
            (10, "inconclusive"),
            (4, "inconclusive"),
            (13, "inconclusive"),
            (14, "inconclusive"),
            (429, "inconclusive"),
            (500, "inconclusive"),
            (502, "inconclusive"),
            (503, "inconclusive"),
            (504, "inconclusive"),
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
            ("RESOURCE_EXHAUSTED", "inconclusive"),
            ("DEADLINE_EXCEEDED", "inconclusive"),
            ("UNAVAILABLE", "inconclusive"),
            ("INTERNAL", "inconclusive"),
            ("ABORTED", "inconclusive"),
            ("INVALID_ARGUMENT", "refused"),
            ("A TIMEOUT IN WORDS", "refused"),
        ] {
            assert_eq!(
                class(serde_json::json!({"status": name})),
                expected,
                "{name}"
            );
        }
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
