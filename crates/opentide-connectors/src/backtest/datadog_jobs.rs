//! Datadog's historical job (`specs/backtest.md`, Safety and cost; issue 11j of
//! epic #3632): the **native** plan of [`Backtester::native`](super::Backtester::native),
//! behind a per-tenant opt-in. Datadog replays the rule itself over a window and
//! the signals it would have raised are read back.
//!
//! This is the one write the spec allows a backtest: a job object on the
//! tenant (a beta API; it needs the rules-write scope of the Cloud SIEM API), so
//! it lives in a file of its own. `datadog.rs`'s `FORBIDDEN` stays strict, and
//! this file's list names the same endpoint, allowed here and nowhere else by
//! `tests/backtest_read_only.rs`'s `ALLOWED_WRITES`.
//!
//! **The promise: a job we create is always deleted, or else reported.**
//!
//! # The opt-in
//!
//! **Fail closed.** [`Backtester::native`](super::Backtester::native) refuses,
//! and sends nothing, unless the backtester was told about the tenant with
//! [`Backtester::configure`](super::Backtester::configure): the tenant's label
//! is allowed only when its `[tenants.backtest]` makes the job plan
//! [`Native::Allowed`] (`native_jobs = true` and a credential that may write),
//! and **withdrawn** when a later call says otherwise. `NotRequested` (no
//! `native_jobs`) and `FallBack` (a read-only credential) are refusals, so the
//! executor falls back to the estimate of 11i. The list is the instance's own,
//! by the tenant's full label, and `configure` is the only way to fill it.
//!
//! # A job outlives the request that made it
//!
//! The executor drops a request when the run is cancelled or its deadline
//! passes. A job's lifecycle (create, poll, signals, cleanup) therefore runs as
//! a **task of its own** that owns what it needs and its cleanup: the request
//! only awaits its answer. A cancel of the run, or the request dropped, tells
//! the task (a token it owns, which a drop guard fires), and the task cancels
//! and deletes its job. [`Backtester::settle`](super::Backtester::settle) waits,
//! bounded, for the tasks left, and the executor calls it before a run returns.
//!
//! # One chunk
//!
//! A [`NativeRequest`] holds a window of at most [`JOB_CHUNK`] (the maximum
//! range of a job is **unverified**, RFC question 12; seven days is
//! conservative). It is one job, named `opentide backtest: <rule> [<run id>]`
//! with a unique run id, so that it can be found:
//!
//! 1. **Create** `POST .../jobs` with a `jobDefinition` made of the compiled
//!    rule (`name`, `message`, `type`, `queries`, `cases`, `options`,
//!    `calculatedFields`, `groupSignalsBy`, `tags`), the window as `from` and
//!    `to` in epoch milliseconds (**unverified**; the docs give no unit) and
//!    **no notifications**: each case's `notifications` is emptied, and the job
//!    has none of its own. The rule is not deployed, so `fromRule` (which needs
//!    a rule id) is not used. `index` is [`DEFAULT_INDEX`] and `signalOutput`
//!    is `false`; both are **unverified**. More than ten queries or cases is
//!    refused, as the API does. The create is sent on a token of its own, so a
//!    cancel cannot cut it once it has left, and is **never sent again**; a
//!    `429` was not executed and is resent. When its outcome is **unknown** (a
//!    reset, a `5xx`, a timeout, a `2xx` whose body names no usable id) the job
//!    is looked up by its name (`GET .../jobs`, the newest, unverified
//!    parameters) and deleted; if that cannot be done either, the error says a
//!    job named so may remain on the tenant.
//! 2. **Poll** `GET .../jobs/{id}` for `jobStatus` (the docs list no values:
//!    **unverified**). A status in [`DONE`] ends the wait; one in [`STOPPED`] is
//!    [`ConnectorError::Inconclusive`]; any other keeps waiting, at 5 seconds
//!    doubling to a minute, for [`JOB_WAIT`] of the pace's clock (wall-clock
//!    time), after which the answer is `Inconclusive`. A `failure.reason` is
//!    read by its code: `rule_configuration` is [`ConnectorError::Refused`] (the
//!    rule cannot run), anything else `Inconclusive`. Nothing reads that as "run
//!    a shorter chunk" yet.
//! 3. **Read** the signals, `GET .../jobs/{id}/histsignals` for the window,
//!    paged by `meta.page.after`. A signal counts at its `attributes.timestamp`,
//!    clamped to the request's half-open window, so adjacent chunks count a
//!    signal once; its key is the values of the rule's `groupSignalsBy` (or its
//!    queries' `groupByFields`) in `attributes.attributes`. A cursor left at
//!    [`MAX_PAGES`] pages, a page the server cut, or a `meta.status` other than
//!    `done` is `truncated`: a lower bound. No signal is ever converted
//!    (converting a result is forbidden): a converted result notifies.
//! 4. **Clean up**, always: a job not seen to have finished is cancelled
//!    (`PATCH .../cancel`), then deleted (`DELETE .../jobs/{id}`), each once, on
//!    a token nothing cancels, **outside every pace** (a spent hour must not
//!    leave a job behind; a `429` is still waited out), within [`CLEANUP_WAIT`]
//!    counted from the first send. A delete that fails (anything but a `2xx` or
//!    a `404`: the job is already gone) is **reported, never silent**:
//!    [`ConnectorError::Inconclusive`] naming the job id, in place of the count
//!    (a count beside a job left behind would hide it), or, when the run had
//!    failed already, logged beside that failure. It says when the delete was
//!    never sent, not an HTTP status. A cancel that fails is ignored: a job
//!    that ended answers a conflict. The docs state no expiry for a job
//!    object, so the file does not leave one to expire.
//!
//! A chunk after the first reports its start in `state_resets`: each job
//! starts without the open signals of the one before.
//!
//! One job runs at a time per backtester (the concurrency of jobs is
//! **unverified**). The job's own requests (create, poll, signals) take a pace
//! of their own, apart from Logs Aggregate's, so the estimate queries and a
//! job do not spend each other's budget. A job id the tenant gives is used only
//! when it is letters, digits, `-`, `_` and `.`; it is never echoed otherwise.
//!
//! # What a failure says
//!
//! The error class and the HTTP status or the job's own failure code, with
//! fixed text: never the vendor's message (drift's rule, `docs/cli/drift.md`,
//! "What a report prints"). Unset keys are the tenant's `MissingCredential`; a
//! refused key is `Authentication`.
//!
//! # Least privilege
//!
//! The Cloud SIEM scopes for rules write (create and cancel), rules read (the
//! job) and signals read (its signals), and the right to list and delete a job
//! (not stated by the docs). A read-only credential gets the estimate.

use std::collections::BTreeSet;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use jiff::Timestamp;
use opentide_compile::backtest::Alert;
use serde_json::{Map, Value, json};
use tokio::sync::{OwnedSemaphorePermit, Semaphore, oneshot};
use tokio::task::JoinSet;
use tokio_util::sync::CancellationToken;

use super::datadog::{
    DatadogBacktest, Fetched, Keys, Pace, Route, failure, no_counts, refusal, unreadable,
};
use super::{NativeAlerts, NativeRequest};
use crate::answer::Answer;
use crate::connector::{TenantContext, TimeWindow};
use crate::datadog::PLATFORM;
use crate::error::ConnectorError;
use crate::http::HttpClient;
use crate::tenant::{Backtest, Native, NativeWrite, Tenant, TenantLabel};
use crate::transport::Method;

/// What this file's code must not contain: the endpoints a backtest never
/// calls, beyond the job's own. Read by `tests/backtest_read_only.rs`; the
/// strings inside this constant are not checked against themselves.
#[expect(
    dead_code,
    reason = "read as text by tests/backtest_read_only.rs; this file is not a platform of DENYLISTS"
)]
pub(crate) const FORBIDDEN: &[&str] = &[
    // The Cloud SIEM rules and signals API, as `datadog.rs` forbids it: a rule
    // write, a signal's state or assignee. The job's own endpoint is on its
    // own line below.
    "security_monitoring",
    "deploy_rule",
    "RuleDeploy",
    "RULES_PATH",
    "VALIDATION_PATH",
    // Datadog `POST /api/v2/siem-historical-detections/jobs`: the one write,
    // allowed in this file by `ALLOWED_WRITES` and in no other.
    "siem-historical-detections",
    // Converting a job's result into a signal notifies and persists it.
    "signal_convert",
    // A read is a `GET`, and a job's create, cancel and delete are the file's
    // own: `PUT` is never one.
    "Method::PUT",
];

/// The longest window one job is asked for: the maximum range of a job is
/// unverified (RFC 0023 question 12), so seven days, which is conservative.
pub const JOB_CHUNK: Duration = Duration::from_hours(7 * 24);

/// The longest a job is waited for before it is cancelled and deleted.
pub const JOB_WAIT: Duration = Duration::from_mins(20);

/// The first wait between two polls; it doubles up to [`POLL_MAX`].
pub const POLL_FIRST: Duration = Duration::from_secs(5);

/// The longest wait between two polls.
pub const POLL_MAX: Duration = Duration::from_mins(1);

/// How long the cleanup of a job may take.
pub const CLEANUP_WAIT: Duration = Duration::from_secs(60);

/// The most signals asked for in one page.
pub const SIGNAL_PAGE: u32 = 1_000;

/// The most pages of signals one job is read for: past them the count is a
/// lower bound.
pub const MAX_PAGES: u32 = 50;

/// The most queries and cases a job takes (the API's own bound).
pub const MAX_PARTS: usize = 10;

/// The index a job reads when the rule names none: Cloud SIEM's. Unverified.
pub const DEFAULT_INDEX: &str = "cloud_siem";

/// `jobStatus` values that end the wait: the job finished. The docs list no
/// values, so these are guesses at the vendor's words (unverified), compared
/// in lower case.
pub const DONE: &[&str] = &["completed", "done", "finished", "succeeded", "success"];

/// `jobStatus` values of a job that will not finish (unverified).
pub const STOPPED: &[&str] = &["failed", "cancelled", "canceled", "error"];

/// The job's own endpoint.
const JOBS_PATH: &str = "/api/v2/siem-historical-detections/jobs";

/// The look-up of a job by its name, after a create whose outcome is unknown:
/// the newest jobs (the paging and sorting parameters are unverified).
const LIST_PATH: &str =
    "/api/v2/siem-historical-detections/jobs?page%5Bsize%5D=100&sort=-createdAt";

/// The most jobs' own requests in flight at once: one job runs at a time.
pub const JOB_CONCURRENCY: usize = 1;

/// The tenants that allow a historical job, the one job at a time, the pace of
/// the job's own requests (apart from Logs Aggregate's), and the lifecycles
/// still running on their own.
#[derive(Debug)]
pub struct Jobs {
    allowed: Mutex<BTreeSet<TenantLabel>>,
    one: Arc<Semaphore>,
    pub(super) pace: Pace,
    tasks: Mutex<JoinSet<()>>,
    run_id: Mutex<Option<String>>,
}

impl Jobs {
    /// No tenant allowed, and the job's own requests at `pace`.
    pub fn new(pace: Pace) -> Self {
        Self {
            allowed: Mutex::default(),
            one: Arc::new(Semaphore::new(1)),
            pace,
            tasks: Mutex::default(),
            run_id: Mutex::default(),
        }
    }

    /// Whether the tenant `label` was allowed.
    fn allows(&self, label: &TenantLabel) -> bool {
        self.allowed
            .lock()
            .is_ok_and(|allowed| allowed.contains(label))
    }

    /// Allows the tenant `label` when `settings` makes the job plan
    /// [`Native::Allowed`], and withdraws any earlier permission otherwise.
    pub(super) fn configure(&self, label: &TenantLabel, settings: Backtest) {
        if let Ok(mut allowed) = self.allowed.lock() {
            if settings.native(NativeWrite::Job) == Native::Allowed {
                allowed.insert(label.clone());
            } else {
                allowed.remove(label);
            }
        }
    }

    /// Names every job with `run` (a test's).
    pub(super) fn set_run_id(&self, run: &str) {
        if let Ok(mut id) = self.run_id.lock() {
            *id = Some(run.to_owned());
        }
    }

    /// The run's id: the one set, else a new one for each job.
    fn run_id(&self) -> String {
        self.run_id
            .lock()
            .ok()
            .and_then(|id| id.clone())
            .unwrap_or_else(|| uuid::Uuid::new_v4().simple().to_string())
    }
}

/// What a job's lifecycle owns, so that it runs, and cleans up, on its own
/// after the request that started it was dropped.
struct Lifecycle {
    backtest: DatadogBacktest,
    tenant: Tenant,
    http: HttpClient,
    request: NativeRequest,
    definition: Value,
    name: String,
    /// Fires when the run is cancelled or the request was dropped: the job
    /// is then cancelled and deleted, not abandoned.
    own: CancellationToken,
    /// The one job at a time, held until the job is deleted.
    _one: OwnedSemaphorePermit,
}

impl Lifecycle {
    /// Create, wait, read, clean up.
    async fn run(self) -> Result<NativeAlerts, ConnectorError> {
        let cx = TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &self.own,
        };
        let keys = Keys::of(cx)?;
        let backtest = &self.backtest;
        let id = backtest
            .create(cx, &keys, &self.definition, &self.name)
            .await?;
        let mut finished = false;
        let read = backtest
            .run(cx, &keys, &id, &self.request, &mut finished)
            .await;
        let cleaned = backtest.clean_up(cx, &keys, &id, finished).await;
        match (read, cleaned) {
            (Ok(alerts), Ok(())) => Ok(alerts),
            // The job is still there: that is reported, not hidden behind a
            // count.
            (Ok(_), Err(left)) => Err(left),
            (Err(error), Ok(())) => Err(error),
            // The run's own failure is the answer; the job it leaves is
            // logged.
            (Err(error), Err(left)) => {
                tracing::warn!(
                    tenant = %self.tenant.label.tenant,
                    job = %id,
                    "a Datadog historical job was left behind: {left}"
                );
                Err(error)
            }
        }
    }
}

impl DatadogBacktest {
    /// One chunk of the native plan: a job, its signals, its cleanup.
    ///
    /// The job's lifecycle runs as a task of its own that owns its cleanup:
    /// a cancel of the run, or this future dropped (the executor's deadline),
    /// tells the task to cancel and delete its job, and does not stop it.
    /// [`Backtester::settle`](super::Backtester::settle) waits for what is
    /// left.
    pub(super) async fn native_of(
        &self,
        cx: TenantContext<'_>,
        request: &NativeRequest,
    ) -> Result<NativeAlerts, ConnectorError> {
        let tenant = cx.tenant.label.tenant.clone();
        if !self.jobs.allows(&cx.tenant.label) {
            return Err(refusal(
                &tenant,
                "a Datadog historical job needs native_jobs in [tenants.backtest] and a credential \
                 that may write; the estimate stands in",
            ));
        }
        // The keys are the tenant's: unset ones are refused before a job.
        Keys::of(cx)?;
        let window = request.window;
        let name = job_name(&request.compiled, &self.jobs.run_id());
        let definition = job_definition(&request.compiled, window, &name, &tenant)?;
        // A window with no width holds no signal: nothing to ask.
        if window.end <= window.start {
            return Ok(NativeAlerts::default());
        }
        let one = tokio::select! {
            one = Arc::clone(&self.jobs.one).acquire_owned() => one.map_err(|_| ConnectorError::Cancelled)?,
            () = cx.cancel.cancelled() => return Err(ConnectorError::Cancelled),
        };
        let own = CancellationToken::new();
        // Dropped with this future, unless the answer came: the task is told.
        let guard = own.clone().drop_guard();
        let lifecycle = Lifecycle {
            backtest: self.clone(),
            tenant: cx.tenant.clone(),
            http: cx.http.clone(),
            request: request.clone(),
            definition,
            name,
            own: own.clone(),
            _one: one,
        };
        let (sender, mut receiver) = oneshot::channel();
        if let Ok(mut tasks) = self.jobs.tasks.lock() {
            // Finished ones are collected, so the set does not grow.
            while tasks.try_join_next().is_some() {}
            tasks.spawn(async move {
                let _ = sender.send(lifecycle.run().await);
            });
        }
        tokio::select! {
            biased;
            () = cx.cancel.cancelled() => {
                own.cancel();
                // The task cancels and deletes its job; its answer is waited
                // for, bounded, and the run is cancelled whatever it says.
                let _ = tokio::time::timeout(CLEANUP_WAIT * 2, &mut receiver).await;
                guard.disarm();
                Err(ConnectorError::Cancelled)
            }
            answer = &mut receiver => {
                guard.disarm();
                answer.unwrap_or_else(|_| Err(refusal(&tenant, "the historical job's task ended unexpectedly")))
            }
        }
    }

    /// Waits, bounded, for the lifecycles left running on their own.
    pub(super) async fn settle_jobs(&self) {
        let mut tasks = match self.jobs.tasks.lock() {
            Ok(mut tasks) => std::mem::take(&mut *tasks),
            Err(_) => return,
        };
        let all = async { while tasks.join_next().await.is_some() {} };
        if tokio::time::timeout(CLEANUP_WAIT * 2, all).await.is_err() {
            // Not aborted: a cleanup that is still going goes on.
            tasks.detach_all();
        }
    }

    /// The route of the job's own requests: its pace, waits ended by `wait`.
    fn job_route<'a>(&'a self, wait: &'a CancellationToken, writes: bool) -> Route<'a> {
        Route {
            pace: Some(&self.jobs.pace),
            wait,
            writes,
        }
    }

    /// Creates the job; its id. A create is sent on a token of its own, so
    /// that once it has left its answer is read, and never sent again; when
    /// its outcome is unknown the job is looked up by its name and deleted.
    async fn create(
        &self,
        cx: TenantContext<'_>,
        keys: &Keys<'_>,
        definition: &Value,
        name: &str,
    ) -> Result<String, ConnectorError> {
        let tenant = &cx.tenant.label.tenant;
        let body = json!({
            "data": {
                "type": "historicalDetectionsJobCreate",
                // `signalOutput` is unverified: the docs say it is whether the
                // job outputs signals when results are converted.
                "attributes": { "jobDefinition": definition, "signalOutput": false },
            }
        });
        let bytes = serde_json::to_vec(&body).map_err(|_| unreadable(tenant, "job"))?;
        let flying = CancellationToken::new();
        let on_the_wire = TenantContext {
            cancel: &flying,
            ..cx
        };
        let route = self.job_route(cx.cancel, true);
        let sent = self
            .send_with(
                on_the_wire,
                keys,
                Method::POST,
                JOBS_PATH,
                Some(&bytes),
                "job request",
                route,
            )
            .await;
        let unknown = match sent {
            Ok(Fetched::Answer(answer)) if (200..300).contains(&answer.status) => {
                match job_id_of(&answer) {
                    Some(id) => return Ok(id),
                    None => unreadable(tenant, "job request"),
                }
            }
            // The tenant refused it: no job.
            Ok(Fetched::Answer(answer)) if answer.status < 500 => {
                return Err(failure(answer.status, tenant, "job request"));
            }
            Ok(Fetched::Answer(answer)) => failure(answer.status, tenant, "job request"),
            Ok(Fetched::Cut(status)) => no_counts(tenant, status, "job request"),
            // Not sent: cancelled while waiting, keys, a rate limit that was
            // never executed.
            Err(
                error @ (ConnectorError::Cancelled
                | ConnectorError::MissingCredential { .. }
                | ConnectorError::Setup { .. }
                | ConnectorError::Inconclusive { status: 429, .. }),
            ) => return Err(error),
            // Gone after it left: reset, timeout.
            Err(error) => error,
        };
        Err(self.recover(cx, keys, name, unknown).await)
    }

    /// A create whose outcome is unknown: the job is looked up by its unique
    /// name and deleted; `unknown` is the answer when none was made, and when
    /// that cannot be told the error says a job may remain.
    async fn recover(
        &self,
        cx: TenantContext<'_>,
        keys: &Keys<'_>,
        name: &str,
        unknown: ConnectorError,
    ) -> ConnectorError {
        let token = CancellationToken::new();
        let cx = TenantContext {
            cancel: &token,
            ..cx
        };
        let tenant = cx.tenant.label.tenant.clone();
        let may_remain = || {
            ConnectorError::inconclusive(
                PLATFORM,
                &tenant,
                0,
                format!(
                    "a Datadog historical job named \"{name}\" may remain on {tenant}; delete it by hand"
                ),
                None,
            )
        };
        let work = async {
            let route = Route {
                pace: None,
                wait: &token,
                writes: false,
            };
            let Ok(Fetched::Answer(answer)) = self
                .send_with(cx, keys, Method::GET, LIST_PATH, None, "job lookup", route)
                .await
            else {
                return Err(may_remain());
            };
            if answer.status != 200 {
                return Err(may_remain());
            }
            let value: Value = answer.read().ok_or_else(may_remain)?;
            let jobs = value
                .get("data")
                .and_then(Value::as_array)
                .ok_or_else(may_remain)?;
            let named: Vec<&Value> = jobs
                .iter()
                .filter(|job| {
                    job.pointer("/attributes/jobName").and_then(Value::as_str) == Some(name)
                })
                .collect();
            for job in named {
                let id = job
                    .get("id")
                    .and_then(Value::as_str)
                    .and_then(valid_id)
                    .ok_or_else(may_remain)?;
                self.delete_job(cx, keys, id, &token)
                    .await
                    .map_err(|_| may_remain())?;
            }
            Ok(())
        };
        match tokio::time::timeout(CLEANUP_WAIT, work).await {
            Ok(Ok(())) => unknown,
            _ => may_remain(),
        }
    }

    /// Waits for the job, and reads its signals.
    async fn run(
        &self,
        cx: TenantContext<'_>,
        keys: &Keys<'_>,
        id: &str,
        request: &NativeRequest,
        finished: &mut bool,
    ) -> Result<NativeAlerts, ConnectorError> {
        self.wait(cx, keys, id).await?;
        *finished = true;
        let mut alerts = self.signals(cx, keys, id, request).await?;
        if request.invocation.chunk > 0 {
            alerts.state_resets = vec![request.window.start];
        }
        Ok(alerts)
    }

    /// Polls the job until it finishes, for [`JOB_WAIT`] of the clock's time.
    async fn wait(
        &self,
        cx: TenantContext<'_>,
        keys: &Keys<'_>,
        id: &str,
    ) -> Result<(), ConnectorError> {
        let tenant = &cx.tenant.label.tenant;
        let path = format!("{JOBS_PATH}/{}", segment(id));
        let clock = self.pace.clock();
        let started = clock.now();
        let mut every = POLL_FIRST;
        loop {
            let route = self.job_route(cx.cancel, false);
            let fetched = self
                .send_with(cx, keys, Method::GET, &path, None, "job poll", route)
                .await?;
            // A poll that was cut is asked again; the job is still there.
            if let Fetched::Answer(answer) = fetched {
                match answer.status {
                    200 => match status_of(&answer, tenant)? {
                        Status::Done => return Ok(()),
                        Status::Running => {}
                    },
                    404 => {
                        return Err(no_counts(tenant, 404, "job poll"));
                    }
                    status => return Err(failure(status, tenant, "job poll")),
                }
            }
            if clock.now().saturating_sub(started) >= JOB_WAIT {
                return Err(no_counts(tenant, 504, "job"));
            }
            clock.sleep(every, cx.cancel).await?;
            every = every.saturating_mul(2).min(POLL_MAX);
        }
    }

    /// The signals of the job, in the request's window.
    async fn signals(
        &self,
        cx: TenantContext<'_>,
        keys: &Keys<'_>,
        id: &str,
        request: &NativeRequest,
    ) -> Result<NativeAlerts, ConnectorError> {
        let tenant = &cx.tenant.label.tenant;
        let window = request.window;
        let group = group_fields(&request.compiled);
        let mut out = NativeAlerts::default();
        let mut cursor: Option<String> = None;
        for page in 0..MAX_PAGES {
            let path = signals_path(id, window, cursor.as_deref());
            let route = self.job_route(cx.cancel, false);
            let fetched = self
                .send_with(cx, keys, Method::GET, &path, None, "signal read", route)
                .await?;
            let answer = match fetched {
                Fetched::Cut(status) if page == 0 => {
                    return Err(no_counts(tenant, status, "signal read"));
                }
                // The signals before it are kept, and say so.
                Fetched::Cut(_) => {
                    out.truncated = true;
                    return Ok(sorted(out));
                }
                Fetched::Answer(answer) => answer,
            };
            if answer.status != 200 {
                return Err(failure(answer.status, tenant, "signal read"));
            }
            let value: Value = answer
                .read()
                .ok_or_else(|| unreadable(tenant, "signal read"))?;
            let signals = value
                .get("data")
                .and_then(Value::as_array)
                .ok_or_else(|| unreadable(tenant, "signal read"))?;
            for signal in signals {
                let at = signal
                    .pointer("/attributes/timestamp")
                    .and_then(time_of)
                    .ok_or_else(|| unreadable(tenant, "signal read"))?;
                // Half-open, so adjacent chunks count a signal once.
                if at >= window.start && at < window.end {
                    out.alerts.push(Alert {
                        at,
                        key: key_of(signal, &group),
                    });
                }
            }
            if value.pointer("/meta/status").and_then(Value::as_str) != Some("done") {
                out.truncated = true;
            }
            match value
                .pointer("/meta/page/after")
                .and_then(Value::as_str)
                .filter(|after| !after.is_empty())
            {
                Some(next) => cursor = Some(next.to_owned()),
                None => return Ok(sorted(out)),
            }
        }
        // The cursor still pointed on: a lower bound.
        out.truncated = true;
        Ok(sorted(out))
    }

    /// Deletes the job `id` on `token`, which nothing cancels, and outside
    /// the pace: only a `429` is waited out. A job already gone (`404`) is
    /// deleted. `Err` says why it may still be there.
    async fn delete_job(
        &self,
        cx: TenantContext<'_>,
        keys: &Keys<'_>,
        id: &str,
        token: &CancellationToken,
    ) -> Result<(), Left> {
        let path = format!("{JOBS_PATH}/{}", segment(id));
        let route = Route {
            pace: None,
            wait: token,
            writes: true,
        };
        match self
            .send_with(cx, keys, Method::DELETE, &path, None, "job delete", route)
            .await
        {
            Ok(Fetched::Answer(answer))
                if (200..300).contains(&answer.status) || answer.status == 404 =>
            {
                Ok(())
            }
            Ok(Fetched::Answer(answer)) => Err(Left::Status(answer.status)),
            Ok(Fetched::Cut(status)) => Err(Left::Cut(status)),
            Err(_) => Err(Left::NoAnswer),
        }
    }

    /// Cancels the job when it was not seen to finish, then deletes it, each
    /// once, on a token of its own so a cancelled run still cleans up, and
    /// outside the pace of the estimate queries and of the job's own: a spent
    /// hour does not leave a job behind. [`CLEANUP_WAIT`] counts from the
    /// first send. An error says the job may still be on the tenant.
    async fn clean_up(
        &self,
        cx: TenantContext<'_>,
        keys: &Keys<'_>,
        id: &str,
        finished: bool,
    ) -> Result<(), ConnectorError> {
        let token = CancellationToken::new();
        let cx = TenantContext {
            cancel: &token,
            ..cx
        };
        let tenant = cx.tenant.label.tenant.clone();
        let work = async {
            if !finished {
                // Best effort: a job that has ended answers a conflict.
                let route = Route {
                    pace: None,
                    wait: &token,
                    writes: true,
                };
                let cancel = format!("{JOBS_PATH}/{}/cancel", segment(id));
                let _ = self
                    .send_with(cx, keys, Method::PATCH, &cancel, None, "job cancel", route)
                    .await;
            }
            self.delete_job(cx, keys, id, &token).await
        };
        let why = match tokio::time::timeout(CLEANUP_WAIT, work).await {
            Ok(Ok(())) => return Ok(()),
            Ok(Err(why)) => why,
            Err(_) => Left::TimedOut,
        };
        Err(why.error(&tenant, id))
    }
}

/// Why a delete may not have happened.
enum Left {
    /// The tenant answered with this status.
    Status(u16),
    /// The answer was cut: the status it had.
    Cut(u16),
    /// Nothing was sent, or nothing answered: no status to give.
    NoAnswer,
    /// [`CLEANUP_WAIT`] ran out.
    TimedOut,
}

impl Left {
    /// The error: the job `id` (a validated one) may still be on the tenant.
    fn error(&self, tenant: &str, id: &str) -> ConnectorError {
        let (status, how) = match self {
            Self::Status(status) => (*status, format!("HTTP {status}")),
            Self::Cut(status) => (*status, format!("no answer in time, HTTP {status}")),
            Self::NoAnswer => (0, "the request was not sent or not answered".to_owned()),
            Self::TimedOut => (0, "the cleanup ran out of time".to_owned()),
        };
        ConnectorError::inconclusive(
            PLATFORM,
            tenant,
            status,
            format!("Datadog job {id} on {tenant} could not be deleted ({how}); delete it by hand"),
            None,
        )
    }
}

// ---- the job ----

/// What a poll's answer says of the job.
enum Status {
    Done,
    Running,
}

/// The job's status in `answer`, or the error its failure or its stop is.
fn status_of(answer: &Answer, tenant: &str) -> Result<Status, ConnectorError> {
    let value: Value = answer
        .read()
        .ok_or_else(|| unreadable(tenant, "job poll"))?;
    let attributes = value
        .pointer("/data/attributes")
        .ok_or_else(|| unreadable(tenant, "job poll"))?;
    // A failure, read by its code: never by the vendor's words.
    if let Some(failure) = attributes
        .get("failure")
        .filter(|failure| failure.is_object())
    {
        return Err(match failure.get("reason").and_then(Value::as_str) {
            Some("rule_configuration") => {
                refusal(tenant, "Datadog could not run the job: rule_configuration")
            }
            Some("query_too_expensive") => ConnectorError::inconclusive(
                PLATFORM,
                tenant,
                200,
                format!("Datadog could not run the job on {tenant}: query_too_expensive"),
                None,
            ),
            _ => ConnectorError::inconclusive(
                PLATFORM,
                tenant,
                200,
                format!("Datadog could not run the job on {tenant}: it failed"),
                None,
            ),
        });
    }
    let status = attributes
        .get("jobStatus")
        .and_then(Value::as_str)
        .map(str::to_lowercase)
        .ok_or_else(|| unreadable(tenant, "job poll"))?;
    if DONE.contains(&status.as_str()) {
        Ok(Status::Done)
    } else if STOPPED.contains(&status.as_str()) {
        Err(ConnectorError::inconclusive(
            PLATFORM,
            tenant,
            200,
            format!("Datadog stopped the job on {tenant} before it finished"),
            None,
        ))
    } else {
        Ok(Status::Running)
    }
}

/// The name of the job: the rule's, printable and short, and the run's id, so
/// that a job whose create was cut can be found by it.
fn job_name(compiled: &opentide_compile::Json, run: &str) -> String {
    let whole = serde_json::to_value(compiled).unwrap_or(Value::Null);
    let rule = whole
        .get("body")
        .filter(|body| body.is_object())
        .unwrap_or(&whole);
    let rule_name: String = rule
        .get("name")
        .and_then(Value::as_str)
        .unwrap_or("rule")
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || " -_.:()".contains(c) {
                c
            } else {
                '_'
            }
        })
        .take(80)
        .collect();
    format!("opentide backtest: {rule_name} [{run}]")
}

/// A job id the tenant gave, when it is safe to put in a path and a message:
/// letters, digits, `-`, `_` and `.`, at most 128. Anything else is no id.
fn valid_id(id: &str) -> Option<&str> {
    (!id.is_empty()
        && id.len() <= 128
        && id
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || "-_.".contains(c)))
    .then_some(id)
}

/// The id of the job a create answered with.
fn job_id_of(answer: &Answer) -> Option<String> {
    let value: Value = answer.read()?;
    value
        .pointer("/data/id")
        .and_then(Value::as_str)
        .and_then(valid_id)
        .map(str::to_owned)
}

/// The `jobDefinition` of the compiled rule over `window`, with no
/// notifications.
fn job_definition(
    compiled: &opentide_compile::Json,
    window: TimeWindow,
    job_name: &str,
    tenant: &str,
) -> Result<Value, ConnectorError> {
    let whole = serde_json::to_value(compiled).map_err(|_| unreadable(tenant, "job request"))?;
    // The body of a compiled request, or a rule given as the body itself.
    let rule = whole
        .get("body")
        .filter(|body| body.is_object())
        .unwrap_or(&whole);
    let Some(rule) = rule.as_object() else {
        return Err(refusal(
            tenant,
            "the compiled rule is not a Datadog rule body",
        ));
    };
    let queries = rule.get("queries").and_then(Value::as_array);
    let cases = rule.get("cases").and_then(Value::as_array);
    let (Some(queries), Some(cases)) = (queries, cases) else {
        return Err(refusal(
            tenant,
            "the compiled rule has no queries and cases",
        ));
    };
    if queries.is_empty()
        || cases.is_empty()
        || queries.len() > MAX_PARTS
        || cases.len() > MAX_PARTS
    {
        return Err(refusal(
            tenant,
            "a historical job takes one to ten queries and one to ten cases",
        ));
    }
    let name = rule.get("name").and_then(Value::as_str).unwrap_or("rule");
    let mut definition = Map::new();
    definition.insert("name".into(), json!(job_name));
    definition.insert(
        "message".into(),
        rule.get("message").cloned().unwrap_or_else(|| json!(name)),
    );
    definition.insert("index".into(), json!(DEFAULT_INDEX));
    definition.insert("from".into(), json!(window.start.as_millisecond()));
    definition.insert("to".into(), json!(window.end.as_millisecond()));
    definition.insert("queries".into(), Value::Array(queries.clone()));
    // No notification reaches anyone: every case's list is emptied.
    let silent: Vec<Value> = cases
        .iter()
        .map(|case| {
            let mut case = case.clone();
            if let Some(fields) = case.as_object_mut() {
                fields.insert("notifications".into(), json!([]));
            }
            case
        })
        .collect();
    definition.insert("cases".into(), Value::Array(silent));
    for key in [
        "type",
        "options",
        "calculatedFields",
        "groupSignalsBy",
        "tags",
    ] {
        if let Some(value) = rule.get(key) {
            definition.insert(key.into(), value.clone());
        }
    }
    Ok(Value::Object(definition))
}

// ---- signals ----

/// What is escaped in a path segment or a query value: all but the unreserved
/// characters.
const ESCAPED: &percent_encoding::AsciiSet = &percent_encoding::NON_ALPHANUMERIC
    .remove(b'-')
    .remove(b'_')
    .remove(b'.')
    .remove(b'~');

/// `id` as a path segment.
fn segment(id: &str) -> String {
    percent_encoding::utf8_percent_encode(id, ESCAPED).to_string()
}

/// The request for a page of a job's signals in `window`.
fn signals_path(id: &str, window: TimeWindow, cursor: Option<&str>) -> String {
    let last = window
        .end
        .checked_sub(jiff::SignedDuration::from_millis(1))
        .unwrap_or(window.end);
    let mut path = format!(
        "{JOBS_PATH}/{}/histsignals?filter%5Bfrom%5D={}&filter%5Bto%5D={}&sort=timestamp&page%5Blimit%5D={SIGNAL_PAGE}",
        segment(id),
        TimeWindow::utc_z(window.start),
        TimeWindow::utc_z(last),
    );
    if let Some(cursor) = cursor {
        path.push_str("&page%5Bcursor%5D=");
        path.push_str(&segment(cursor));
    }
    path
}

/// A signal's time: an ISO-8601 string, or epoch milliseconds.
fn time_of(value: &Value) -> Option<Timestamp> {
    match value {
        Value::String(text) => text.parse().ok(),
        Value::Number(number) => Timestamp::from_millisecond(number.as_i64()?).ok(),
        _ => None,
    }
}

/// The attributes a signal is grouped by: the rule's `groupSignalsBy`, else
/// its queries' `groupByFields`.
fn group_fields(compiled: &opentide_compile::Json) -> Vec<String> {
    let Ok(whole) = serde_json::to_value(compiled) else {
        return Vec::new();
    };
    let rule = whole
        .get("body")
        .filter(|body| body.is_object())
        .unwrap_or(&whole);
    let strings = |value: Option<&Value>| -> Vec<String> {
        value
            .and_then(Value::as_array)
            .map(|list| {
                list.iter()
                    .filter_map(Value::as_str)
                    .map(str::to_owned)
                    .collect()
            })
            .unwrap_or_default()
    };
    let by_signal = strings(rule.get("groupSignalsBy"));
    if !by_signal.is_empty() {
        return by_signal;
    }
    let mut fields: Vec<String> = Vec::new();
    for query in rule
        .get("queries")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
    {
        for field in strings(query.get("groupByFields")) {
            if !fields.contains(&field) {
                fields.push(field);
            }
        }
    }
    fields
}

/// The values of `group` in a signal's `attributes.attributes`, by the dotted
/// name without its `@`; an attribute it lacks is empty.
fn key_of(signal: &Value, group: &[String]) -> Vec<String> {
    let attributes = signal.pointer("/attributes/attributes");
    group
        .iter()
        .map(|field| {
            let mut at = attributes;
            for part in field.trim_start_matches('@').split('.') {
                at = at.and_then(|value| value.get(part));
            }
            match at {
                Some(Value::String(text)) => text.clone(),
                Some(Value::Null) | None => String::new(),
                Some(other) => other.to_string(),
            }
        })
        .collect()
}

/// `out` with its alerts in time order.
fn sorted(mut out: NativeAlerts) -> NativeAlerts {
    out.alerts.sort_by_key(|alert| alert.at);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn window(start: &str, end: &str) -> TimeWindow {
        TimeWindow {
            start: start.parse().unwrap(),
            end: end.parse().unwrap(),
        }
    }

    #[test]
    fn the_signals_path_asks_the_window_to_its_last_millisecond_and_encodes_the_cursor() {
        let path = signals_path(
            "abc-123",
            window("2026-12-01T00:00:00Z", "2026-12-02T00:00:00Z"),
            Some("a b/c"),
        );
        assert_eq!(
            path,
            "/api/v2/siem-historical-detections/jobs/abc-123/histsignals?\
             filter%5Bfrom%5D=2026-12-01T00:00:00.000Z&\
             filter%5Bto%5D=2026-12-01T23:59:59.999Z&sort=timestamp&page%5Blimit%5D=1000&\
             page%5Bcursor%5D=a%20b%2Fc"
        );
    }

    #[test]
    fn a_key_is_read_by_the_dotted_name_without_its_at() {
        let signal = json!({ "attributes": { "attributes": {
            "usr": { "name": "alice" }, "network": { "port": 443 }, "host": null
        } } });
        let group = ["@usr.name", "network.port", "host", "missing.deep"].map(str::to_owned);
        assert_eq!(key_of(&signal, &group), ["alice", "443", "", ""]);
    }

    #[test]
    fn a_signal_time_is_a_string_or_epoch_milliseconds() {
        let want: Timestamp = "2026-12-01T10:00:00Z".parse().unwrap();
        assert_eq!(time_of(&json!("2026-12-01T10:00:00.000Z")), Some(want));
        assert_eq!(time_of(&json!(1_796_119_200_000_i64)), Some(want));
        assert_eq!(time_of(&json!("soon")), None);
        assert_eq!(time_of(&json!(null)), None);
    }
}
