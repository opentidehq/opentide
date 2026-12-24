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
//!    is looked up by its name (`GET .../jobs`, every page, matched
//!    exactly on `attributes.jobName`; the paging parameters and that field are
//!    **unverified**) and deleted; if that cannot be done either, the error says a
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

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

use std::time::Duration;
use tracing::instrument::WithSubscriber as _;

use jiff::Timestamp;
use opentide_compile::backtest::Alert;
use serde_json::{Map, Value, json};
use tokio::sync::{Notify, OwnedSemaphorePermit, Semaphore, oneshot};
use tokio_util::sync::CancellationToken;

use super::datadog::{
    AGGREGATE_WAIT, DatadogBacktest, Fetched, Keys, Pace, Route, failure, no_counts, refusal,
    unreadable,
};
use super::extent::{Extent, Parts};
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

/// The jobs listed in one page of the look-up (unverified).
pub const LOOKUP_PAGE: usize = 100;

/// The pages the look-up reads at most: past them the list was not read in
/// full.
pub const LOOKUP_PAGES: u32 = 50;

/// One page of the look-up of a job by its name, after a create whose outcome
/// is unknown. The paging parameters and the sort are **unverified**, and no
/// filter by name is used: the docs name none.
fn list_path(page: u32) -> String {
    format!("{JOBS_PATH}?page%5Bsize%5D={LOOKUP_PAGE}&page%5Bnumber%5D={page}&sort=-createdAt")
}

/// The most jobs' own requests in flight at once: one job runs at a time.
pub const JOB_CONCURRENCY: usize = 1;

/// How long [`Backtester::settle`](super::Backtester::settle) waits for the
/// cleanups a dropped request left: the create's read timeout, which nothing
/// cancels, then [`CLEANUP_WAIT`], and a margin. After it, each job still
/// unfinished is reported as one that may remain (and left running: it is
/// never aborted).
pub const SETTLE_WAIT: Duration = AGGREGATE_WAIT
    .saturating_add(CLEANUP_WAIT)
    .saturating_add(Duration::from_secs(10));

/// The guard of `lock`, whatever a panic elsewhere did to it: the state these
/// locks hold (maps and lists of names) is never left half-written, and a job
/// must be named even after a task panicked.
fn locked<T>(lock: &Mutex<T>) -> MutexGuard<'_, T> {
    lock.lock().unwrap_or_else(PoisonError::into_inner)
}

/// What a lifecycle that is still running is.
#[derive(Debug)]
struct Live {
    /// The `execute` call it belongs to.
    run: u64,
    /// Its request was dropped: nobody waits for its answer, so `settle`
    /// waits for it.
    orphaned: bool,
    /// The tenant it runs on.
    tenant: String,
    /// The job's name.
    name: String,
    /// Its job that may remain was reported, by the task or by `settle`:
    /// whichever claims it first reports it, the other does not.
    reported: bool,
}

/// The id of the next job task, for the whole process.
static NEXT_TASK: AtomicU64 = AtomicU64::new(0);

/// The jobs this process created, or is creating, and has not confirmed
/// deleted: `task -> (name, may remain)`.
static PENDING: Mutex<BTreeMap<u64, (String, bool)>> = Mutex::new(BTreeMap::new());

/// The names of the Datadog historical jobs this process created (or is
/// creating) and has not confirmed deleted, and of those that may remain on a
/// tenant. A hard exit prints them on standard error: it is the one hook that
/// does not wait for a cleanup (backtest 1.4: whatever ends the run, an
/// interrupt included, the job is named). Synchronous, and empty when nothing
/// is pending.
#[must_use]
pub fn pending_jobs() -> Vec<String> {
    locked(&PENDING)
        .values()
        .map(|(name, _)| name.clone())
        .collect()
}

/// The tenants that allow a historical job, the one job at a time, the pace of
/// the job's own requests (apart from Logs Aggregate's), and the lifecycles
/// still running on their own.
#[derive(Debug)]
pub struct Jobs {
    allowed: Mutex<BTreeSet<TenantLabel>>,
    one: Arc<Semaphore>,
    pub(super) pace: Pace,
    run_id: Mutex<Option<String>>,
    settle_wait: Mutex<Duration>,
    /// The lifecycles running, by task. Never aborted: a task runs to its
    /// cleanup whoever stops waiting for it.
    live: Mutex<BTreeMap<u64, Live>>,
    /// The jobs that may remain on a tenant, by the run they belong to: what
    /// `settle` returns.
    leftovers: Mutex<Vec<(u64, String)>>,
    /// Fires when a lifecycle finishes or is abandoned.
    changed: Notify,
}

impl Jobs {
    /// No tenant allowed, and the job's own requests at `pace`.
    pub fn new(pace: Pace) -> Self {
        Self {
            allowed: Mutex::default(),
            one: Arc::new(Semaphore::new(1)),
            pace,
            run_id: Mutex::default(),
            settle_wait: Mutex::new(SETTLE_WAIT),
            live: Mutex::default(),
            leftovers: Mutex::default(),
            changed: Notify::new(),
        }
    }

    /// Whether the tenant `label` was allowed.
    fn allows(&self, label: &TenantLabel) -> bool {
        locked(&self.allowed).contains(label)
    }

    /// Allows the tenant `label` when `settings` makes the job plan
    /// [`Native::Allowed`], and withdraws any earlier permission otherwise.
    pub(super) fn configure(&self, label: &TenantLabel, settings: Backtest) {
        let mut allowed = locked(&self.allowed);
        if settings.native(NativeWrite::Job) == Native::Allowed {
            allowed.insert(label.clone());
        } else {
            allowed.remove(label);
        }
    }

    /// Names every job with `run` (a test's).
    pub(super) fn set_run_id(&self, run: &str) {
        *locked(&self.run_id) = Some(run.to_owned());
    }

    /// How long `settle` waits (a test's).
    pub(super) fn set_settle_wait(&self, wait: Duration) {
        *locked(&self.settle_wait) = wait;
    }

    /// The run's id: the one set, else a new one for each job.
    fn run_id(&self) -> String {
        locked(&self.run_id)
            .clone()
            .unwrap_or_else(|| uuid::Uuid::new_v4().simple().to_string())
    }

    /// A lifecycle begins, in `run`.
    fn start(&self, run: u64, tenant: &str, name: &str) -> u64 {
        let task = NEXT_TASK.fetch_add(1, Ordering::Relaxed);
        locked(&PENDING).insert(task, (name.to_owned(), false));
        locked(&self.live).insert(
            task,
            Live {
                run,
                orphaned: false,
                tenant: tenant.to_owned(),
                name: name.to_owned(),
                reported: false,
            },
        );
        task
    }

    /// The request of `task` was dropped: `settle` waits for it from now on.
    fn orphan(&self, task: u64) {
        if let Some(entry) = locked(&self.live).get_mut(&task) {
            entry.orphaned = true;
        }
    }

    /// `task` is done (or given up on). A job that may remain stays in
    /// [`pending_jobs`], unless `gone`: the task's own outcome left no job
    /// (it confirmed the delete, even after `settle` gave up on it).
    fn finish(&self, task: u64, gone: bool) {
        locked(&self.live).remove(&task);
        let mut pending = locked(&PENDING);
        if gone || pending.get(&task).is_some_and(|(_, remains)| !remains) {
            pending.remove(&task);
        }
        drop(pending);
        self.changed.notify_waiters();
    }

    /// How long `settle` waits.
    fn settle_wait(&self) -> Duration {
        *locked(&self.settle_wait)
    }

    /// The tenant `task` runs on.
    fn tenant_of(&self, task: u64) -> String {
        locked(&self.live)
            .get(&task)
            .map(|entry| entry.tenant.clone())
            .unwrap_or_default()
    }

    /// The orphans of `run` still running: `(task, name)`.
    fn orphans_of(&self, run: u64) -> Vec<(u64, String)> {
        locked(&self.live)
            .iter()
            .filter(|(_, entry)| entry.run == run && entry.orphaned)
            .map(|(task, entry)| (*task, entry.name.clone()))
            .collect()
    }

    /// A job of `run` may remain on the tenant: logged (at ERROR, so that
    /// `--quiet` still prints the name), listed by [`pending_jobs`] and kept
    /// for `settle`. A task that `settle` already gave up on, and reported,
    /// is not reported again.
    fn leave(&self, run: u64, task: u64, tenant: &str, job: String) {
        // The claim is made under the lock: the task and `settle` never both
        // report one job.
        {
            let mut live = locked(&self.live);
            match live.get_mut(&task) {
                Some(entry) if !entry.reported => entry.reported = true,
                _ => return,
            }
        }
        tracing::error!(
            tenant = %tenant,
            job = %job,
            "a Datadog historical job may remain on the tenant; delete it by hand"
        );
        locked(&PENDING).insert(task, (job.clone(), true));
        locked(&self.leftovers).push((run, job));
    }

    /// The jobs of `run` that may remain, taken.
    fn take_leftovers(&self, run: u64) -> Vec<String> {
        let mut left = locked(&self.leftovers);
        let (mine, others): (Vec<_>, Vec<_>) = left.drain(..).partition(|(id, _)| *id == run);
        *left = others;
        mine.into_iter().map(|(_, job)| job).collect()
    }
}

/// Marks the lifecycle an orphan when the request that started it is dropped
/// (a cancel, the executor's deadline), and tells it to cancel and delete.
struct Orphaning {
    jobs: Arc<Jobs>,
    task: u64,
    own: CancellationToken,
    armed: bool,
}

impl Orphaning {
    /// The request got its answer: nothing was left.
    fn disarm(&mut self) {
        self.armed = false;
    }
}

impl Drop for Orphaning {
    fn drop(&mut self) {
        if self.armed {
            self.own.cancel();
            self.jobs.orphan(self.task);
        }
    }
}

/// What a lifecycle came to.
struct Outcome {
    /// What the request is answered.
    result: Result<NativeAlerts, ConnectorError>,
    /// The job that may remain on the tenant, if one does: its name, and its
    /// id when it is known.
    remains: Option<String>,
}

/// Why a create gave no job.
struct Failed {
    error: ConnectorError,
    /// A job named so may exist anyway.
    remains: bool,
}

impl Failed {
    /// Nothing was made.
    fn none(error: ConnectorError) -> Self {
        Self {
            error,
            remains: false,
        }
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
    async fn run(self) -> Outcome {
        let cx = TenantContext {
            tenant: &self.tenant,
            http: &self.http,
            cancel: &self.own,
        };
        let keys = match Keys::of(cx) {
            Ok(keys) => keys,
            Err(error) => {
                return Outcome {
                    result: Err(error),
                    remains: None,
                };
            }
        };
        let backtest = &self.backtest;
        let id = match backtest
            .create(cx, &keys, &self.definition, &self.name)
            .await
        {
            Ok(id) => id,
            Err(failed) => {
                return Outcome {
                    result: Err(failed.error),
                    remains: failed.remains.then(|| self.name.clone()),
                };
            }
        };
        let mut finished = false;
        let read = backtest
            .run(cx, &keys, &id, &self.request, &mut finished)
            .await;
        let cleaned = backtest.clean_up(cx, &keys, &id, finished).await;
        match (read, cleaned) {
            (Ok(alerts), Ok(())) => Outcome {
                result: Ok(alerts),
                remains: None,
            },
            // The job is still there: that is reported, not hidden behind a
            // count.
            (Ok(_), Err(left)) => Outcome {
                result: Err(left),
                remains: Some(format!("{} (job {id})", self.name)),
            },
            (Err(error), Ok(())) => Outcome {
                result: Err(error),
                remains: None,
            },
            // The run's own failure is the answer; the job it leaves is
            // reported beside it.
            (Err(error), Err(_)) => Outcome {
                result: Err(error),
                remains: Some(format!("{} (job {id})", self.name)),
            },
        }
    }
}

impl DatadogBacktest {
    /// One chunk of the native plan: a job, its signals, its cleanup.
    ///
    /// The job's lifecycle runs as a task of its own that owns its cleanup and
    /// records its own outcome: a cancel of the run, or this future dropped
    /// (the executor's deadline), tells the task to cancel and delete its job,
    /// and does not stop it. A job that may remain is logged and kept by the
    /// task whether or not anyone still listens;
    /// [`Backtester::settle`](super::Backtester::settle) waits for the
    /// orphans of the run and returns them.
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
        let run = super::run_id();
        let own = CancellationToken::new();
        let task = self.jobs.start(run, &tenant, &name);
        // Dropped with this future, unless the answer came: the task is told,
        // and `settle` waits for it.
        let mut guard = Orphaning {
            jobs: Arc::clone(&self.jobs),
            task,
            own: own.clone(),
            armed: true,
        };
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
        let jobs = Arc::clone(&self.jobs);
        let (sender, mut receiver) = oneshot::channel();
        // Not a `JoinSet`: a task that is dropped is aborted, and this one
        // must reach its delete.
        // The task runs on a worker thread, where the caller's log layer (set
        // for the calling thread only) is not: it carries the caller's
        // dispatcher, so the name of a job that may remain is logged.
        let dispatch = tracing::dispatcher::get_default(Clone::clone);
        tokio::spawn(
            async move {
                let outcome = lifecycle.run().await;
                let gone = outcome.remains.is_none();
                if let Some(job) = outcome.remains {
                    jobs.leave(run, task, &tenant, job);
                }
                let _ = sender.send(outcome.result);
                jobs.finish(task, gone);
            }
            .with_subscriber(dispatch),
        );
        let bound = self.jobs.settle_wait();
        tokio::select! {
            biased;
            () = cx.cancel.cancelled() => {
                own.cancel();
                // The task cancels and deletes its job; its answer is waited
                // for, bounded, and the run is cancelled whatever it says. A
                // task that is not done by then stays an orphan.
                if tokio::time::timeout(bound, &mut receiver).await.is_ok() {
                    guard.disarm();
                }
                Err(ConnectorError::Cancelled)
            }
            answer = &mut receiver => {
                guard.disarm();
                answer.unwrap_or_else(|_| Err(refusal(&cx.tenant.label.tenant, "the historical job's task ended unexpectedly")))
            }
        }
    }

    /// Waits, bounded by [`SETTLE_WAIT`], for the lifecycles of this run whose
    /// request was dropped, and returns the jobs of this run that may remain on
    /// a tenant. Another run's jobs, live or orphaned, are not waited for; a
    /// task that is not done in time is reported and left running.
    pub(super) async fn settle_jobs(&self) -> Vec<String> {
        let run = super::run_id();
        let deadline = tokio::time::sleep(self.jobs.settle_wait());
        tokio::pin!(deadline);
        loop {
            let notified = self.jobs.changed.notified();
            tokio::pin!(notified);
            notified.as_mut().enable();
            let orphans = self.jobs.orphans_of(run);
            if orphans.is_empty() {
                break;
            }
            tokio::select! {
                () = &mut notified => {}
                () = &mut deadline => {
                    for (task, name) in orphans {
                        let tenant = self.jobs.tenant_of(task);
                        self.jobs.leave(run, task, &tenant, name);
                        self.jobs.finish(task, false);
                    }
                    break;
                }
            }
        }
        self.jobs.take_leftovers(run)
    }

    /// The route of the job's own requests: its pace, waits ended by `wait`.
    fn job_route<'a>(&'a self, wait: &'a CancellationToken, writes: bool) -> Route<'a> {
        Route {
            pace: Some(&self.jobs.pace),
            wait,
            writes,
            unsent: None,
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
    ) -> Result<String, Failed> {
        let tenant = &cx.tenant.label.tenant;
        let body = json!({
            "data": {
                "type": "historicalDetectionsJobCreate",
                // `signalOutput` is unverified: the docs say it is whether the
                // job outputs signals when results are converted.
                "attributes": { "jobDefinition": definition, "signalOutput": false },
            }
        });
        let bytes =
            serde_json::to_vec(&body).map_err(|_| Failed::none(unreadable(tenant, "job")))?;
        let flying = CancellationToken::new();
        let on_the_wire = TenantContext {
            cancel: &flying,
            ..cx
        };
        let unsent = AtomicBool::new(false);
        let route = Route {
            unsent: Some(&unsent),
            ..self.job_route(cx.cancel, true)
        };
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
                return Err(Failed::none(failure(answer.status, tenant, "job request")));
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
            ) => return Err(Failed::none(error)),
            // It never left (a refused connection, DNS, a refused
            // certificate): the tenant did nothing with it.
            Err(error) if unsent.load(Ordering::Relaxed) => return Err(Failed::none(error)),
            // Gone after it left: reset, timeout.
            Err(error) => error,
        };
        Err(self.recover(cx, keys, name, unknown).await)
    }

    /// A create whose outcome is unknown: every job of the tenant is looked
    /// at, page after page, for the unique name, and the one found is deleted.
    /// `unknown` is the answer only when the whole list was read and none had
    /// the name; a list that could not be read in full (an error, the page
    /// cap, a tenant that ignores the paging) says a job may remain.
    async fn recover(
        &self,
        cx: TenantContext<'_>,
        keys: &Keys<'_>,
        name: &str,
        unknown: ConnectorError,
    ) -> Failed {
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
                unsent: None,
            };
            let mut previous: Option<Vec<String>> = None;
            for page in 0..LOOKUP_PAGES {
                let listed = self
                    .send_with(
                        cx,
                        keys,
                        Method::GET,
                        &list_path(page),
                        None,
                        "job lookup",
                        route,
                    )
                    .await;
                let Ok(Fetched::Answer(answer)) = listed else {
                    return Err(());
                };
                if answer.status != 200 {
                    return Err(());
                }
                let value: Value = answer.read().ok_or(())?;
                let jobs = value.get("data").and_then(Value::as_array).ok_or(())?;
                // An empty page ends the list: nothing had the name.
                if jobs.is_empty() {
                    return Ok(false);
                }
                // A page that is the one before it: the tenant ignores the
                // paging, so the rest of the list was never seen.
                let ids: Vec<String> = jobs
                    .iter()
                    .map(|job| {
                        job.get("id")
                            .and_then(Value::as_str)
                            .unwrap_or_default()
                            .to_owned()
                    })
                    .collect();
                if previous.as_ref() == Some(&ids) {
                    return Err(());
                }
                previous = Some(ids);
                for job in jobs {
                    if job.pointer("/attributes/jobName").and_then(Value::as_str) != Some(name) {
                        continue;
                    }
                    let id = job
                        .get("id")
                        .and_then(Value::as_str)
                        .and_then(valid_id)
                        .ok_or(())?;
                    self.delete_job(cx, keys, id, &token)
                        .await
                        .map_err(|_| ())?;
                    // Names are unique: the job is deleted.
                    return Ok(true);
                }
            }
            // The page cap: the list was not read in full.
            Err(())
        };
        match tokio::time::timeout(CLEANUP_WAIT, work).await {
            // The whole list was read: it holds no such job, or it was deleted.
            Ok(Ok(_)) => Failed::none(unknown),
            _ => Failed {
                error: may_remain(),
                remains: true,
            },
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
        // One part, read to its end by the page that names no next: a cut
        // page, or a cursor past the last page allowed, is a lower bound.
        let mut pages = Parts::new(1);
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
                Fetched::Cut(_) => break,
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
            let done = value.pointer("/meta/status").and_then(Value::as_str) == Some("done");
            cursor = crate::completeness::datadog_cursor(&value)
                .ok_or_else(|| unreadable(tenant, "signal read"))?;
            pages.page(Extent::of(false, !done), cursor.is_some());
            if cursor.is_none() {
                break;
            }
        }
        out.truncated = pages.extent().lower_bound();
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
            unsent: None,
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
            // A rate limit that stayed: the tenant answered, and it said 429.
            Err(ConnectorError::Inconclusive { status: 429, .. }) => Err(Left::Status(429)),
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
                    unsent: None,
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
    fn a_delete_that_may_not_have_happened_says_why_without_inventing_a_status() {
        let said = |left: Left| match left.error("t1", "job-1") {
            ConnectorError::Inconclusive {
                status, message, ..
            } => (status, message),
            other => panic!("{other:?}"),
        };
        assert_eq!(
            said(Left::Status(409)),
            (
                409,
                "Datadog job job-1 on t1 could not be deleted (HTTP 409); delete it by hand"
                    .to_owned()
            )
        );
        assert_eq!(
            said(Left::Cut(504)),
            (504, "Datadog job job-1 on t1 could not be deleted (no answer in time, HTTP 504); delete it by hand".to_owned())
        );
        assert_eq!(
            said(Left::NoAnswer),
            (0, "Datadog job job-1 on t1 could not be deleted (the request was not sent or not answered); delete it by hand".to_owned())
        );
        assert_eq!(
            said(Left::TimedOut),
            (0, "Datadog job job-1 on t1 could not be deleted (the cleanup ran out of time); delete it by hand".to_owned())
        );
    }

    #[test]
    fn a_job_id_is_used_only_when_it_is_safe_to_say() {
        for good in ["a", "job-1", "A_b.c-9", &"x".repeat(128)] {
            assert_eq!(valid_id(good), Some(good), "{good}");
        }
        for bad in ["", "bad id", "a/b", "a\nb", "é", &"x".repeat(129)] {
            assert_eq!(valid_id(bad), None, "{bad:?}");
        }
    }

    #[test]
    fn settle_waits_longer_than_the_work_it_waits_for() {
        // The create's read timeout, which nothing cancels, then the cleanup.
        assert!(SETTLE_WAIT > AGGREGATE_WAIT + CLEANUP_WAIT);
        assert_eq!(SETTLE_WAIT, Duration::from_secs(160));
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

    fn jobs() -> Jobs {
        Jobs::new(Pace::new(
            1,
            Duration::from_secs(1),
            1,
            Arc::new(crate::pace::SystemClock::default()),
        ))
    }

    #[test]
    fn a_task_is_on_the_tenant_it_started_on_and_an_unknown_one_on_none() {
        let jobs = jobs();
        let task = jobs.start(7, "tenant-a", "job-a");
        assert_eq!(jobs.tenant_of(task), "tenant-a");
        assert_eq!(jobs.tenant_of(u64::MAX), "");
        jobs.finish(task, true);
    }

    /// A request that got its answer leaves its task alone; one dropped before cancels the
    /// task and marks it an orphan.
    #[test]
    fn only_a_guard_still_armed_orphans_its_task() {
        let jobs = Arc::new(jobs());
        let task = jobs.start(9, "t1", "job-guarded");
        let orphaned = |jobs: &Jobs| locked(&jobs.live).get(&task).map(|live| live.orphaned);
        let own = CancellationToken::new();
        let mut answered = Orphaning {
            jobs: Arc::clone(&jobs),
            task,
            own: own.clone(),
            armed: true,
        };
        answered.disarm();
        drop(answered);
        assert!(!own.is_cancelled());
        assert_eq!(orphaned(&jobs), Some(false));
        drop(Orphaning {
            jobs: Arc::clone(&jobs),
            task,
            own: own.clone(),
            armed: true,
        });
        assert!(own.is_cancelled());
        assert_eq!(orphaned(&jobs), Some(true));
        jobs.finish(task, true);
    }

    #[test]
    fn a_job_that_may_remain_is_left_once_however_often_it_is_reported() {
        let jobs = jobs();
        let task = jobs.start(41, "t1", "job-once");
        jobs.leave(41, task, "t1", "job-once".to_owned());
        jobs.leave(41, task, "t1", "job-once".to_owned());
        // A task that is not live is not reported at all.
        jobs.leave(41, u64::MAX, "t1", "job-ghost".to_owned());
        assert_eq!(jobs.take_leftovers(41), ["job-once"]);
        assert!(jobs.take_leftovers(41).is_empty());
        jobs.finish(task, true);
    }
}
