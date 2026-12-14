//! Datadog's historical job (`specs/backtest.md`, Safety and cost; issue 11j of
//! epic #3632): the **native** plan of [`Backtester::native`](super::Backtester::native), behind a
//! per-tenant opt-in. Datadog replays the rule itself over a window and the
//! signals it would have raised are read back.
//!
//! This is the one write the spec allows a backtest: a job object on the
//! tenant (a beta API; it needs the rules-write scope of the Cloud SIEM API), so it lives
//! in a file of its own. `datadog.rs`'s `FORBIDDEN` stays strict, and this
//! file's list names the same endpoint, allowed here and nowhere else by
//! `tests/backtest_read_only.rs`'s `ALLOWED_WRITES`.
//!
//! # The opt-in
//!
//! **Fail closed.** [`Backtester::native`](super::Backtester::native) refuses, and sends nothing,
//! unless the caller registered the tenant with
//! [`DatadogBacktest::allow_jobs`], which records it only when the tenant's
//! `[tenants.backtest]` makes the job plan [`Native::Allowed`]: `native_jobs =
//! true` and a credential that may write. `NotRequested` (no `native_jobs`) and
//! `FallBack` (a read-only credential) are refusals with their own fixed words,
//! so the executor falls back to the estimate of 11i.
//!
//! # One chunk
//!
//! A [`NativeRequest`] holds a window of at most [`JOB_CHUNK`] (the maximum
//! range of a job is **unverified**, RFC question 12; seven days is
//! conservative). It is one job:
//!
//! 1. **Create** `POST .../jobs` with a `jobDefinition` made of the compiled
//!    rule (`name`, `message`, `type`, `queries`, `cases`, `options`,
//!    `calculatedFields`, `groupSignalsBy`, `tags`), the window as `from` and
//!    `to` in epoch milliseconds (**unverified**; the docs give no unit) and
//!    **no notifications**: each case's `notifications` is emptied, and the job
//!    has none of its own. The rule is not deployed, so `fromRule` (which needs
//!    a rule id) is not used. More than ten queries or cases is refused, as the
//!    API does. A create is **never sent again** after a timeout or a gateway
//!    error (it may have made a job nobody can name): that is
//!    [`ConnectorError::Inconclusive`], and the job is named
//!    `opentide backtest: <rule>` so it can be found. A `429` was not executed
//!    and is resent, on the pacer.
//! 2. **Poll** `GET .../jobs/{id}` for `jobStatus` (the docs list no values:
//!    **unverified**). A status in [`DONE`] ends the wait; one in [`STOPPED`] is
//!    [`ConnectorError::Inconclusive`]; any other keeps waiting, at 5 seconds
//!    doubling to a minute, for [`JOB_WAIT`], after which the job is cancelled
//!    and deleted and the answer is `Inconclusive`. A `failure.reason` is read
//!    by its code: `rule_configuration` is [`ConnectorError::Refused`] (the rule
//!    cannot run), `query_too_expensive` and any other is `Inconclusive`, so the
//!    planner shrinks the chunk.
//! 3. **Read** the signals, `GET .../jobs/{id}/histsignals` for the window,
//!    paged by `meta.page.after`. A signal counts at its `attributes.timestamp`,
//!    clamped to the request's half-open window, so adjacent chunks count a
//!    signal once; its key is the values of the rule's `groupSignalsBy` (or its
//!    queries' `groupByFields`) in `attributes.attributes`. A cursor left at
//!    [`MAX_PAGES`] pages, a page the server cut, or a `meta.status` other than
//!    `done` is `truncated`: a lower bound. No signal is ever converted
//!    (converting a result is forbidden): a converted result notifies.
//! 4. **Clean up**, always (a success, a failure, a timeout and a cancelled
//!    run): a job not seen to have finished is cancelled (`PATCH .../cancel`),
//!    then deleted (`DELETE .../jobs/{id}`), each once, on a token of its own so
//!    a cancelled run still cleans up, within [`CLEANUP_WAIT`]. The docs state no
//!    expiry for a job object, so the file does not leave one to expire. A
//!    cleanup that fails to delete (anything but a `2xx` or a `404`: the job is
//!    already gone) is **reported, never silent**: [`ConnectorError::Inconclusive`]
//!    naming the job id, in place of the count (a count beside a job left
//!    behind would hide it), or, when the run had failed already, logged beside
//!    that failure. A cancel that fails is ignored: a job that ended answers a
//!    conflict.
//!
//! A chunk after the first reports its start in `state_resets`: each job
//! starts without the open signals of the one before.
//!
//! One job runs at a time per backtester (the concurrency of jobs is
//! **unverified**), on top of the pace of 11i, which every request here takes
//! a place in. Polls cost requests: the interval doubles to spare the budget.
//!
//! # What a failure says
//!
//! The error class and the HTTP status or the job's own failure code, with
//! fixed text: never the vendor's message (drift's rule, `docs/cli/drift.md`,
//! "What a report prints"). Unset keys are the tenant's
//! `MissingCredential`; a refused key is `Authentication`.
//!
//! # Least privilege
//!
//! The Cloud SIEM scopes for rules write (create and cancel), rules read (the
//! job) and signals read (its signals), and the right to delete a job (not
//! stated by the docs). A read-only credential gets the estimate.

use std::collections::BTreeSet;
use std::sync::Mutex;
use std::time::Duration;

use jiff::Timestamp;
use opentide_compile::backtest::Alert;
use serde_json::{Map, Value, json};
use tokio::sync::Semaphore;
use tokio_util::sync::CancellationToken;

use super::datadog::{DatadogBacktest, Fetched, Keys, failure, no_counts, refusal, unreadable};
use super::{NativeAlerts, NativeRequest};
use crate::answer::Answer;
use crate::connector::{TenantContext, TimeWindow};
use crate::datadog::PLATFORM;
use crate::error::ConnectorError;
use crate::tenant::{Backtest, Native, NativeWrite, TenantLabel};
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

/// The tenants that allow a historical job, and the one job at a time.
#[derive(Debug)]
pub struct Jobs {
    allowed: Mutex<BTreeSet<TenantLabel>>,
    one: Semaphore,
}

impl Default for Jobs {
    fn default() -> Self {
        Self {
            allowed: Mutex::default(),
            one: Semaphore::new(1),
        }
    }
}

impl Jobs {
    /// Whether the tenant `label` was registered.
    fn allows(&self, label: &TenantLabel) -> bool {
        self.allowed
            .lock()
            .is_ok_and(|allowed| allowed.contains(label))
    }

    /// Registers the tenant `label`.
    fn allow(&self, label: &TenantLabel) {
        if let Ok(mut allowed) = self.allowed.lock() {
            allowed.insert(label.clone());
        }
    }
}

impl DatadogBacktest {
    /// Lets the historical job run on the tenant `label`, when its
    /// `[tenants.backtest]` (`backtest`, from
    /// [`backtest_connection`](crate::backtest_connection)) allows it: `native_jobs
    /// = true` and a credential that may write. Returns whether it was
    /// registered. This is the only way a tenant is registered, and the
    /// registration is this backtester's own, by the tenant's full label.
    /// Without it, [`Backtester::native`](super::Backtester::native) refuses
    /// and sends nothing.
    ///
    // TODO(#3667): the command must call this right after `backtest_connection`,
    // with the tenant's label and the `Backtest` it returned, before any plan
    // that may use `native()` runs.
    pub fn allow_jobs(&self, label: &TenantLabel, backtest: &Backtest) -> bool {
        let allowed = backtest.native(NativeWrite::Job) == Native::Allowed;
        if allowed {
            self.jobs.allow(label);
        }
        allowed
    }

    /// One chunk of the native plan: a job, its signals, its cleanup.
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
        let keys = Keys::of(cx)?;
        let window = request.window;
        let definition = job_definition(&request.compiled, window, &tenant)?;
        // A window with no width holds no signal: nothing to ask.
        if window.end <= window.start {
            return Ok(NativeAlerts::default());
        }
        let _one = tokio::select! {
            one = self.jobs.one.acquire() => one.map_err(|_| ConnectorError::Cancelled)?,
            () = cx.cancel.cancelled() => return Err(ConnectorError::Cancelled),
        };
        let id = self.create(cx, &keys, &definition).await?;
        let mut finished = false;
        let read = self.run(cx, &keys, &id, request, &mut finished).await;
        let cleaned = self.clean_up(cx, &keys, &id, finished).await;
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
                    tenant = %cx.tenant.label.tenant,
                    job = %id,
                    "a Datadog historical job was left behind: {left}"
                );
                Err(error)
            }
        }
    }

    /// Creates the job; its id.
    async fn create(
        &self,
        cx: TenantContext<'_>,
        keys: &Keys<'_>,
        definition: &Value,
    ) -> Result<String, ConnectorError> {
        let tenant = &cx.tenant.label.tenant;
        let body = json!({
            "data": {
                "type": "historicalDetectionsJobCreate",
                "attributes": { "jobDefinition": definition, "signalOutput": false },
            }
        });
        let bytes = serde_json::to_vec(&body).map_err(|_| unreadable(tenant, "job"))?;
        let fetched = self
            .send_with(
                cx,
                keys,
                Method::POST,
                JOBS_PATH,
                Some(&bytes),
                "job request",
                true,
            )
            .await?;
        let answer = match fetched {
            // It may have made a job nobody can name: never sent again.
            Fetched::Cut(status) => return Err(no_counts(tenant, status, "job request")),
            Fetched::Answer(answer) => answer,
        };
        if !(200..300).contains(&answer.status) {
            return Err(failure(answer.status, tenant, "job request"));
        }
        answer
            .read::<Value>()
            .as_ref()
            .and_then(|value| value.pointer("/data/id"))
            .and_then(Value::as_str)
            .filter(|id| !id.is_empty())
            .map(str::to_owned)
            .ok_or_else(|| unreadable(tenant, "job request"))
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

    /// Polls the job until it finishes.
    async fn wait(
        &self,
        cx: TenantContext<'_>,
        keys: &Keys<'_>,
        id: &str,
    ) -> Result<(), ConnectorError> {
        let tenant = &cx.tenant.label.tenant;
        let path = format!("{JOBS_PATH}/{}", segment(id));
        let (mut waited, mut every) = (Duration::ZERO, POLL_FIRST);
        loop {
            let fetched = self
                .send_with(cx, keys, Method::GET, &path, None, "job poll", false)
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
            if waited >= JOB_WAIT {
                return Err(no_counts(tenant, 504, "job"));
            }
            self.pace.clock().sleep(every, cx.cancel).await?;
            waited = waited.saturating_add(every);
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
            let fetched = self
                .send_with(cx, keys, Method::GET, &path, None, "signal read", false)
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

    /// Cancels the job when it was not seen to finish, then deletes it, each
    /// once, on a token of its own so a cancelled run still cleans up. An
    /// error says the job is still on the tenant; a job that is already gone
    /// (`404`) is cleaned up.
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
        let path = format!("{JOBS_PATH}/{}", segment(id));
        let left = |status: u16| {
            ConnectorError::inconclusive(
                PLATFORM,
                &tenant,
                status,
                format!(
                    "Datadog job {id} on {tenant} could not be deleted (HTTP {status}); delete it by hand"
                ),
                None,
            )
        };
        let work = async {
            if !finished {
                // Best effort: a job that has ended answers a conflict.
                let cancel = format!("{path}/cancel");
                let _ = self
                    .send_with(cx, keys, Method::PATCH, &cancel, None, "job cancel", true)
                    .await;
            }
            match self
                .send_with(cx, keys, Method::DELETE, &path, None, "job delete", true)
                .await
            {
                Ok(Fetched::Answer(answer))
                    if (200..300).contains(&answer.status) || answer.status == 404 =>
                {
                    Ok(())
                }
                Ok(Fetched::Answer(answer)) => Err(left(answer.status)),
                Ok(Fetched::Cut(status)) => Err(left(status)),
                Err(_) => Err(left(504)),
            }
        };
        // A cleanup that does not finish is given up on, and reported.
        tokio::time::timeout(CLEANUP_WAIT, work)
            .await
            .unwrap_or_else(|_| Err(left(504)))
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

/// The `jobDefinition` of the compiled rule over `window`, with no
/// notifications.
fn job_definition(
    compiled: &opentide_compile::Json,
    window: TimeWindow,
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
    definition.insert("name".into(), json!(format!("opentide backtest: {name}")));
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
