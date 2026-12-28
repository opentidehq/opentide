//! The executor: it runs a plan against a [`Backtester`]
//! with bounded concurrency, folds the answers through the simulator, checks a
//! folded replay against three runs sent one by one, and marks every lower
//! bound (`specs/backtest.md`, Execution plans, Completeness, Safety and
//! cost).
//!
//! # What an execution does
//!
//! [`execute`] looks the measurement up in the [`Cache`](super::cache::Cache),
//! and on a miss sends the plan's queries (never more than the platform's
//! [`Limits::concurrency`] at once for the tenant, at its
//! [`Limits::per_minute`] pace, shared by every rule of the process), then
//! turns the answers into one [`Measurement`]:
//!
//! | Plan | What is sent | What the answers become |
//! |---|---|---|
//! | `native` | the vendor's replay, chunk by chunk | its alerts, bucketed by UTC day; `state_reset` when a chunk lost state |
//! | `folded` | one query (or one per chunk) over the span, and the runs of the self-check | the simulator over the rows; the self-check compares three runs |
//! | `per_run` | one query per run | the rows of every run, merged, through the simulator |
//! | `estimate` | one search | the simulator with no runs; `streaming` |
//!
//! # Lower bounds
//!
//! A count that may be too low says so, and a result is never dropped for it:
//! `truncated` (the answer holds the platform's row cap, or says it was cut),
//! `partial`, `aborted`, `timed_out` (the `budget` ran out, or one query
//! outlived the platform's timeout: what finished is kept, and nothing more is
//! sent) and `quota_exhausted` (the tenant answered 429 after the retries: a backstop after
//! the fact, not the spec's proactive per-tenant metering of Defender's query
//! time, which is #3708).
//!
//! # A tenant that fails
//!
//! A failure of the tenant itself (credentials, network, a server error that
//! outlasted the retries) stops the execution: no request is sent after it
//! (those already in flight finish), and the answer is
//! [`ExecError::Connector`], which the command reports as `unreachable` with
//! [`ExecError::reason`], a fixed class that holds nothing of the vendor's
//! text. A query the tenant refused is [`ExecError::Rejected`]
//! (`unsupported`, `query_rejected`). Neither is an exit code.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::Duration;

use jiff::Timestamp;
use opentide_compile::backtest::keys;
use opentide_compile::backtest::sample::{Stratum, extrapolate};
use opentide_compile::backtest::simulate::simulate;
use opentide_compile::backtest::{
    AlertModel, Daily, Extracted, Fidelity, LowerBound, Measurement, NotModelled, Note,
    Observation, Peak, PlanKind, Range, Run, SampleInterval, SimError, Simulated, Window,
};
use tokio::sync::Semaphore;
use tokio::time::Instant;

use super::cache::{Cache, CacheKey, NoCache};
use super::plan::{Phase, Plan, PlannedQuery, PlannedRequest};
use super::{
    Backtester, Bins, BinsRequest, Limits, NativeAlerts, NativeRequest, Rows, RowsRequest,
    SourceEvents, SourceOrigin, SourceRequest, UnsupportedScope,
};
use crate::TenantLabel;
use crate::connector::{BoxFuture, TenantContext, TimeWindow};
use crate::deadline::deadline_after;
use crate::error::ConnectorError;
use crate::pace::Pacer;

/// The most observations a count query's bins are expanded into: the bins of
/// a count query stand for that many rows, and the simulator reads rows.
/// Past it the answer is `truncated`.
pub const MAX_EXPANDED_ROWS: u64 = 1_000_000;

/// How many alerts the self-check compares a folded replay on: the plan's
/// three runs (`specs/backtest.md`, Execution plans).
pub const SELF_CHECK_RUNS: usize = 3;

/// Why an execution gave no measurement.
///
/// **Every variant is a result that could not be measured**, and the command
/// reports it as `unreachable` (level `unmeasured`, so the budget's
/// `unmeasured` key decides whether it fails), with [`ExecError::reason`] as
/// its reason. That includes [`ExecError::Rejected`]: a tenant that will not
/// run a compiled query is not a rule without a backtest, so it is never
/// `unsupported` (which passes at `info`).
#[derive(Debug, thiserror::Error)]
pub enum ExecError {
    /// A part the executor needs is not filled in yet.
    #[error(transparent)]
    NotModelled(#[from] NotModelled),
    /// The tenant failed: the result is `unreachable`.
    #[error(transparent)]
    Connector(#[from] ConnectorError),
    /// The tenant refused a query: the result is `unreachable`, with the
    /// reason `query_rejected`.
    ///
    /// The error's [`ConnectorError::text`] is the message, so a refusal that
    /// carries the tenant's reason (Elastic's native backtest names the
    /// request it refused and quotes its answer) says it here too.
    #[error("the tenant rejected the query: {}", .0.text())]
    Rejected(ConnectorError),
    /// The sources the rule names cannot be replayed (a data view that cannot
    /// be read, or has runtime fields): the result is `unsupported`, with this
    /// reason ([`UnsupportedScope::as_str`]), and nothing was searched. Never
    /// `unreachable`: a rule on a data view must not fail the gate under a
    /// read-only credential.
    #[error("{0}")]
    Unsupported(UnsupportedScope),
    /// The backtester has no way to measure the rule here: no replay of its
    /// language, and no native plan the credential may run. The result is
    /// `unsupported`, with the backtester's own words, and nothing wrong was
    /// done by the tenant.
    #[error("{0}")]
    NoReplay(ConnectorError),
    /// The simulator could not answer.
    #[error(transparent)]
    Simulator(#[from] SimError),
    /// The run was cancelled (Ctrl-C): nothing is reported for the tenant.
    #[error("interrupted")]
    Cancelled,
    /// The run failed with the error inside, and a job it created on the
    /// tenant may remain (backtest 1.4): the result is the inner error's
    /// (`reason` is its), with the note `job_may_remain`. The job's name is on
    /// standard error, never in the report; it is here, for a caller that
    /// has no report (an SDK error). A cancelled run is wrapped too: its
    /// `cause()` is [`ExecError::Cancelled`], which reports nothing for the
    /// tenant.
    #[error("{error}")]
    JobMayRemain {
        /// The failure itself.
        error: Box<ExecError>,
        /// The names of the jobs that may remain on the tenant.
        jobs: Vec<String>,
    },
}

impl ExecError {
    /// The failure itself, under the mark of a job that may remain.
    #[must_use]
    pub fn cause(&self) -> &ExecError {
        match self {
            Self::JobMayRemain { error, .. } => error.cause(),
            error => error,
        }
    }

    /// The names of the jobs that may remain on the tenant (backtest 1.4);
    /// empty when none does.
    #[must_use]
    pub fn jobs(&self) -> &[String] {
        match self {
            Self::JobMayRemain { jobs, .. } => jobs,
            _ => &[],
        }
    }

    /// Whether a job the run created may remain on the tenant: the result
    /// carries the note [`Note::JobMayRemain`].
    #[must_use]
    pub fn job_may_remain(&self) -> bool {
        matches!(self, Self::JobMayRemain { .. })
    }

    /// The class a result reports as its `reason`: a fixed word, never the
    /// vendor's text, a URL or a variable's value.
    pub fn reason(&self) -> &'static str {
        match self {
            Self::NotModelled(_) => "not_modelled",
            Self::Rejected(_) => "query_rejected",
            Self::NoReplay(_) => "no_replay",
            Self::Unsupported(why) => why.as_str(),
            Self::Simulator(_) => "simulator",
            Self::Cancelled => "interrupted",
            Self::JobMayRemain { error, .. } => error.reason(),
            Self::Connector(error) => match error {
                ConnectorError::MissingCredential { .. }
                | ConnectorError::Authentication { .. }
                | ConnectorError::Forbidden { .. }
                | ConnectorError::Setup { .. } => "credentials",
                ConnectorError::Unreachable { .. } | ConnectorError::NetworkUnavailable { .. } => {
                    "network"
                }
                ConnectorError::Inconclusive { .. } => "server_error",
                ConnectorError::Crashed { .. } => "crashed",
                _ => "failed",
            },
        }
    }
}

/// What an execution reads besides the backtester and the plan: the queries
/// are in the plan, each with its request; the alert model the simulator
/// applies is `extracted.model`.
#[derive(Clone, Copy)]
pub struct ExecInput<'a> {
    /// The rule's schedule and alert model.
    pub extracted: &'a Extracted,
    /// The window to measure.
    pub window: &'a Window,
    /// The present: the tenant's retention is counted back from it.
    pub now: Timestamp,
    /// What is left of `[backtest] timeout` for this execution: what has not
    /// finished when it runs out is `incomplete` with `timed_out`. `None` is
    /// no bound.
    pub budget: Option<Duration>,
    /// Where measurements are kept and looked up.
    pub cache: &'a dyn Cache,
    /// How many of the noisiest grouping keys to keep with the measurement
    /// (`--samples N`); `0` keeps none. A kept measurement taken for fewer
    /// than this is a miss, never an empty list (the cache stores them with
    /// [`Measurement::samples_asked`]).
    pub samples: u32,
}

/// A kept measurement as a request for `asked` keys has it: `None`, a miss,
/// when it was taken for fewer keys than that and held as many as it was
/// taken for (it would answer with a list that reads as "no values", or a cut
/// one); else with at most `asked` of them, and none when none were asked.
// unproved(pending #5281)
fn fit(mut kept: Measurement, asked: u32) -> Option<Measurement> {
    // A list shorter than what was asked for is complete: it answers any
    // number. One as long as that may have been cut, and answers no more.
    let complete = kept.samples.len() < usize::try_from(kept.samples_asked).unwrap_or(usize::MAX);
    if kept.samples_asked < asked && !complete {
        return None;
    }
    kept.samples
        .truncate(usize::try_from(asked).unwrap_or(usize::MAX));
    kept.samples_asked = asked;
    // Nothing ran for it now, so it has no run time.
    kept.slowest_run = None;
    Some(kept)
}

/// How long a tenant's backtest client waits for each part of an answer once
/// connected: at least `limits.request_timeout`, and the tenant's own `timeout`
/// when that is longer. [`backtest_connection`](crate::backtest_connection)
/// builds the client with it ([`HttpClient::with_read_timeout`](crate::HttpClient::with_read_timeout)); the transport applies it as the
/// client's read timeout, which a request's own timeout cannot lengthen, so a
/// request that the platform allows to wait long (Sentinel's ten minutes)
/// would otherwise be cut. The tenant's `timeout`, its connect timeout, is
/// left as it is, so an unreachable tenant fails as fast as it does for a
/// deploy.
pub fn read_timeout(limits: &Limits, base: &crate::HttpSettings) -> Duration {
    base.timeout.max(limits.request_timeout)
}

/// A simulator: [`simulate`], or another with its signature.
pub type Simulator<'a> = dyn Fn(&AlertModel, &[Run], &[Observation], &Window) -> Result<Simulated, SimError>
    + Send
    + Sync
    + 'a;

/// Runs `plan` on the tenant `cx` names, and measures it.
pub fn execute<'a>(
    backtester: &'a dyn Backtester,
    cx: TenantContext<'a>,
    plan: &'a Plan,
    input: ExecInput<'a>,
) -> BoxFuture<'a, Result<Measurement, ExecError>> {
    execute_with(backtester, cx, plan, input, &simulate)
}

/// [`execute`] with `simulator` where it calls [`simulate`].
pub fn execute_with<'a>(
    backtester: &'a dyn Backtester,
    cx: TenantContext<'a>,
    plan: &'a Plan,
    input: ExecInput<'a>,
    simulator: &'a Simulator<'a>,
) -> BoxFuture<'a, Result<Measurement, ExecError>> {
    Box::pin(async move { scoped(backtester, cx, plan, input, simulator, Retention::Ask).await })
}

/// One execution, in its own run scope: what a dropped request left running (a
/// historical job's cleanup) is waited for, bounded, before it returns, and
/// the jobs that may remain on the tenant are reported.
async fn scoped(
    backtester: &dyn Backtester,
    cx: TenantContext<'_>,
    plan: &Plan,
    input: ExecInput<'_>,
    simulator: &Simulator<'_>,
    retention: Retention,
) -> Result<Measurement, ExecError> {
    scoped_naming(backtester, cx, plan, input, simulator, retention)
        .await
        .0
}

/// [`scoped`] with the names of the jobs that may remain on the tenant, which
/// a caller that has no report to carry the note names itself (an SDK result).
// unproved(pending #5281)
async fn scoped_naming(
    backtester: &dyn Backtester,
    cx: TenantContext<'_>,
    plan: &Plan,
    input: ExecInput<'_>,
    simulator: &Simulator<'_>,
    retention: Retention,
) -> (Result<Measurement, ExecError>, Vec<String>) {
    let (measured, left) = settled_run(backtester, async {
        let sent = AtomicU32::new(0);
        run(
            backtester, cx, plan, input, simulator, &sent, retention, None,
        )
        .await
    })
    .await;
    (with_leftovers(measured, &left), left)
}

/// `work` as a run of its own, and what [`Backtester::settle`] left once it
/// ended: a request the work dropped is cleaned up before this returns.
// unproved(pending #5281)
async fn settled_run<T>(
    backtester: &dyn Backtester,
    work: impl Future<Output = T>,
) -> (T, Vec<String>) {
    let id = super::NEXT_RUN.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1;
    super::RUN
        .scope(id, async move { (work.await, backtester.settle().await) })
        .await
}

/// [`execute`] that also names the jobs that may remain on the tenant when the
/// run ends: the measurement carries the note `job_may_remain` and no name
/// (backtest 1.4, never in a report); an SDK names them on what it returns
/// (backtest 1.8). A failed run's error names them itself
/// ([`ExecError::jobs`]).
pub fn execute_naming<'a>(
    backtester: &'a dyn Backtester,
    cx: TenantContext<'a>,
    plan: &'a Plan,
    input: ExecInput<'a>,
) -> BoxFuture<'a, (Result<Measurement, ExecError>, Vec<String>)> {
    Box::pin(
        async move { scoped_naming(backtester, cx, plan, input, &simulate, Retention::Ask).await },
    )
}

/// [`execute`] for a tenant whose retention is already read
/// ([`read_retention`]): the execution does not ask again, so a rule measured
/// beside others, or a base beside its head, costs the tenant one retention
/// request in all. `retention` is what [`read_retention`] answered: `None`
/// when the tenant cannot say.
pub fn execute_known<'a>(
    backtester: &'a dyn Backtester,
    cx: TenantContext<'a>,
    plan: &'a Plan,
    input: ExecInput<'a>,
    retention: Option<Duration>,
) -> BoxFuture<'a, Result<Measurement, ExecError>> {
    Box::pin(async move {
        scoped(
            backtester,
            cx,
            plan,
            input,
            &simulate,
            Retention::Known(retention),
        )
        .await
    })
}

/// The measurement the cache holds for `plan`, if any, with no query sent: a
/// run that is fully cached asks the tenant for nothing, its retention
/// included. The key does not depend on the tenant's retention unless it
/// clipped the plan, so a plan made while the retention is unknown (`None`)
/// finds what an earlier run kept.
pub fn cached(
    backtester: &dyn Backtester,
    cx: TenantContext<'_>,
    plan: &Plan,
    input: &ExecInput<'_>,
) -> Option<Measurement> {
    let key = cache_key(plan, input, &cx.tenant.label, &backtester.limits());
    let mut kept = fit(input.cache.get(&key)?, input.samples)?;
    kept.queries_sent = 0;
    Some(kept)
}

/// The names the rule's own queries read that the tenant's retention is
/// asked under (each distinct name once, in the order the plan has them:
/// [`Backtester::retention`]). Empty, which asks for the whole tenant's, when
/// any query of the plan does not name them all: one with no source, or whose
/// filter holds no retention name (an SPL search by `sourcetype` only).
#[must_use]
pub fn retention_sources(plan: &Plan) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    let mut covered: Vec<Option<&str>> = Vec::new();
    for query in &plan.queries {
        if let PlannedRequest::Source(request) = &query.request {
            // A platform that keeps data per stream or index named in the
            // block (Graylog's `streams`) is asked for those, as a query's own
            // names are; a rule that names none reads the tenant's default.
            let Some(held) = request.filter.retention.as_ref().or_else(|| {
                (request.origin == SourceOrigin::Scope && !request.scope.is_empty())
                    .then_some(&request.scope)
            }) else {
                return Vec::new();
            };
            covered.push(query.label.as_deref());
            for name in held {
                if !names.contains(name) {
                    names.push(name.clone());
                }
            }
        }
    }
    // A sub-query with no source request reads something unknown.
    let unknown = plan.queries.iter().any(|query| {
        !matches!(query.request, PlannedRequest::Source(_))
            && !covered.contains(&query.label.as_deref())
    });
    if unknown { Vec::new() } else { names }
}

/// How long the tenant keeps its data, asked through the same places as a
/// search: the tenant's concurrency limit and pace (shared with every rule of
/// the process), `budget` and the cancellation. An answer the tenant could not
/// give, a 429 included, is `Err(())`: the caller treats the retention as
/// unknown and does not keep it, and the rule is measured all the same (the
/// executor treats its own retention request the same way). `Ok(None)` is a
/// tenant that cannot say.
///
/// # Errors
///
/// [`RetentionUnknown`] when the request was not sent (out of time,
/// cancelled) or failed.
// unproved(pending #5281)
pub async fn read_retention(
    backtester: &dyn Backtester,
    cx: TenantContext<'_>,
    now: Timestamp,
    budget: Option<Duration>,
    sources: &[String],
) -> Result<Option<Duration>, RetentionUnknown> {
    let sent = AtomicU32::new(0);
    let gate = Gate::new(&sent);
    let limiter = limiter_of(&cx.tenant.label, backtester.limits());
    let ctx = Ctx {
        backtester,
        cx,
        gate: &gate,
        limiter: &limiter,
        deadline: budget.map(deadline_after),
    };
    let job = Job::Retention { sources, now };
    // Only a historical job is ever named, and a read starts none.
    let (answered, _) = settled_run(backtester, ctx.dispatch(0, &job, true)).await;
    match answered {
        Ok(Answer::Retention(found)) => Ok(found),
        _ => Err(RetentionUnknown),
    }
}

/// The tenant's retention could not be read: it is unknown, not an error of the run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RetentionUnknown;

/// Whether the retention is asked of the tenant or was read already.
#[derive(Debug, Clone, Copy)]
pub(crate) enum Retention {
    /// Ask the tenant (request 0).
    Ask,
    /// Already read by the caller: `None` is a tenant that cannot say.
    Known(Option<Duration>),
}

/// `measured` with the jobs that may remain on a tenant reported.
fn with_leftovers(
    measured: Result<Measurement, ExecError>,
    left: &[String],
) -> Result<Measurement, ExecError> {
    if left.is_empty() {
        return measured;
    }
    match measured {
        Ok(mut measurement) => {
            if !measurement.notes.contains(&Note::JobMayRemain) {
                measurement.notes.push(Note::JobMayRemain);
            }
            Ok(measurement)
        }
        // A cancelled run reports nothing for the tenant, but its error still
        // names the job that may remain (`cause()` is `Cancelled`, which the
        // command reads as an interruption): an SDK call that was aborted
        // learns of it too.
        Err(error) if error.job_may_remain() => Err(error),
        Err(error) => Err(ExecError::JobMayRemain {
            error: Box::new(error),
            jobs: left.to_vec(),
        }),
    }
}

/// What [`execute`] runs: the effective window starts where the data does
/// (`input.now` less the tenant's retention). `scope` is the sources
/// the platform already resolved for this execution (the self-check's fallback
/// reuses its parent's), so that the read is made once.
// unproved(pending #5281)
#[expect(
    clippy::too_many_lines,
    reason = "one execution, in the order the spec's sections give"
)]
#[expect(
    clippy::too_many_arguments,
    reason = "the execution's inputs, which the fallback passes on as they are"
)]
pub(crate) async fn run(
    backtester: &dyn Backtester,
    cx: TenantContext<'_>,
    plan: &Plan,
    input: ExecInput<'_>,
    simulator: &Simulator<'_>,
    sent: &AtomicU32,
    known: Retention,
    scope: Option<&[String]>,
) -> Result<Measurement, ExecError> {
    let limits = backtester.limits();
    let key = cache_key(plan, &input, &cx.tenant.label, &limits);
    if let Some(mut kept) = input
        .cache
        .get(&key)
        .and_then(|kept| fit(kept, input.samples))
    {
        // Nothing was sent for it now.
        kept.queries_sent = 0;
        return Ok(kept);
    }

    let started = Instant::now();
    let gate = Gate::new(sent);
    let limiter = limiter_of(&cx.tenant.label, limits);
    let ctx = Ctx {
        backtester,
        cx,
        gate: &gate,
        limiter: &limiter,
        deadline: input.budget.map(deadline_after),
    };

    // Request 0 asks how long the tenant keeps its data (the block's own
    // word, or the tenant's, the shorter); it goes through the same places,
    // pace, deadline and cancellation as a search, and is not counted as one.
    // A retention the caller already read is request 0 answered, not sent.
    //
    // A replay first resolves the sources the block names (a data view's
    // indices): one request before every search, through the same places, and
    // a rule the platform cannot replay is `unsupported` with nothing searched.
    let mut resolved: Option<Vec<String>> = scope.map(<[String]>::to_vec);
    if resolved.is_none() && plan.kind != PlanKind::Native && !input.extracted.scope.is_empty() {
        let job = Job::Scope(&input.extracted.scope);
        match ctx.dispatch(0, &job, false).await {
            Ok(Answer::Scope(Ok(found))) => resolved = Some(found),
            Ok(Answer::Scope(Err(why))) => return Err(ExecError::Unsupported(why)),
            // Halted (cancelled, out of time, quota, the tenant down): the gate
            // says why, and each search finds it halted and is not sent.
            Err(Lost::NotSent) => {}
            // No answer in time: no search can go without its sources, so the
            // execution ends as a search that ran out of time does.
            Err(Lost::QueryTimeout) => gate.halt(0, Halt::TimedOut),
            // `lose` halts the tenant for the other failures of a scope read, so
            // these are not produced for it; if one ever is, no search is sent.
            Err(Lost::Unreadable | Lost::Dropped) => gate.halt(0, Halt::TimedOut),
            Ok(_) => {}
        }
    }
    let patched: Vec<PlannedRequest> = match &resolved {
        Some(scope) => plan
            .queries
            .iter()
            .map(|query| with_scope(&query.request, scope))
            .collect(),
        None => Vec::new(),
    };
    let sources = retention_sources(plan);
    let mut jobs: Vec<Job<'_>> = vec![Job::Retention {
        sources: &sources,
        now: input.now,
    }];
    if resolved.is_some() {
        jobs.extend(patched.iter().map(Job::of));
    } else {
        jobs.extend(plan.queries.iter().map(|query| Job::of(&query.request)));
    }
    let futures: Vec<BoxFuture<'_, Result<Answer, Lost>>> = jobs
        .iter()
        .enumerate()
        .map(|(index, job)| {
            if index == 0
                && let Retention::Known(known) = known
            {
                return Box::pin(async move { Ok(Answer::Retention(known)) }) as _;
            }
            let auxiliary = index == 0 || is_auxiliary(plan, &plan.queries[index - 1]);
            ctx.dispatch(index, job, auxiliary)
        })
        .collect();
    let mut answers = crate::runtime::all(futures).await.into_iter();
    if let Some(error) = gate.error() {
        // The tenant knows the credential and refuses the platform's own replay
        // for what it may do (Elastic's preview, `403`): the rule is replayed
        // instead where it has a replay, and `unsupported` where it has none
        // (spec 1.9). A credential it does not accept (`401`) is not this.
        if plan.kind == PlanKind::Native
            && matches!(
                &error,
                ExecError::Connector(ConnectorError::Forbidden { .. })
            )
        {
            let no_replay = |why: &str| {
                ExecError::NoReplay(ConnectorError::unsupported(
                    &cx.tenant.label.platform,
                    &cx.tenant.label.tenant,
                    format!(
                        "the tenant refused the platform's own replay for this credential, \
                         and the rule has no replay: {why}"
                    ),
                ))
            };
            // A rule the planner could not model without the platform's engine has
            // no fallback: `unsupported` with fixed words, never `unreachable`.
            let Some(replay) = &plan.fallback else {
                return Err(no_replay(
                    "its schedule, its query, or the filters and exclusions sent beside the \
                     query cannot be replayed",
                ));
            };
            let rest = ExecInput {
                budget: input
                    .budget
                    .map(|left| left.saturating_sub(started.elapsed())),
                ..input
            };
            return match Box::pin(run(
                backtester, cx, replay, rest, simulator, sent, known, None,
            ))
            .await
            {
                Err(ExecError::NoReplay(refusal)) => Err(no_replay(&refusal.to_string())),
                other => other,
            };
        }
        return Err(error);
    }
    let retention = match answers.next() {
        Some(Ok(Answer::Retention(found))) => shorter(input.extracted.retention, found),
        _ => input.extracted.retention,
    };
    let data_from = retention.and_then(|kept| input.now.checked_sub(kept).ok());

    let mut tally = Tally::default();
    // A retention that was asked for and not read (no permission, a partial or
    // lost answer, a tenant that cannot say) clips nothing, and a day before
    // the data begins counts as quiet: the report says so (specs/backtest.md 1.10).
    if retention.is_none() {
        tally.notes.insert(Note::RetentionUnknown);
    }
    let mut room = MAX_EXPANDED_ROWS;
    let (mut sets, mut natives, mut source) = (Vec::new(), Vec::new(), None::<u64>);
    let mut source_unknown = false;
    // The longest a query that stands for one run of the rule took. A query
    // over many runs at once is not one of these.
    let mut slowest_run = None::<Duration>;
    for (query, answer) in plan.queries.iter().zip(answers) {
        let answer = match answer {
            Ok(answer) => answer,
            Err(lost) => {
                // A source count that did not answer cannot say there was
                // data, or that there was none.
                if matches!(query.request, PlannedRequest::Source(_)) {
                    source_unknown = true;
                }
                match lost {
                    // A presence count that timed out says nothing about the
                    // alerts: its answer stays unknown, and the count is whole.
                    Lost::QueryTimeout if !matches!(query.request, PlannedRequest::Source(_)) => {
                        tally.lower.insert(LowerBound::TimedOut);
                    }
                    Lost::QueryTimeout => {}
                    // One answer that could not be read: what the rest says
                    // is a lower bound.
                    Lost::Unreadable if !matches!(query.request, PlannedRequest::Source(_)) => {
                        tally.lower.insert(LowerBound::Partial);
                    }
                    Lost::Unreadable | Lost::NotSent | Lost::Dropped => {}
                }
                continue;
            }
        };
        match (answer, &query.request) {
            (Answer::Rows(rows), PlannedRequest::Rows(request)) => {
                let held = rows.observations.len() as u64 >= limits.max_rows;
                tally.cut(held || rows.truncated, rows.partial);
                slowest_run = slowest_run.max(rows.run_time.filter(|_| query.run.is_some()));
                sets.push(RowSet {
                    run: query.run,
                    span: request.span,
                    rows: rows.observations,
                });
            }
            (Answer::Bins(bins), PlannedRequest::Bins(request)) => {
                let held = bins.bins.len() as u64 >= limits.max_rows;
                tally.cut(held || bins.truncated, bins.partial);
                slowest_run = slowest_run.max(bins.run_time.filter(|_| query.run.is_some()));
                let (rows, over) = expand(&bins, &mut room);
                tally.cut(over, false);
                sets.push(RowSet {
                    run: query.run,
                    span: request.span,
                    rows,
                });
            }
            (Answer::Source(counted), _) => {
                // A count that was cut or clipped and found nothing says
                // nothing: it must never read as "no events".
                if counted.partial && counted.events == 0 {
                    source_unknown = true;
                } else {
                    source = Some(source.unwrap_or(0).saturating_add(counted.events));
                }
            }
            (Answer::Native(alerts), PlannedRequest::Native(request)) => {
                slowest_run = slowest_run.max(alerts.slowest_run);
                natives.push((request.window, alerts));
            }
            _ => {}
        }
    }
    if gate.timed_out() {
        tally.lower.insert(LowerBound::TimedOut);
    }
    if gate.quota() {
        tally.lower.insert(LowerBound::QuotaExhausted);
    }
    // Events were found, so data is present; else a count that could not say
    // leaves it unsaid.
    if source == Some(0) && source_unknown {
        source = None;
    }
    tally.notes.extend(plan.notes.iter().copied());

    // A folded plan whose query did not answer has nothing to check.
    let wanted = plan
        .queries
        .iter()
        .filter(|query| {
            query.run.is_none()
                && matches!(
                    query.request,
                    PlannedRequest::Rows(_) | PlannedRequest::Bins(_)
                )
        })
        .count();
    let folded_ok = sets.iter().filter(|set| set.run.is_none()).count() == wanted;

    let lead = input.extracted.schedule.lookback() + input.extracted.schedule.delay();
    let env = Env {
        model: &input.extracted.model,
        window: input.window,
        data_from,
        planned: plan.retention.map(|_| plan.effective),
        lead,
        simulator,
        samples: input.samples,
    };
    let mut measured = if plan.kind == PlanKind::Native {
        native(&natives, &env, &mut tally)
    } else {
        replay(plan, sets, folded_ok, &env, &mut tally)?
    };
    if tally.mismatch
        && !gate.halted()
        && let Some(fallback) = &plan.fallback
    {
        // The folded count is not trusted: the rule is measured run by
        // run (sampled past the cost bound) in what is left of the budget.
        let rest = ExecInput {
            budget: input
                .budget
                .map(|left| left.saturating_sub(started.elapsed())),
            cache: &NoCache,
            ..input
        };
        match Box::pin(run(
            backtester,
            cx,
            fallback,
            rest,
            simulator,
            sent,
            known,
            resolved.as_deref(),
        ))
        .await
        {
            Ok(mut again) if !cut_short(&again) => {
                let mut notes: BTreeSet<Note> = again.notes.iter().copied().collect();
                notes.extend(plan.notes.iter().copied());
                notes.insert(Note::SelfCheckMismatch);
                again.notes = notes.into_iter().collect();
                again.queries_sent = sent.load(Ordering::SeqCst);
                again.source_events = source.or(again.source_events);
                again.slowest_run = again.slowest_run.max(slowest_run);
                if settled(&again) {
                    input.cache.put(key, &again);
                }
                return Ok(again);
            }
            // The fallback ran out of time or quota: the folded count stands,
            // as a lower bound, with what the fallback found.
            Ok(again) => {
                slowest_run = slowest_run.max(again.slowest_run);
                tally.lower.extend(again.lower_bound.iter().copied());
            }
            Err(ExecError::Cancelled) => return Err(ExecError::Cancelled),
            // The fallback failed: the folded count stands, as a lower bound.
            Err(_) => {
                tally.lower.insert(LowerBound::Partial);
            }
        }
    }
    if plan.kind == PlanKind::Estimate {
        tally.notes.insert(Note::Streaming);
    }
    if measured.window.from > input.window.from {
        tally.notes.insert(Note::Clipped);
    }

    measured.samples_asked = input.samples;
    // Grouped is what names an alert: the unit's own columns. A suppression's or
    // a deduplication's columns decide which alerts are raised, and name none.
    measured.grouped = !input.extracted.model.group_by.is_empty();
    measured.source_events = source;
    measured.slowest_run = slowest_run;
    measured.lower_bound = tally.lower.iter().copied().collect();
    measured.non_monotone = !input.extracted.model.cut_is_a_bound();
    measured.notes = tally.notes.iter().copied().collect();
    measured.queries_sent = sent.load(Ordering::SeqCst);
    measured.fidelity = Some(
        tally
            .fidelity
            .map_or(plan.fidelity, |worse| worse.max(plan.fidelity)),
    );
    measured.plan = Some(plan.kind);
    measured.schedule_summary = Some(
        input
            .extracted
            .schedule
            .summary(u32::try_from(tally.runs).unwrap_or(u32::MAX)),
    );

    if settled(&measured) {
        input.cache.put(key, &measured);
    }
    Ok(measured)
}

/// What a query sent beside the main ones may lose without the measurement
/// failing: the source count, and a run sent to check a folded replay.
fn is_auxiliary(plan: &Plan, query: &PlannedQuery) -> bool {
    matches!(query.request, PlannedRequest::Source(_))
        || (plan.kind == PlanKind::Folded && query.run.is_some())
}

/// Whether a result was cut short by time or quota.
fn cut_short(measured: &Measurement) -> bool {
    measured
        .lower_bound
        .iter()
        .any(|reason| matches!(reason, LowerBound::TimedOut | LowerBound::QuotaExhausted))
}

/// Whether a result is what the next run would see too: a result cut short
/// (out of time, out of quota, a partial answer, a preview that stopped
/// early) is not.
fn settled(measured: &Measurement) -> bool {
    !measured.lower_bound.iter().any(|reason| {
        matches!(
            reason,
            LowerBound::TimedOut
                | LowerBound::QuotaExhausted
                | LowerBound::Partial
                | LowerBound::Aborted
        )
    })
}

/// The version of what a cached measurement means: raise it when the executor
/// or the simulator changes what a key stands for.
const CACHE_SCHEMA: u32 = 3;

/// The key of the measurement of `plan`: everything that changes the answer,
/// not only the text sent: every request (spans, columns, bins, language, the
/// clock), the plan kind, phases and fallback, the schedule and retention, the
/// platform and tenant, the row cap, and the version of this build.
fn cache_key(plan: &Plan, input: &ExecInput<'_>, label: &TenantLabel, limits: &Limits) -> CacheKey {
    use opentide_compile::Json;
    // How far back the data starts is counted from *now*, so it differs
    // between two runs of one UTC day; whether it exceeds what the platform
    // keeps stays in the key, as the warning and the retention. Left in, no
    // run found an earlier one.
    let mut stable = plan.clone();
    stable.retention_needed = Duration::ZERO;
    for warning in &mut stable.warnings {
        if let super::plan::Warning::RetentionExceeded { needed, .. } = warning {
            *needed = Duration::ZERO;
        }
    }
    let compiled = Json::Array(vec![
        Json::Str(format!(
            "opentide-backtest/{CACHE_SCHEMA}/{}",
            env!("CARGO_PKG_VERSION")
        )),
        Json::Str(format!("{stable:?}")),
        Json::Str(format!("{:?}", input.extracted.schedule)),
        Json::Str(format!("{:?}", input.extracted.retention)),
        Json::Str(limits.max_rows.to_string()),
    ]);
    CacheKey::of(
        &compiled,
        &input.extracted.model,
        &format!("{}/{}", label.platform, label.tenant),
        input.window,
    )
}

/// What is kept of the answers while the measurement is built.
#[derive(Default)]
struct Tally {
    lower: BTreeSet<LowerBound>,
    notes: BTreeSet<Note>,
    /// Set when the fidelity is below the plan's (a failed self-check).
    fidelity: Option<Fidelity>,
    /// The runs of the phase the measurement is of (the whole population,
    /// for a sampled one).
    runs: u64,
    /// Whether the self-check disagreed.
    mismatch: bool,
}

impl Tally {
    fn cut(&mut self, truncated: bool, partial: bool) {
        if truncated {
            self.lower.insert(LowerBound::Truncated);
        }
        if partial {
            self.lower.insert(LowerBound::Partial);
        }
    }
}

/// What a replay reads of the run besides the rows.
struct Env<'a> {
    model: &'a AlertModel,
    window: &'a Window,
    /// Where the tenant's data begins, where known.
    data_from: Option<Timestamp>,
    /// The plan's window, when the plan was made with the tenant's retention:
    /// it starts at the first run that has its data (or where the data begins,
    /// for a plan with no runs) and holds only the runs of it, so every arm
    /// measures over it and nothing is clipped again by this clock.
    planned: Option<Window>,
    /// How far before a run's time its read span begins (lookback and delay).
    lead: Duration,
    simulator: &'a Simulator<'a>,
    /// How many grouping keys to keep (`--samples`).
    samples: u32,
}

/// The shorter of two retentions, where known.
fn shorter(a: Option<Duration>, b: Option<Duration>) -> Option<Duration> {
    match (a, b) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (a, b) => a.or(b),
    }
}

/// The rows one query answered, the span it read, and the run
/// `(phase, run)` it was sent for; `None` for a query over the whole span.
struct RowSet {
    run: Option<(usize, usize)>,
    span: TimeWindow,
    rows: Vec<Observation>,
}

/// The bins of a count query as the rows the simulator reads, and whether
/// the expansion was cut: `room` is what is left of [`MAX_EXPANDED_ROWS`]
/// for the whole execution.
fn expand(bins: &Bins, room: &mut u64) -> (Vec<Observation>, bool) {
    let mut observations = Vec::new();
    let mut cut = false;
    for bin in &bins.bins {
        let take = bin.count.min(*room);
        cut |= take < bin.count;
        *room -= take;
        for _ in 0..take {
            observations.push(Observation::new(bin.start).with_group(bin.group.clone()));
        }
    }
    (observations, cut)
}

/// The rows of several answers as one set, ordered by time. A row that the
/// spans of two answers both cover (a lookback longer than the interval) is
/// read by each: it counts as often as the answer that saw it most. A row
/// only one span covers is summed, so identical rows that two chunks each
/// returned once are two.
fn merge(sets: &[&RowSet]) -> Vec<Observation> {
    type Row = (Timestamp, Vec<String>, Option<String>, Option<String>);
    let covers = |span: &TimeWindow, at: Timestamp| span.start <= at && at < span.end;
    let mut accepted: BTreeMap<Row, usize> = BTreeMap::new();
    for (position, set) in sets.iter().enumerate() {
        let mut here: BTreeMap<Row, usize> = BTreeMap::new();
        for row in &set.rows {
            let key = (row.at, row.group.clone(), row.id.clone(), row.label.clone());
            *here.entry(key).or_default() += 1;
        }
        for (key, count) in here {
            let read_before = sets[..position]
                .iter()
                .any(|earlier| covers(&earlier.span, key.0));
            let seen = accepted.entry(key).or_default();
            if read_before {
                *seen = (*seen).max(count);
            } else {
                *seen += count;
            }
        }
    }
    accepted
        .into_iter()
        .flat_map(|((at, group, id, label), count)| {
            std::iter::repeat_n(
                Observation {
                    at,
                    group,
                    id,
                    label,
                },
                count,
            )
        })
        .collect()
}

/// A native plan: the vendor's alerts of every chunk, each kept to the window
/// the chunk was asked for, bucketed by UTC day.
fn native(answers: &[(TimeWindow, NativeAlerts)], env: &Env<'_>, tally: &mut Tally) -> Measurement {
    let effective = env
        .planned
        .unwrap_or_else(|| effective_start(env.window, env.data_from));
    let mut daily = vec![0u32; effective.days() as usize];
    let first_day = effective.from.as_second().div_euclid(86_400);
    let mut alerts = 0u64;
    for (asked, answer) in answers {
        tally.cut(answer.truncated, false);
        if answer.aborted {
            tally.lower.insert(LowerBound::Aborted);
        }
        if !answer.state_resets.is_empty() {
            tally.notes.insert(Note::StateReset);
        }
        for alert in &answer.alerts {
            if !effective.contains(alert.at) || alert.at < asked.start || alert.at >= asked.end {
                continue;
            }
            let day = alert.at.as_second().div_euclid(86_400) - first_day;
            if let Some(slot) = usize::try_from(day).ok().and_then(|day| daily.get_mut(day)) {
                *slot += 1;
                alerts += 1;
            }
        }
        // A vendor's own count of a UTC day: already kept to the span asked, so
        // only the window's days are read, and a day with none adds nothing.
        for counted in &answer.counted {
            let day = counted.day.as_second().div_euclid(86_400) - first_day;
            if let Some(slot) = usize::try_from(day).ok().and_then(|day| daily.get_mut(day)) {
                // a day holds a `u32`: the total is what the days kept
                let kept = slot.saturating_add(u32::try_from(counted.alerts).unwrap_or(u32::MAX));
                alerts += u64::from(kept - *slot);
                *slot = kept;
            }
        }
    }
    let mut measured = Measurement::empty(effective);
    measured.alerts = alerts;
    measured.daily = Daily::new(daily);
    measured
}

/// The window from where the data begins, when that is after `window.from`.
fn effective_start(window: &Window, data_from: Option<Timestamp>) -> Window {
    data_from.map_or(*window, |from| window.effective(from))
}

/// One anchor's measurement.
struct Candidate {
    measured: Measurement,
    sampled: bool,
    runs: u64,
}

/// Whether the extrapolated busiest day crosses a verified guardrail of a
/// day: its upper bound does.
fn guardrail_crossed(model: &AlertModel, interval: &SampleInterval) -> bool {
    model.guardrail.is_some_and(|guardrail| {
        guardrail.verified
            && guardrail.per == Duration::from_hours(24)
            && interval.daily_peak.high > f64::from(guardrail.outcomes)
    })
}

/// A replay: the simulator over the rows, an anchor at a time. The anchor
/// with the highest `daily_mean` is the measurement; the busiest day over
/// every anchor, and a guardrail crossed at any, are kept too (`--phases`).
fn replay(
    plan: &Plan,
    sets: Vec<RowSet>,
    folded_ok: bool,
    env: &Env<'_>,
    tally: &mut Tally,
) -> Result<Measurement, ExecError> {
    // Folded and estimated plans read the span once; the rows of a per-run
    // plan belong to the phase of the run they were sent for.
    let spanning: Vec<&RowSet> = sets.iter().filter(|set| set.run.is_none()).collect();
    let spanning_rows = merge(&spanning);

    let empty = vec![Phase {
        anchor: Duration::ZERO,
        runs: Vec::new(),
        population: 0,
        population_by_day: Vec::new(),
        folded_runs: Vec::new(),
    }];
    let phases = if plan.phases.is_empty() {
        &empty
    } else {
        &plan.phases
    };

    let mut candidates: Vec<Candidate> = Vec::new();
    for (index, phase) in phases.iter().enumerate() {
        candidates.push(phase_candidate(
            plan,
            index,
            phase,
            &sets,
            &spanning_rows,
            env,
        )?);
    }

    let mut best = 0;
    for (index, candidate) in candidates.iter().enumerate() {
        if candidate.measured.daily_mean() > candidates[best].measured.daily_mean() {
            best = index;
        }
    }
    let deactivate = candidates.iter().any(|c| c.measured.would_deactivate);
    let peak = candidates
        .iter()
        .filter_map(|c| c.measured.daily_peak_of_this_anchor())
        .fold(None::<Peak>, |kept, peak| match kept {
            Some(kept) if kept.alerts >= peak.alerts => Some(kept),
            _ => Some(peak),
        });
    let widest = candidates
        .iter()
        .filter_map(|c| c.measured.interval.map(|interval| interval.daily_peak))
        .fold(None::<Range>, |kept, range| {
            Some(kept.map_or(range, |kept| Range {
                low: kept.low.max(range.low),
                high: kept.high.max(range.high),
            }))
        });
    let chosen = candidates.swap_remove(best);
    let (mut measured, sampled) = (chosen.measured, chosen.sampled);
    tally.runs = chosen.runs;
    measured.would_deactivate = deactivate;
    if let (Some(interval), Some(widest)) = (measured.interval.as_mut(), widest) {
        interval.daily_peak = widest;
    }
    if peak != measured.daily_peak_of_this_anchor() {
        measured.phase_peak = peak;
    }
    if sampled {
        tally.notes.insert(Note::Sampled);
        tally.fidelity = Some(Fidelity::Estimated);
    }

    if plan.kind == PlanKind::Folded {
        let checks: Vec<&RowSet> = sets.iter().filter(|set| set.run.is_some()).collect();
        let cut = tally.lower.iter().any(|reason| {
            matches!(
                reason,
                LowerBound::Truncated
                    | LowerBound::Partial
                    | LowerBound::TimedOut
                    | LowerBound::QuotaExhausted
            )
        });
        // Rows cut short, or a folded query that was lost, differ for a
        // reason already reported: nothing to check.
        if folded_ok && !cut && self_check(plan, env, &spanning_rows, &checks)? {
            tally.notes.insert(Note::SelfCheckMismatch);
            tally.fidelity = Some(Fidelity::Estimated);
            tally.mismatch = true;
        }
    }
    Ok(measured)
}

/// One anchor's measurement: the simulator over its runs and rows, and the
/// extrapolation when its runs were sampled.
fn phase_candidate(
    plan: &Plan,
    index: usize,
    phase: &Phase,
    sets: &[RowSet],
    spanning_rows: &[Observation],
    env: &Env<'_>,
) -> Result<Candidate, ExecError> {
    let rows = if plan.kind == PlanKind::RunByRun {
        let ours: Vec<&RowSet> = sets
            .iter()
            .filter(|set| set.run.is_some_and(|(p, _)| p == index))
            .collect();
        merge(&ours)
    } else {
        spanning_rows.to_vec()
    };
    // A folded plan sends a few runs one by one (the self-check) and simulates
    // all of them over the folded rows: they are the phase's `folded_runs`.
    // Hand-built folded plans that hold the runs in `runs` keep working.
    let folded = plan.kind == PlanKind::Folded && !phase.folded_runs.is_empty();
    let held = if folded {
        &phase.folded_runs
    } else {
        &phase.runs
    };
    let runs: Vec<Run> = held
        .iter()
        .copied()
        .filter(|run| {
            env.planned.is_some() || env.data_from.is_none_or(|from| run.read_from >= from)
        })
        .collect();
    // Runs that were sampled stand for those that were not.
    // Only a plan that replays some of the runs extrapolates; a folded plan
    // simulates every run, whatever it sent one by one.
    let sampled = !folded && phase.population as usize > phase.runs.len();
    let effective = if let Some(planned) = env.planned {
        // The plan knew the retention: its window is the one, from its first
        // run, in every arm (never clipped again from `input.now`).
        planned
    } else if sampled {
        // The first run of the population with all its data, not the
        // first one sampled.
        let first = env
            .data_from
            .and_then(|from| from.checked_add(env.lead).ok());
        first.map_or(plan.effective, |first| plan.effective.effective(first))
    } else {
        match runs.first() {
            // Every run it was given has its data: the window the plan
            // covers, which is the requested one unless the planner knew the
            // retention and clipped it (`plan.effective`, the runs it holds
            // being those of it).
            Some(_) if runs.len() == held.len() => plan.effective,
            // The first runs read before the data begins: it starts at
            // the first run that has all of its own.
            Some(first) => env.window.effective(first.t),
            // No runs (streaming): from where the data begins.
            None if held.is_empty() => effective_start(env.window, env.data_from),
            // Runs, and none has its whole span in the data: nothing to
            // measure.
            None => env.window.effective(env.window.to),
        }
    };
    let simulated = (env.simulator)(env.model, &runs, &rows, &effective)?;
    let mut measured = Measurement::empty(effective);
    measured.alerts = simulated.daily.total();
    measured.daily = simulated.daily.clone();
    measured.would_deactivate = simulated.would_deactivate;
    // The noisiest grouping keys, tallied in bounded memory from the alerts
    // the simulator raised: the folded replay's too. A sampled replay saw
    // only some of the runs, so its keys would be the sample's, not the
    // tenant's: none, never a list that reads as complete.
    if env.samples != 0 && !sampled {
        measured.samples = keys::top(
            simulated.alerts.iter().map(|alert| alert.key.as_slice()),
            usize::try_from(env.samples).unwrap_or(usize::MAX),
        );
    }
    let mut total = runs.len() as u64;
    if sampled {
        let strata = strata(&runs, &simulated.alerts, &effective, env.window, phase);
        total = strata
            .iter()
            .map(|stratum| u64::from(stratum.population))
            .sum();
        let extrapolated = extrapolate(&strata);
        measured.alerts = extrapolated.daily.total();
        measured.daily = extrapolated.daily;
        measured.would_deactivate |= guardrail_crossed(env.model, &extrapolated.interval);
        measured.interval = Some(extrapolated.interval);
    }
    Ok(Candidate {
        measured,
        sampled,
        runs: total,
    })
}

/// The days of the sample of `runs` as strata: each day's runs before
/// sampling (`phase.population_by_day` from the window's first day, or, where
/// the plan does not give them, the population spread evenly over the days and
/// rounded up: an approximation that errs high), and the alerts each sampled
/// run raised. An alert is its run's when it falls at or after the run's time
/// and before the next sampled run's.
fn strata(
    runs: &[Run],
    alerts: &[opentide_compile::backtest::Alert],
    effective: &Window,
    window: &Window,
    phase: &Phase,
) -> Vec<Stratum> {
    let days = effective.days() as usize;
    let first_day = effective.from.as_second().div_euclid(86_400);
    let window_day = window.from.as_second().div_euclid(86_400);
    let offset = usize::try_from(first_day - window_day).unwrap_or(0);
    let each = u64::from(phase.population).div_ceil(u64::from(window.days().max(1)));
    let mut strata: Vec<Stratum> = (0..days)
        .map(|day| Stratum {
            population: if phase.population_by_day.is_empty() {
                u32::try_from(each).unwrap_or(u32::MAX)
            } else {
                phase
                    .population_by_day
                    .get(offset + day)
                    .copied()
                    .unwrap_or(0)
            },
            sampled: Vec::new(),
        })
        .collect();

    let mut counts = vec![0u32; runs.len()];
    for alert in alerts {
        let after = runs.partition_point(|run| run.t <= alert.at);
        if let Some(count) = after.checked_sub(1).and_then(|run| counts.get_mut(run)) {
            *count += 1;
        }
    }
    for (run, count) in runs.iter().zip(counts) {
        let day = usize::try_from(run.t.as_second().div_euclid(86_400) - first_day).ok();
        if let Some(stratum) = day.and_then(|day| strata.get_mut(day)) {
            stratum.sampled.push(count);
        }
    }
    strata
}

/// Whether a folded replay disagrees with the runs sent one by one: for each
/// run checked, the same simulator on the run alone, over the rows of the
/// folded query and over the rows of the run's own, must count the same days.
fn self_check(
    plan: &Plan,
    env: &Env<'_>,
    folded: &[Observation],
    checks: &[&RowSet],
) -> Result<bool, ExecError> {
    let mut mismatch = false;
    for check in checks.iter().take(SELF_CHECK_RUNS) {
        let Some(run) = check
            .run
            .and_then(|(p, r)| plan.phases.get(p).and_then(|phase| phase.runs.get(r)))
            .copied()
        else {
            continue;
        };
        let one = (env.simulator)(env.model, &[run], &check.rows, env.window)?;
        let in_span: Vec<Observation> = folded
            .iter()
            .filter(|row| run.read_from <= row.at && row.at < run.read_to)
            .cloned()
            .collect();
        let folded = (env.simulator)(env.model, &[run], &in_span, env.window)?;
        mismatch |= one.daily != folded.daily;
    }
    Ok(mismatch)
}

/// What one request answers.
enum Answer {
    Retention(Option<Duration>),
    Rows(Rows),
    Bins(Bins),
    Source(SourceEvents),
    Native(NativeAlerts),
    Scope(Result<Vec<String>, UnsupportedScope>),
}

/// A request to send.
enum Job<'a> {
    /// How long the tenant keeps the data of these sources.
    Retention {
        sources: &'a [String],
        now: Timestamp,
    },
    /// The sources the rule names, to resolve before any search.
    Scope(&'a [String]),
    Rows(&'a RowsRequest),
    Bins(&'a BinsRequest),
    Source(&'a SourceRequest),
    Native(&'a NativeRequest),
}

impl<'a> Job<'a> {
    fn of(request: &'a PlannedRequest) -> Self {
        match request {
            PlannedRequest::Rows(request) => Self::Rows(request),
            PlannedRequest::Bins(request) => Self::Bins(request),
            PlannedRequest::Source(request) => Self::Source(request),
            PlannedRequest::Native(request) => Self::Native(request),
        }
    }

    /// Whether it counts the sources the rule's block names, which
    /// `backtester` cannot.
    fn needs_scope(&self, backtester: &dyn Backtester) -> bool {
        matches!(self, Self::Source(request)
            if request.origin != SourceOrigin::Query && !backtester.counts_scope_source())
    }

    /// Whether it is a search, which `queries_sent` counts.
    fn counts(&self) -> bool {
        !matches!(self, Self::Retention { .. } | Self::Scope(_))
    }

    fn send(
        &self,
        backtester: &'a dyn Backtester,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<Answer, ConnectorError>> {
        match *self {
            Self::Retention { sources, now } => Box::pin(async move {
                backtester
                    .retention(cx, now, sources)
                    .await
                    .map(Answer::Retention)
            }),
            Self::Scope(scope) => {
                Box::pin(async move { backtester.scope(cx, scope).await.map(Answer::Scope) })
            }
            Self::Rows(request) => {
                Box::pin(async move { backtester.rows(cx, request).await.map(Answer::Rows) })
            }
            Self::Bins(request) => {
                Box::pin(async move { backtester.bins(cx, request).await.map(Answer::Bins) })
            }
            Self::Source(request) => Box::pin(async move {
                backtester
                    .source_events(cx, request)
                    .await
                    .map(Answer::Source)
            }),
            Self::Native(request) => {
                Box::pin(async move { backtester.native(cx, request).await.map(Answer::Native) })
            }
        }
    }
}

/// `request` with its sources `scope`: what a replay searches.
fn with_scope(request: &PlannedRequest, scope: &[String]) -> PlannedRequest {
    let mut request = request.clone();
    match &mut request {
        PlannedRequest::Rows(rows) => rows.scope = scope.to_vec(),
        PlannedRequest::Bins(bins) => bins.scope = scope.to_vec(),
        PlannedRequest::Source(source) => source.scope = scope.to_vec(),
        PlannedRequest::Native(_) => {}
    }
    request
}

/// Why a request has no answer to read.
enum Lost {
    /// It was not sent (the execution halted, or ran out of time before it
    /// could go) or was cut off in flight; the gate says why.
    NotSent,
    /// The query outlived the tenant's timeout: the others may still answer.
    QueryTimeout,
    /// The answer could not be read: the others may still answer.
    Unreadable,
    /// An auxiliary query (the source count, a self-check run) was refused:
    /// the measurement goes on without it.
    Dropped,
}

/// Why an execution stopped sending.
enum Halt {
    /// The tenant failed.
    Down(ConnectorError),
    /// The tenant refused a query.
    Rejected(ConnectorError),
    /// The backtester has no replay of the rule.
    NoReplay(ConnectorError),
    /// The run was cancelled.
    Cancelled,
    /// The quota is spent.
    Quota,
    /// The budget ran out.
    TimedOut,
}

/// What stops every request still to be sent, and how many were sent.
struct Gate<'a> {
    /// Each halt, with the position in the plan of the request that caused it
    /// (0 is the retention request, then the plan's queries in order).
    halt: Mutex<Vec<(usize, Halt)>>,
    /// How many searches were sent in all: by this execution, and by the one
    /// that ran before it or runs after it for the same rule (the fallback).
    sent: &'a AtomicU32,
}

impl<'a> Gate<'a> {
    fn new(sent: &'a AtomicU32) -> Self {
        Self {
            halt: Mutex::new(Vec::new()),
            sent,
        }
    }

    fn halts(&self) -> std::sync::MutexGuard<'_, Vec<(usize, Halt)>> {
        self.halt
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    fn halt(&self, index: usize, why: Halt) {
        self.halts().push((index, why));
    }

    fn halted(&self) -> bool {
        !self.halts().is_empty()
    }

    fn timed_out(&self) -> bool {
        self.halts()
            .iter()
            .any(|(_, halt)| matches!(halt, Halt::TimedOut))
    }

    fn quota(&self) -> bool {
        self.halts()
            .iter()
            .any(|(_, halt)| matches!(halt, Halt::Quota))
    }

    /// The failure that ends the execution: the tenant's, a rejection or a
    /// cancellation. Of several, the one of the earliest request in the plan,
    /// so the class does not depend on which answer arrived first.
    fn error(&self) -> Option<ExecError> {
        let mut halts = self.halts();
        let at = halts
            .iter()
            .enumerate()
            .filter(|(_, (_, halt))| {
                matches!(
                    halt,
                    Halt::Down(_) | Halt::Rejected(_) | Halt::NoReplay(_) | Halt::Cancelled
                )
            })
            .min_by_key(|(_, (index, _))| *index)
            .map(|(at, _)| at)?;
        Some(match halts.swap_remove(at).1 {
            Halt::Down(error) => ExecError::Connector(error),
            Halt::Rejected(error) => ExecError::Rejected(error),
            Halt::NoReplay(error) => ExecError::NoReplay(error),
            _ => ExecError::Cancelled,
        })
    }
}

/// What every request of an execution shares.
struct Ctx<'a> {
    backtester: &'a dyn Backtester,
    cx: TenantContext<'a>,
    gate: &'a Gate<'a>,
    limiter: &'a Limiter,
    deadline: Option<Instant>,
}

/// Waits for `deadline`; never, when there is none.
async fn until(deadline: Option<Instant>) {
    match deadline {
        Some(at) => tokio::time::sleep_until(at).await,
        None => std::future::pending().await,
    }
}

impl<'a> Ctx<'a> {
    /// Sends `job`, the request at position `index`, when the tenant's
    /// concurrency and pace allow, unless the execution has halted by then.
    /// `auxiliary` marks a request whose refusal does not end the execution.
    ///
    /// Every request of a plan is one future polled together by
    /// [`crate::runtime::all`], which polls each pending one on every wake:
    /// quadratic in the plan's queries, which `max_queries_per_rule` bounds.
    fn dispatch(
        &'a self,
        index: usize,
        job: &'a Job<'a>,
        auxiliary: bool,
    ) -> BoxFuture<'a, Result<Answer, Lost>> {
        Box::pin(async move {
            let cancel = self.cx.cancel;
            // A count of the sources a rule's block names, for a backtester
            // that reads no scope: not sent, and the presence stays unknown.
            if job.needs_scope(self.backtester) {
                return Err(Lost::Dropped);
            }
            if self.gate.halted() {
                return Err(Lost::NotSent);
            }
            // One of the tenant's places, in the order the requests were made.
            let permit = tokio::select! {
                biased;
                () = cancel.cancelled() => {
                    self.gate.halt(index, Halt::Cancelled);
                    return Err(Lost::NotSent);
                }
                () = until(self.deadline) => {
                    self.gate.halt(index, Halt::TimedOut);
                    return Err(Lost::NotSent);
                }
                permit = self.limiter.permits.acquire() => permit,
            };
            let Ok(_permit) = permit else {
                return Err(Lost::NotSent);
            };
            if self.gate.halted() {
                return Err(Lost::NotSent);
            }
            if let Some(pacer) = &self.limiter.pacer {
                tokio::select! {
                    biased;
                    () = until(self.deadline) => {
                        self.gate.halt(index, Halt::TimedOut);
                        return Err(Lost::NotSent);
                    }
                    waited = pacer.wait(0, cancel) => {
                        if waited.is_err() {
                            self.gate.halt(index, Halt::Cancelled);
                            return Err(Lost::NotSent);
                        }
                    }
                }
                if self.gate.halted() {
                    return Err(Lost::NotSent);
                }
            }
            if job.counts() {
                self.gate.sent.fetch_add(1, Ordering::SeqCst);
            }
            let answered = tokio::select! {
                biased;
                () = cancel.cancelled() => Err(ConnectorError::Cancelled),
                () = until(self.deadline) => {
                    self.gate.halt(index, Halt::TimedOut);
                    return Err(Lost::NotSent);
                }
                answered = job.send(self.backtester, self.cx) => answered,
            };
            match answered {
                Ok(answer) => Ok(answer),
                Err(error) => Err(self.lose(index, error, auxiliary, matches!(job, Job::Scope(_)))),
            }
        })
    }

    /// Records what a failed request means for the rest. A `scope` read is
    /// every search's sources, so an answer of it that is not a timeout or a
    /// rate limit (a server error, an answer that cannot be read) is not one
    /// query's: it halts the tenant with the error, and nothing is searched.
    fn lose(&self, index: usize, error: ConnectorError, auxiliary: bool, scope: bool) -> Lost {
        match error {
            ConnectorError::Cancelled => self.gate.halt(index, Halt::Cancelled),
            ConnectorError::Refused { .. } | ConnectorError::Unsupported { .. } if auxiliary => {
                return Lost::Dropped;
            }
            // A privilege the credential lacks for the retention or a source
            // count is nothing the rule's plan depends on: the retention is
            // unknown (`retention_unknown`) and the rule is still measured. Only
            // the platform's own replay, which is no auxiliary request, falls
            // back on it (`run`, spec 1.9).
            ConnectorError::Forbidden { .. } if auxiliary => return Lost::Dropped,
            ConnectorError::Unsupported { .. } => self.gate.halt(index, Halt::NoReplay(error)),
            ConnectorError::Refused { .. } => self.gate.halt(index, Halt::Rejected(error)),
            ConnectorError::Inconclusive { status: 429, .. } => {
                self.gate.halt(index, Halt::Quota);
            }
            // A request that timed out, or that a gateway answered for, is
            // that query's, not the tenant's.
            ConnectorError::Inconclusive {
                status: 408 | 502 | 503 | 504,
                ..
            }
            | ConnectorError::Timeout { .. }
            | ConnectorError::QueryTimedOut { .. }
            | ConnectorError::Gateway { .. } => return Lost::QueryTimeout,
            // Another server error, or an answer that says its count may be
            // incomplete (Elastic's preview with warnings, status 200): that
            // query's lower bound, and the others go on.
            other @ (ConnectorError::Inconclusive { .. } | ConnectorError::Answer { .. })
                if scope =>
            {
                self.gate.halt(index, Halt::Down(other));
            }
            ConnectorError::Inconclusive { .. } | ConnectorError::Answer { .. } => {
                return Lost::Unreadable;
            }
            other => self.gate.halt(index, Halt::Down(other)),
        }
        Lost::NotSent
    }
}

/// A tenant's places and pace, shared by every execution of the process on
/// it: rules run side by side, the tenant's capacity is one.
struct Limiter {
    permits: Semaphore,
    pacer: Option<Pacer>,
}

type LimiterKey = (TenantLabel, u32, Option<u32>);

/// The limiter of the tenant `label` under `limits`.
fn limiter_of(label: &TenantLabel, limits: Limits) -> Arc<Limiter> {
    static LIMITERS: OnceLock<Mutex<HashMap<LimiterKey, Arc<Limiter>>>> = OnceLock::new();
    let key = (label.clone(), limits.concurrency, limits.per_minute);
    let mut all = LIMITERS
        .get_or_init(Mutex::default)
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    Arc::clone(all.entry(key).or_insert_with(|| {
        Arc::new(Limiter {
            permits: Semaphore::new(limits.concurrency.max(1) as usize),
            pacer: limits.per_minute.map(|per| {
                Pacer::new(
                    usize::try_from(per.max(1)).unwrap_or(usize::MAX),
                    Duration::from_mins(1),
                )
            }),
        })
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_error_says_which_part_failed() {
        assert_eq!(
            ExecError::from(NotModelled::new("backtest::execute")).to_string(),
            "backtest::execute is not modelled yet (backtest epic #3632)"
        );
    }

    fn at(text: &str) -> Timestamp {
        text.parse().unwrap()
    }

    fn row(text: &str) -> Observation {
        Observation::new(at(text))
    }

    fn set(from: &str, to: &str, rows: &[Observation]) -> RowSet {
        RowSet {
            run: None,
            span: TimeWindow {
                start: at(from),
                end: at(to),
            },
            rows: rows.to_vec(),
        }
    }

    /// A row both queries' spans cover is read by each, and counts once; two
    /// equal rows one query returned count twice.
    #[test]
    fn overlapping_queries_do_not_count_a_row_twice() {
        let a = set(
            "2026-12-01T09:00:00Z",
            "2026-12-01T12:00:00Z",
            &[row("2026-12-01T10:00:00Z"), row("2026-12-01T11:00:00Z")],
        );
        let b = set(
            "2026-12-01T11:00:00Z",
            "2026-12-01T13:00:00Z",
            &[row("2026-12-01T11:00:00Z"), row("2026-12-01T12:00:00Z")],
        );
        let merged = merge(&[&a, &b]);
        assert_eq!(
            merged
                .iter()
                .map(|row| row.at.to_string())
                .collect::<Vec<_>>(),
            [
                "2026-12-01T10:00:00Z",
                "2026-12-01T11:00:00Z",
                "2026-12-01T12:00:00Z"
            ]
        );
        let twice = set(
            "2026-12-01T09:00:00Z",
            "2026-12-01T12:00:00Z",
            &[row("2026-12-01T10:00:00Z"), row("2026-12-01T10:00:00Z")],
        );
        let once = set(
            "2026-12-01T09:00:00Z",
            "2026-12-01T12:00:00Z",
            &[row("2026-12-01T10:00:00Z")],
        );
        assert_eq!(merge(&[&twice, &once]).len(), 2);
    }

    /// Chunks whose spans do not meet sum: identical rows (the same second,
    /// no id) that each returned once are two, and a row no earlier span
    /// covers is never taken for a re-read.
    #[test]
    fn rows_of_disjoint_chunks_are_summed() {
        let a = set(
            "2026-12-01T00:00:00Z",
            "2026-12-02T00:00:00Z",
            &[row("2026-12-01T10:00:00Z"), row("2026-12-01T10:00:00Z")],
        );
        let b = set(
            "2026-12-02T00:00:00Z",
            "2026-12-03T00:00:00Z",
            &[row("2026-12-02T10:00:00Z"), row("2026-12-02T10:00:00Z")],
        );
        assert_eq!(merge(&[&a, &b]).len(), 4);
        // One more at the same second, asked of a chunk that does not cover it.
        let stray = set(
            "2026-12-02T00:00:00Z",
            "2026-12-03T00:00:00Z",
            &[row("2026-12-05T10:00:00Z")],
        );
        let later = set(
            "2026-12-02T00:00:00Z",
            "2026-12-03T00:00:00Z",
            &[row("2026-12-05T10:00:00Z")],
        );
        assert_eq!(merge(&[&stray, &later]).len(), 2);
    }

    #[test]
    fn a_count_query_expands_to_its_rows_and_is_cut_at_the_limit() {
        let bins = Bins {
            bins: vec![
                super::super::Bin {
                    start: at("2026-12-01T10:00:00Z"),
                    count: 3,
                    group: vec!["h".into()],
                },
                super::super::Bin {
                    start: at("2026-12-01T10:05:00Z"),
                    count: 0,
                    group: Vec::new(),
                },
            ],
            ..Bins::default()
        };
        let mut room = MAX_EXPANDED_ROWS;
        let (rows, cut) = expand(&bins, &mut room);
        assert_eq!(rows.len(), 3);
        assert_eq!(room, MAX_EXPANDED_ROWS - 3);
        assert_eq!(rows[2].group, ["h"]);
        assert!(!cut);
        let huge = Bins {
            bins: vec![super::super::Bin {
                start: at("2026-12-01T10:00:00Z"),
                count: MAX_EXPANDED_ROWS,
                group: Vec::new(),
            }],
            ..Bins::default()
        };
        let (rows, cut) = expand(&huge, &mut MAX_EXPANDED_ROWS.clone());
        assert_eq!((rows.len() as u64, cut), (MAX_EXPANDED_ROWS, false));
        let over = Bins {
            bins: vec![
                huge.bins[0].clone(),
                super::super::Bin {
                    start: at("2026-12-01T10:05:00Z"),
                    count: 1,
                    group: Vec::new(),
                },
            ],
            ..Bins::default()
        };
        let (rows, cut) = expand(&over, &mut MAX_EXPANDED_ROWS.clone());
        assert_eq!(rows.len() as u64, MAX_EXPANDED_ROWS);
        assert!(cut);
    }

    #[test]
    fn the_shorter_retention_wins_and_a_known_one_beats_none() {
        let (day, week) = (
            Some(Duration::from_hours(24)),
            Some(Duration::from_hours(168)),
        );
        assert_eq!(shorter(day, week), day);
        assert_eq!(shorter(week, day), day);
        assert_eq!(shorter(None, week), week);
        assert_eq!(shorter(day, None), day);
        assert_eq!(shorter(None, None), None);
    }

    /// A backtester that notes the run each `settle` is in.
    struct Notes(Mutex<Vec<u64>>);

    impl Backtester for Notes {
        fn limits(&self) -> Limits {
            Limits {
                max_span: Duration::from_hours(24),
                max_rows: 1000,
                native_chunk: None,
                concurrency: 1,
                per_minute: None,
                request_timeout: Duration::from_secs(60),
            }
        }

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
            _cx: TenantContext<'a>,
            _request: &'a RowsRequest,
        ) -> BoxFuture<'a, Result<Rows, ConnectorError>> {
            Box::pin(async { Ok(Rows::default()) })
        }

        fn bins<'a>(
            &'a self,
            _cx: TenantContext<'a>,
            _request: &'a BinsRequest,
        ) -> BoxFuture<'a, Result<Bins, ConnectorError>> {
            Box::pin(async { Ok(Bins::default()) })
        }

        fn source_events<'a>(
            &'a self,
            _cx: TenantContext<'a>,
            _request: &'a SourceRequest,
        ) -> BoxFuture<'a, Result<SourceEvents, ConnectorError>> {
            Box::pin(async {
                Ok(SourceEvents {
                    events: 0,
                    partial: false,
                })
            })
        }

        fn native<'a>(
            &'a self,
            _cx: TenantContext<'a>,
            _request: &'a NativeRequest,
        ) -> BoxFuture<'a, Result<NativeAlerts, ConnectorError>> {
            Box::pin(async { Ok(NativeAlerts::default()) })
        }

        fn settle(&self) -> BoxFuture<'_, Vec<String>> {
            Box::pin(async {
                self.0
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .push(super::super::run_id());
                Vec::new()
            })
        }
    }

    /// Every execution is a run of its own, and none is the id that means
    /// "outside any run" (0): the first of a process included.
    #[test]
    fn each_execution_settles_in_a_run_of_its_own_that_is_never_zero() {
        use crate::{Environment, HttpClient, Tenant};
        use opentide_compile::backtest::{
            AlertModel, Clock, Extracted, Fidelity, PlanKind, Schedule, Window,
        };
        let env = Environment::from_pairs(Vec::<(String, String)>::new());
        let tenant = Tenant::from_setup(
            "sentinel",
            "run-ids",
            &opentide_core::json::Object::new(),
            &env,
            crate::credentials::Mode::Counting,
            &crate::HttpSettings::default(),
        )
        .unwrap();
        let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
        let cancel = tokio_util::sync::CancellationToken::new();
        let window = Window::ending_before("2026-12-04T01:00:00Z".parse().unwrap(), 2);
        let extracted = Extracted {
            schedule: Schedule::Streaming {
                delay: Duration::ZERO,
                clock: Clock::Event,
            },
            model: AlertModel::default(),
            retention: None,
            source_note: None,
            unverified: Vec::new(),
            not_counted: None,
            append_search: None,
            scope: Vec::new(),
            reads_tenant_default: false,
        };
        let plan = Plan {
            kind: PlanKind::Folded,
            fidelity: Fidelity::Replayed,
            phases: vec![Phase {
                anchor: Duration::ZERO,
                runs: Vec::new(),
                population: 0,
                population_by_day: Vec::new(),
                folded_runs: Vec::new(),
            }],
            queries: Vec::new(),
            required: TimeWindow {
                start: window.from,
                end: window.to,
            },
            notes: Vec::new(),
            fallback: None,
            runs: 0,
            effective: window,
            retention_needed: Duration::ZERO,
            retention: None,
            chunks: Vec::new(),
            sample: None,
            self_check: Vec::new(),
            incomplete: false,
            warnings: Vec::new(),
        };
        let backtester = Notes(Mutex::new(Vec::new()));
        let runtime = tokio::runtime::Builder::new_current_thread()
            .enable_time()
            .build()
            .unwrap();
        for _ in 0..2 {
            let input = ExecInput {
                extracted: &extracted,
                window: &window,
                now: Timestamp::now(),
                budget: None,
                cache: &NoCache,
                samples: 0,
            };
            let cx = TenantContext {
                tenant: &tenant,
                http: &http,
                cancel: &cancel,
            };
            let _ = runtime.block_on(execute_naming(&backtester, cx, &plan, input));
        }
        let seen = backtester.0.lock().unwrap().clone();
        assert_eq!(seen.len(), 2);
        assert!(seen.iter().all(|id| *id != 0), "{seen:?}");
        assert!(seen[0] < seen[1], "{seen:?}");
    }

    #[test]
    fn a_guardrail_is_crossed_only_above_its_outcomes_and_only_when_verified_per_day() {
        use opentide_compile::backtest::alert_model::Guardrail;
        let peak = |high: f64| SampleInterval {
            daily_mean: Range { low: 0.0, high },
            daily_peak: Range { low: 0.0, high },
        };
        let model = |outcomes, per, verified| AlertModel {
            guardrail: Some(Guardrail {
                outcomes,
                per,
                verified,
            }),
            ..AlertModel::default()
        };
        let day = Duration::from_hours(24);
        assert!(!guardrail_crossed(&model(150, day, true), &peak(150.0)));
        assert!(guardrail_crossed(&model(150, day, true), &peak(151.0)));
        assert!(!guardrail_crossed(&model(150, day, false), &peak(900.0)));
        assert!(!guardrail_crossed(
            &model(150, Duration::from_hours(1), true),
            &peak(900.0)
        ));
        assert!(!guardrail_crossed(&AlertModel::default(), &peak(900.0)));
    }
}
