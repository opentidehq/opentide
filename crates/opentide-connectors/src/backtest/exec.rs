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
//! sent) and `quota_exhausted` (the tenant answered 429 after the retries).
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
use opentide_compile::backtest::sample::{Stratum, extrapolate};
use opentide_compile::backtest::simulate::simulate;
use opentide_compile::backtest::{
    AlertModel, Daily, Extracted, Fidelity, LowerBound, Measurement, NotModelled, Note,
    Observation, PlanKind, Run, SimError, Simulated, Window,
};
use tokio::sync::Semaphore;
use tokio::time::Instant;

use super::cache::{Cache, CacheKey, NoCache};
use super::plan::{Plan, PlannedRequest};
use super::{
    Backtester, Bins, BinsRequest, Limits, NativeAlerts, NativeRequest, Rows, RowsRequest,
    SourceEvents, SourceRequest,
};
use crate::TenantLabel;
use crate::connector::{BoxFuture, TenantContext};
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
#[derive(Debug, thiserror::Error)]
pub enum ExecError {
    /// A part the executor needs is not filled in yet.
    #[error(transparent)]
    NotModelled(#[from] NotModelled),
    /// The tenant failed: the result is `unreachable`.
    #[error(transparent)]
    Connector(#[from] ConnectorError),
    /// The tenant refused a query: the result is `unsupported`, with the
    /// reason `query_rejected`.
    #[error("the tenant rejected the query: {0}")]
    Rejected(ConnectorError),
    /// The simulator could not answer.
    #[error(transparent)]
    Simulator(#[from] SimError),
    /// The run was cancelled (Ctrl-C): nothing is reported for the tenant.
    #[error("interrupted")]
    Cancelled,
}

impl ExecError {
    /// The class a result reports as its `reason`: a fixed word, never the
    /// vendor's text, a URL or a variable's value.
    pub fn reason(&self) -> &'static str {
        match self {
            Self::NotModelled(_) => "not_modelled",
            Self::Rejected(_) => "query_rejected",
            Self::Simulator(_) => "simulator",
            Self::Cancelled => "interrupted",
            Self::Connector(error) => match error {
                ConnectorError::MissingCredential { .. }
                | ConnectorError::Authentication { .. }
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
    /// What is left of `[backtest] timeout` for this execution: what has not
    /// finished when it runs out is `incomplete` with `timed_out`. `None` is
    /// no bound.
    pub budget: Option<Duration>,
    /// Where measurements are kept and looked up.
    pub cache: &'a dyn Cache,
}

/// `base` with the read timeout at least `limits.request_timeout`: the
/// settings a tenant's backtest transport is built with
/// ([`backtest_connection`](crate::backtest_connection)). The transport
/// applies the settings' timeout as the client's read timeout, which a
/// request's own timeout cannot lengthen, so a request that the platform
/// allows to wait long (Sentinel's ten minutes) would otherwise be cut.
pub fn http_settings(limits: &Limits, base: &crate::HttpSettings) -> crate::HttpSettings {
    let mut settings = base.clone();
    settings.timeout = settings.timeout.max(limits.request_timeout);
    settings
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
    Box::pin(run(
        backtester,
        cx,
        plan,
        input,
        simulator,
        Timestamp::now(),
    ))
}

/// What [`execute`] runs, with `now` given: the effective window starts where
/// the data does (`now` less the tenant's retention).
#[expect(
    clippy::too_many_lines,
    reason = "one execution, in the order the spec's sections give"
)]
pub(crate) async fn run(
    backtester: &dyn Backtester,
    cx: TenantContext<'_>,
    plan: &Plan,
    input: ExecInput<'_>,
    simulator: &Simulator<'_>,
    now: Timestamp,
) -> Result<Measurement, ExecError> {
    let key = CacheKey::of(
        &compiled_text(plan),
        &input.extracted.model,
        &cx.tenant.label.tenant,
        input.window,
    );
    if let Some(mut kept) = input.cache.get(&key) {
        // Nothing was sent for it now.
        kept.queries_sent = 0;
        return Ok(kept);
    }

    let started = Instant::now();
    let limits = backtester.limits();
    let gate = Gate::default();
    let limiter = limiter_of(&cx.tenant.label, limits);
    let ctx = Ctx {
        backtester,
        cx,
        gate: &gate,
        limiter: &limiter,
        deadline: input.budget.map(deadline_after),
    };

    // How long the tenant keeps its data: the block's own word, or the
    // tenant's, the shorter. Not a search: no query is counted for it.
    let retention = match backtester.retention(cx).await {
        Ok(found) => shorter(input.extracted.retention, found),
        Err(error) => return Err(exec_error(error)),
    };
    let data_from = retention.and_then(|kept| now.checked_sub(kept).ok());

    let jobs: Vec<Job<'_>> = plan
        .queries
        .iter()
        .map(|query| Job::of(&query.request))
        .collect();
    let futures: Vec<BoxFuture<'_, Result<Answer, Lost>>> =
        jobs.iter().map(|job| ctx.dispatch(job)).collect();
    let answers = crate::runtime::all(futures).await;
    if let Some(error) = gate.error() {
        return Err(error);
    }

    let mut tally = Tally::default();
    let (mut sets, mut natives, mut source) = (Vec::new(), Vec::new(), None::<u64>);
    for (query, answer) in plan.queries.iter().zip(answers) {
        let answer = match answer {
            Ok(answer) => answer,
            Err(Lost::QueryTimeout) => {
                tally.lower.insert(LowerBound::TimedOut);
                continue;
            }
            Err(Lost::NotSent) => continue,
        };
        match answer {
            Answer::Rows(rows) => {
                let held = rows.observations.len() as u64 >= limits.max_rows;
                tally.cut(held || rows.truncated, rows.partial);
                sets.push((query.run, rows.observations));
            }
            Answer::Bins(bins) => {
                let held = bins.bins.len() as u64 >= limits.max_rows;
                tally.cut(held || bins.truncated, bins.partial);
                let (observations, over) = expand(&bins);
                tally.cut(over, false);
                sets.push((query.run, observations));
            }
            Answer::Source(counted) => {
                source = Some(source.unwrap_or(0).saturating_add(counted.events));
            }
            Answer::Native(alerts) => natives.push(alerts),
        }
    }
    if gate.timed_out() {
        tally.lower.insert(LowerBound::TimedOut);
    }
    if gate.quota() {
        tally.lower.insert(LowerBound::QuotaExhausted);
    }
    tally.notes.extend(plan.notes.iter().copied());

    let model = &input.extracted.model;
    let mut measured = if plan.kind == PlanKind::Native {
        native(&natives, input.window, data_from, &mut tally)
    } else {
        replay(
            plan,
            model,
            sets,
            input.window,
            data_from,
            simulator,
            &mut tally,
        )?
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
        let mut again = Box::pin(run(backtester, cx, fallback, rest, simulator, now)).await?;
        let mut notes: BTreeSet<Note> = again.notes.iter().copied().collect();
        notes.extend(plan.notes.iter().copied());
        notes.insert(Note::SelfCheckMismatch);
        again.notes = notes.into_iter().collect();
        again.queries_sent = again.queries_sent.saturating_add(gate.sent());
        again.source_events = source.or(again.source_events);
        if settled(&again) {
            input.cache.put(key, &again);
        }
        return Ok(again);
    }
    if plan.kind == PlanKind::Estimate {
        tally.notes.insert(Note::Streaming);
    }
    if measured.window.from > input.window.from {
        tally.notes.insert(Note::Clipped);
    }

    measured.source_events = source;
    measured.lower_bound = tally.lower.iter().copied().collect();
    measured.notes = tally.notes.iter().copied().collect();
    measured.queries_sent = gate.sent();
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

/// Whether a result is what the next run would see too: a result cut short
/// (out of time, out of quota, a partial answer) is not.
fn settled(measured: &Measurement) -> bool {
    !measured.lower_bound.iter().any(|reason| {
        matches!(
            reason,
            LowerBound::TimedOut | LowerBound::QuotaExhausted | LowerBound::Partial
        )
    })
}

/// What is kept of the answers while the measurement is built.
#[derive(Default)]
struct Tally {
    lower: BTreeSet<LowerBound>,
    notes: BTreeSet<Note>,
    /// Set when the fidelity is below the plan's (a failed self-check).
    fidelity: Option<Fidelity>,
    /// The runs of the phase the measurement is of.
    runs: usize,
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

/// The shorter of two retentions, where known.
fn shorter(a: Option<Duration>, b: Option<Duration>) -> Option<Duration> {
    match (a, b) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (a, b) => a.or(b),
    }
}

/// The text the cache key is made of: every query as sent, with its label,
/// or the compiled rule of a native plan.
fn compiled_text(plan: &Plan) -> opentide_compile::Json {
    use opentide_compile::Json;
    let texts = plan.queries.iter().map(|query| {
        let (kind, text) = match &query.request {
            PlannedRequest::Rows(request) => ("rows", Json::Str(request.text.clone())),
            PlannedRequest::Bins(request) => ("bins", Json::Str(request.text.clone())),
            PlannedRequest::Source(request) => {
                ("source", Json::Str(request.filter.count_query.clone()))
            }
            PlannedRequest::Native(request) => ("native", request.compiled.clone()),
        };
        Json::Array(vec![
            Json::Str(kind.into()),
            Json::Str(query.label.clone().unwrap_or_default()),
            text,
        ])
    });
    Json::Array(texts.collect())
}

/// The bins of a count query as the rows the simulator reads, and whether
/// the expansion was cut at [`MAX_EXPANDED_ROWS`].
fn expand(bins: &Bins) -> (Vec<Observation>, bool) {
    let mut observations = Vec::new();
    let mut cut = false;
    for bin in &bins.bins {
        let room = MAX_EXPANDED_ROWS - observations.len() as u64;
        let take = bin.count.min(room);
        cut |= take < bin.count;
        for _ in 0..take {
            observations.push(Observation::new(bin.start).with_group(bin.group.clone()));
        }
    }
    (observations, cut)
}

/// Observations of several answers as one set: a row two queries both read
/// (their spans overlap) is counted as many times as the query that saw it
/// most often did, never summed. Ordered by time.
fn merge(sets: &[&[Observation]]) -> Vec<Observation> {
    type Row = (Timestamp, Vec<String>, Option<String>, Option<String>);
    let mut most: BTreeMap<Row, usize> = BTreeMap::new();
    for set in sets {
        let mut here: BTreeMap<Row, usize> = BTreeMap::new();
        for row in *set {
            let key = (row.at, row.group.clone(), row.id.clone(), row.label.clone());
            *here.entry(key).or_default() += 1;
        }
        for (key, count) in here {
            let seen = most.entry(key).or_default();
            *seen = (*seen).max(count);
        }
    }
    most.into_iter()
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

/// A native plan: the vendor's alerts of every chunk, bucketed by UTC day.
fn native(
    answers: &[NativeAlerts],
    window: &Window,
    data_from: Option<Timestamp>,
    tally: &mut Tally,
) -> Measurement {
    let effective = effective_start(window, data_from);
    let mut daily = vec![0u32; effective.days() as usize];
    let first_day = effective.from.as_second().div_euclid(86_400);
    let mut alerts = 0u64;
    for answer in answers {
        tally.cut(answer.truncated, false);
        if answer.aborted {
            tally.lower.insert(LowerBound::Aborted);
        }
        if !answer.state_resets.is_empty() {
            tally.notes.insert(Note::StateReset);
        }
        for alert in &answer.alerts {
            if !effective.contains(alert.at) {
                continue;
            }
            let day = alert.at.as_second().div_euclid(86_400) - first_day;
            if let Some(slot) = usize::try_from(day).ok().and_then(|day| daily.get_mut(day)) {
                *slot += 1;
                alerts += 1;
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

/// A replay: the simulator over the rows, a phase at a time; the highest
/// `daily_mean` of the phases is the measurement (`--phases`).
fn replay(
    plan: &Plan,
    model: &AlertModel,
    sets: Vec<RowSet>,
    window: &Window,
    data_from: Option<Timestamp>,
    simulator: &Simulator<'_>,
    tally: &mut Tally,
) -> Result<Measurement, ExecError> {
    let whole = |sets: &[&RowSet]| {
        let slices: Vec<&[Observation]> = sets.iter().map(|(_, rows)| rows.as_slice()).collect();
        merge(&slices)
    };
    // Folded and estimated plans read the span once; the rows of a per-run
    // plan belong to the phase of the run they were sent for.
    let spanning: Vec<_> = sets.iter().filter(|(run, _)| run.is_none()).collect();
    let spanning_rows = whole(&spanning);

    let empty: Vec<super::plan::Phase> = vec![super::plan::Phase {
        anchor: Duration::ZERO,
        runs: Vec::new(),
        population: 0,
    }];
    let phases = if plan.phases.is_empty() {
        &empty
    } else {
        &plan.phases
    };

    let mut best: Option<(Measurement, bool, usize)> = None;
    for (index, phase) in phases.iter().enumerate() {
        let rows = if plan.kind == PlanKind::RunByRun {
            let ours: Vec<_> = sets
                .iter()
                .filter(|(run, _)| run.is_some_and(|(p, _)| p == index))
                .collect();
            whole(&ours)
        } else {
            spanning_rows.clone()
        };
        let runs: Vec<Run> = phase
            .runs
            .iter()
            .copied()
            .filter(|run| data_from.is_none_or(|from| run.read_from >= from))
            .collect();
        let effective = match runs.first() {
            // Every run has its data: the whole window.
            Some(_) if runs.len() == phase.runs.len() => *window,
            // The first runs read before the data begins: it starts at the
            // first run that has all of its own.
            Some(first) => window.effective(first.t),
            // No runs (streaming): from where the data begins.
            None if phase.runs.is_empty() => effective_start(window, data_from),
            // Runs, and none has its whole span in the data: nothing to measure.
            None => window.effective(window.to),
        };
        let simulated = simulator(model, &runs, &rows, &effective)?;
        let mut measured = Measurement::empty(effective);
        measured.alerts = simulated.daily.total();
        measured.daily = simulated.daily.clone();
        measured.would_deactivate = simulated.would_deactivate;
        // Runs that were sampled stand for those that were not.
        let sampled = phase.population as usize > phase.runs.len();
        if sampled {
            let strata = strata(
                &runs,
                &simulated.alerts,
                &effective,
                window,
                phase.population,
            );
            let extrapolated = extrapolate(&strata);
            measured.alerts = extrapolated.daily.total();
            measured.daily = extrapolated.daily;
            measured.interval = Some(extrapolated.interval);
        }
        let better = best
            .as_ref()
            .is_none_or(|(kept, _, _)| measured.daily_mean() > kept.daily_mean());
        if better {
            best = Some((measured, sampled, runs.len()));
        }
    }
    let (measured, sampled, runs) = best.ok_or(NotModelled::new("backtest::exec::phases"))?;
    tally.runs = runs;
    if sampled {
        tally.notes.insert(Note::Sampled);
        tally.fidelity = Some(Fidelity::Estimated);
    }

    if plan.kind == PlanKind::Folded {
        let checks: Vec<_> = sets.iter().filter(|(run, _)| run.is_some()).collect();
        if self_check(
            plan,
            model,
            &spanning_rows,
            &checks,
            window,
            simulator,
            tally,
        )? {
            tally.notes.insert(Note::SelfCheckMismatch);
            tally.fidelity = Some(Fidelity::Estimated);
            tally.mismatch = true;
        }
    }
    Ok(measured)
}

/// The days of the sample of `runs` as strata: each day's share of
/// `population` (the runs of `window`, spread over its days, rounded up), and the alerts each sampled run raised. An
/// alert is its run's when it falls at or after the run's time and before the
/// next sampled run's.
fn strata(
    runs: &[Run],
    alerts: &[opentide_compile::backtest::Alert],
    effective: &Window,
    window: &Window,
    population: u32,
) -> Vec<Stratum> {
    let days = effective.days() as usize;
    let first_day = effective.from.as_second().div_euclid(86_400);
    let day_of =
        |at: Timestamp| usize::try_from(at.as_second().div_euclid(86_400) - first_day).ok();

    // The runs of each day are `population` over the days of the window, up
    // to a whole run: an approximation, rounded up so that the estimate and
    // its upper bound err high (until the plan states each day's runs).
    let each = u64::from(population).div_ceil(u64::from(window.days().max(1)));
    let mut strata: Vec<Stratum> = (0..days)
        .map(|_| Stratum {
            population: u32::try_from(each).unwrap_or(u32::MAX),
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
        if let Some(stratum) = day_of(run.t).and_then(|day| strata.get_mut(day)) {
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
    model: &AlertModel,
    folded: &[Observation],
    checks: &[&RowSet],
    window: &Window,
    simulator: &Simulator<'_>,
    tally: &Tally,
) -> Result<bool, ExecError> {
    // Rows that were cut short differ for a reason already reported.
    if tally.lower.contains(&LowerBound::Truncated) || tally.lower.contains(&LowerBound::Partial) {
        return Ok(false);
    }
    let mut mismatch = false;
    for (run, rows) in checks.iter().take(SELF_CHECK_RUNS).map(|check| &**check) {
        let Some(run) = run
            .and_then(|(p, r)| plan.phases.get(p).and_then(|phase| phase.runs.get(r)))
            .copied()
        else {
            continue;
        };
        let one = simulator(model, &[run], rows, window)?;
        let in_span: Vec<Observation> = folded
            .iter()
            .filter(|row| run.read_from <= row.at && row.at < run.read_to)
            .cloned()
            .collect();
        let folded = simulator(model, &[run], &in_span, window)?;
        mismatch |= one.daily != folded.daily;
    }
    Ok(mismatch)
}

/// The rows one query answered, and the run `(phase, run)` it was sent for;
/// `None` for a query over the whole span.
type RowSet = (Option<(usize, usize)>, Vec<Observation>);

/// What one request answers.
enum Answer {
    Rows(Rows),
    Bins(Bins),
    Source(SourceEvents),
    Native(NativeAlerts),
}

/// A request to send.
enum Job<'a> {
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

    fn send(
        &self,
        backtester: &'a dyn Backtester,
        cx: TenantContext<'a>,
    ) -> BoxFuture<'a, Result<Answer, ConnectorError>> {
        match *self {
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

/// Why a request has no answer to read.
enum Lost {
    /// It was not sent (the execution halted, or ran out of time before it
    /// could go) or was cut off in flight; the gate says why.
    NotSent,
    /// The query outlived the tenant's timeout: the others may still answer.
    QueryTimeout,
}

/// Why an execution stopped sending.
enum Halt {
    /// The tenant failed.
    Down(ConnectorError),
    /// The tenant refused a query.
    Rejected(ConnectorError),
    /// The run was cancelled.
    Cancelled,
    /// The quota is spent.
    Quota,
    /// The budget ran out.
    TimedOut,
}

/// What stops every request still to be sent, and how many were sent.
#[derive(Default)]
struct Gate {
    halt: Mutex<Vec<Halt>>,
    sent: AtomicU32,
}

impl Gate {
    fn halt(&self, why: Halt) {
        self.halt
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .push(why);
    }

    fn halted(&self) -> bool {
        !self
            .halt
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .is_empty()
    }

    fn any(&self, test: impl Fn(&Halt) -> bool) -> bool {
        self.halt
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .iter()
            .any(test)
    }

    fn timed_out(&self) -> bool {
        self.any(|halt| matches!(halt, Halt::TimedOut))
    }

    fn quota(&self) -> bool {
        self.any(|halt| matches!(halt, Halt::Quota))
    }

    fn sent(&self) -> u32 {
        self.sent.load(Ordering::SeqCst)
    }

    /// The failure that ends the execution, the first one: the tenant's, a
    /// rejection or a cancellation.
    fn error(&self) -> Option<ExecError> {
        let mut halts = self
            .halt
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let at = halts
            .iter()
            .position(|halt| matches!(halt, Halt::Down(_) | Halt::Rejected(_) | Halt::Cancelled))?;
        Some(match halts.swap_remove(at) {
            Halt::Down(error) => ExecError::Connector(error),
            Halt::Rejected(error) => ExecError::Rejected(error),
            _ => ExecError::Cancelled,
        })
    }
}

/// The failure of a request that a call to the backtester gave, as an
/// execution's error.
fn exec_error(error: ConnectorError) -> ExecError {
    match error {
        ConnectorError::Cancelled => ExecError::Cancelled,
        ConnectorError::Refused { .. } => ExecError::Rejected(error),
        other => ExecError::Connector(other),
    }
}

/// What every request of an execution shares.
struct Ctx<'a> {
    backtester: &'a dyn Backtester,
    cx: TenantContext<'a>,
    gate: &'a Gate,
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
    /// Sends `job` when the tenant's concurrency and pace allow, unless the
    /// execution has halted by then.
    fn dispatch(&'a self, job: &'a Job<'a>) -> BoxFuture<'a, Result<Answer, Lost>> {
        Box::pin(async move {
            let cancel = self.cx.cancel;
            if self.gate.halted() {
                return Err(Lost::NotSent);
            }
            // One of the tenant's places, in the order the requests were made.
            let permit = tokio::select! {
                biased;
                () = cancel.cancelled() => {
                    self.gate.halt(Halt::Cancelled);
                    return Err(Lost::NotSent);
                }
                () = until(self.deadline) => {
                    self.gate.halt(Halt::TimedOut);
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
                        self.gate.halt(Halt::TimedOut);
                        return Err(Lost::NotSent);
                    }
                    waited = pacer.wait(0, cancel) => {
                        if waited.is_err() {
                            self.gate.halt(Halt::Cancelled);
                            return Err(Lost::NotSent);
                        }
                    }
                }
                if self.gate.halted() {
                    return Err(Lost::NotSent);
                }
            }
            self.gate.sent.fetch_add(1, Ordering::SeqCst);
            let answered = tokio::select! {
                biased;
                () = cancel.cancelled() => Err(ConnectorError::Cancelled),
                () = until(self.deadline) => {
                    self.gate.halt(Halt::TimedOut);
                    return Err(Lost::NotSent);
                }
                answered = job.send(self.backtester, self.cx) => answered,
            };
            match answered {
                Ok(answer) => Ok(answer),
                Err(error) => Err(self.lose(error)),
            }
        })
    }

    /// Records what a failed request means for the rest.
    fn lose(&self, error: ConnectorError) -> Lost {
        match error {
            ConnectorError::Cancelled => self.gate.halt(Halt::Cancelled),
            ConnectorError::Refused { .. } => self.gate.halt(Halt::Rejected(error)),
            ConnectorError::Inconclusive { status: 429, .. } => self.gate.halt(Halt::Quota),
            ConnectorError::Timeout { .. }
            | ConnectorError::QueryTimedOut { .. }
            | ConnectorError::Gateway { .. } => return Lost::QueryTimeout,
            other => self.gate.halt(Halt::Down(other)),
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

    /// A row both queries read counts once; two equal rows one query returned
    /// count twice.
    #[test]
    fn overlapping_queries_do_not_count_a_row_twice() {
        let a = [row("2026-12-01T10:00:00Z"), row("2026-12-01T11:00:00Z")];
        let b = [row("2026-12-01T11:00:00Z"), row("2026-12-01T12:00:00Z")];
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
        let twice = [row("2026-12-01T10:00:00Z"), row("2026-12-01T10:00:00Z")];
        assert_eq!(merge(&[&twice, &a[..1]]).len(), 2);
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
        let (rows, cut) = expand(&bins);
        assert_eq!(rows.len(), 3);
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
        let (rows, cut) = expand(&huge);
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
        let (rows, cut) = expand(&over);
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
}
