//! The planner: which of the four plans measures a rule on a tenant, and what
//! it would send (`specs/backtest.md`, Execution plans). Issue 07 fills it.
//!
//! The planner picks the most faithful plan the platform, the rule and
//! `max_queries_per_rule` allow: native; a folded replay for a row-wise query;
//! a run-by-run replay for an aggregating one; an estimate for a streaming
//! rule. It reads the classification of [`opentide_analysis::backtest`] and
//! the extraction of [`opentide_compile::backtest::extract`], so it lives
//! here, above both (decision D1).
//!
//! A [`Plan`] is complete: each [`PlannedQuery`] holds the request the
//! executor ([`super::exec`]) sends, so the executor needs nothing else to send
//! it and `--plan` prints exactly what it would send.

use std::time::Duration;

use jiff::Timestamp;
use opentide_analysis::backtest::{
    NotRebasable, QueryShape, Rebase, SourceFilter, classify, rebase, source_filter, time_relative,
};
use opentide_compile::Json;
use opentide_compile::backtest::extract::DATA_VIEW_SCOPE_PREFIX;
use opentide_compile::backtest::{
    Dedup, Extracted, Fidelity, NotModelled, Note, PlanKind, Run, Runs, Schedule, Window,
};
use opentide_core::LanguageId;

use super::{
    BinsRequest, Invocation, Limits, NativeRequest, RowsRequest, SourceOrigin, SourceRequest,
};
use crate::connector::TimeWindow;

mod chunk;
mod grid;
mod phase;
mod sample;

pub use sample::{Sample, Stratum};

use chunk::{DAY_NANOS, MAX_CHUNKS, back, instant, nanos, since, tile};

/// An effective window shorter than this many whole days is `incomplete`
/// (`specs/backtest.md`, The window). A constant, not a key.
pub const MIN_EFFECTIVE_DAYS: u32 = 3;

/// How many runs a folded plan re-sends one by one to check the fold.
pub const SELF_CHECK_RUNS: usize = 3;

/// The most anchors `--phases` replays at; more is cut to this, with a warning.
pub const MAX_PHASES: u32 = 60;

/// One query text of a rule, and the sub-query it is: a rule with one query has
/// one, with no label; an Exabeam sequence, a SentinelOne correlation or a
/// Datadog `sequence` has one per step, each labelled
/// ([`Observation::label`](opentide_compile::backtest::Observation::label)).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LabeledText {
    /// The sub-query's label; `None` for a rule's only query.
    pub label: Option<String>,
    /// The text, after the tenant's modifiers.
    pub text: String,
}

/// What the planner is given for one rule on one tenant.
#[derive(Debug, Clone, PartialEq)]
pub struct PlanInput<'a> {
    /// The rule's schedule and alert model.
    pub extracted: &'a Extracted,
    /// The rule's query texts, one per sub-query.
    pub queries: &'a [LabeledText],
    /// Their language.
    pub language: LanguageId,
    /// The shape of the rule's queries together ([`shape_of`]): row-wise only
    /// when every query is. Classified on the text that is replayed, that is,
    /// with [`Extracted::append_search`] appended ([`replayed_text`]).
    pub shape: QueryShape,
    /// The compiled rule as a deploy sends it to this tenant, for a native plan.
    pub compiled: &'a Json,
    /// The rule's UUID, which seeds the sample so that two backtests of one rule
    /// over one window pick the same runs.
    pub rule_uuid: &'a str,
    /// The window to measure.
    pub window: &'a Window,
    /// Now, which the retention is counted back from.
    pub now: Timestamp,
    /// The platform's bounds.
    pub limits: Limits,
    /// `[backtest] max_queries_per_rule`.
    pub max_queries_per_rule: u32,
    /// `--phases N`: how many anchors the runs are enumerated at; 1 by default.
    pub phases: u32,
    /// How long the tenant keeps its data, where known; it wins over
    /// [`Extracted::retention`].
    pub retention: Option<Duration>,
    /// Whether the credential can run the vendor's own replay.
    pub native_allowed: bool,
}

/// What a planned query sends.
#[derive(Debug, Clone, PartialEq)]
pub enum PlannedRequest {
    /// [`Backtester::rows`](super::Backtester::rows).
    Rows(RowsRequest),
    /// [`Backtester::bins`](super::Backtester::bins).
    Bins(BinsRequest),
    /// [`Backtester::source_events`](super::Backtester::source_events).
    Source(SourceRequest),
    /// [`Backtester::native`](super::Backtester::native).
    Native(NativeRequest),
}

/// One query the plan would send.
#[derive(Debug, Clone, PartialEq)]
pub struct PlannedQuery {
    /// The request.
    pub request: PlannedRequest,
    /// The sub-query it is, for a correlation; `None` for a rule's only query.
    pub label: Option<String>,
    /// The run it replays, as `(phase, run)` indexes into [`Plan::phases`], for
    /// a run-by-run replay; `None` for a query that covers the whole span.
    pub run: Option<(usize, usize)>,
}

/// The runs of one anchor that the plan replays one by one.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Phase {
    /// The anchor the runs are enumerated at ([`Schedule::runs`]).
    pub anchor: Duration,
    /// The runs of that anchor the plan sends one by one: all of them for a
    /// run-by-run replay, the sampled ones past the cost bound, the self-check's
    /// for a folded one, none for the rest.
    pub runs: Vec<Run>,
    /// How many runs the window holds at this anchor, before sampling: what a
    /// sample of [`Phase::runs`] is extrapolated to. 0 for a streaming rule.
    pub population: u32,
    /// [`Phase::population`] by UTC day: one entry per day of the effective
    /// window, in order, the first of them partial when the window starts inside
    /// a day; they sum to `population`. Empty when no runs are enumerated (a
    /// streaming or native plan).
    pub population_by_day: Vec<u32>,
    /// For a folded plan, every run of the window at this anchor: the executor
    /// simulates them over the rows of the folded queries, while
    /// [`Phase::runs`] holds only the runs sent one by one (the self-check's).
    /// Empty for every other plan. A run is 36 bytes, so a 90-day rule every
    /// minute holds about 5 MB.
    pub folded_runs: Vec<Run>,
}

/// Something a reader of `--plan` should know that is not a note of the result.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Warning {
    /// The window needs data from further back than the platform keeps.
    RetentionExceeded {
        /// How far back the first run's read span starts.
        needed: Duration,
        /// How long the platform keeps the data.
        kept: Duration,
    },
    /// An aggregating rule runs less often than hourly and one anchor is
    /// replayed: its bucket edges, and so its count, depend on when it was
    /// enabled. `--phases N` measures that.
    EveryOverAnHour,
    /// `--phases` above 1 does nothing for a rule that is not aggregating on an
    /// interval schedule.
    PhasesIgnored,
    /// The platform has a native plan that this credential cannot run: it falls
    /// back to a replay or an estimate.
    NativeNotAllowed,
    /// `--phases` asked for more than [`MAX_PHASES`] anchors; that many are used.
    PhasesLimited,
    /// `max_queries_per_rule` is below the queries one run of the rule takes (a
    /// query per sub-query), so the plan sends none: the result is
    /// `incomplete`.
    CostBoundTooLow,
    /// The platform's limits cut the span into more than a million chunks, so
    /// the plan sends none: the result is `incomplete`.
    SpanTooFine,
    /// A streaming rule's text reads the clock. It is searched over historical
    /// chunks as written, so it matches what the clock functions allow *now*,
    /// not then: the count is likely too low, and the note
    /// `time_relative_query` says so.
    StreamingReadsTheClock,
}

impl Warning {
    /// Its fixed word, as the document prints it.
    pub const fn code(self) -> &'static str {
        match self {
            Self::RetentionExceeded { .. } => "retention_exceeded",
            Self::EveryOverAnHour => "every_over_an_hour",
            Self::PhasesIgnored => "phases_ignored",
            Self::NativeNotAllowed => "native_not_allowed",
            Self::PhasesLimited => "phases_limited",
            Self::CostBoundTooLow => "cost_bound_too_low",
            Self::SpanTooFine => "span_too_fine",
            Self::StreamingReadsTheClock => "streaming_reads_the_clock",
        }
    }
}

/// The plan for one rule on one tenant: what `--plan` prints and the executor
/// runs.
#[derive(Debug, Clone, PartialEq)]
pub struct Plan {
    /// Which of the four plans.
    pub kind: PlanKind,
    /// The fidelity it is expected to reach.
    pub fidelity: Fidelity,
    /// How many runs the window holds at the first anchor, before sampling; 0
    /// for a streaming rule.
    pub runs: usize,
    /// One phase per anchor.
    pub phases: Vec<Phase>,
    /// The queries it would send.
    pub queries: Vec<PlannedQuery>,
    /// The window of runs it measures: the requested one, from the first run
    /// whose read span the platform still holds.
    pub effective: Window,
    /// The data span it needs, from the first run's read span (`delay` and
    /// `lookback` before it) to the end.
    pub required: TimeWindow,
    /// How far back from now `required` starts: what `--plan` reports against
    /// the platform's retention.
    pub retention_needed: Duration,
    /// The retention the plan was made with, when it knew one: `effective` then
    /// starts where the data does, and its runs are those of it, so a caller
    /// that executes it takes the window from the plan and never clips it again
    /// by its own clock.
    pub retention: Option<Duration>,
    /// The chunks a folded, estimated or native plan cuts its span into; they
    /// tile it exactly unless [`Plan::sample`] took some.
    pub chunks: Vec<TimeWindow>,
    /// The sample, when the cost bound took one.
    pub sample: Option<Sample>,
    /// The runs of the self-check, for a folded plan, as `(phase, run)` indexes.
    pub self_check: Vec<(usize, usize)>,
    /// The effective window is under [`MIN_EFFECTIVE_DAYS`] whole days: the
    /// result is `incomplete` unless it is already `over`.
    pub incomplete: bool,
    /// The notes the plan already implies (`sampled`, `streaming`,
    /// `time_relative_query`, `retention_limit`, `clipped`).
    pub notes: Vec<Note>,
    /// What a reader should know beyond the notes.
    pub warnings: Vec<Warning>,
    /// For a folded plan, the run-by-run plan (itself sampled past the cost
    /// bound) that the executor runs when the self-check disagrees with the
    /// fold (`specs/backtest.md`, Self-check). `None` for every other plan.
    pub fallback: Option<Box<Plan>>,
}

/// The shape of a rule's queries together: row-wise only when every one is,
/// aggregating when any is, otherwise unknown (which is treated as aggregating).
pub fn shape_of(language: LanguageId, texts: &[String]) -> QueryShape {
    let mut shape = QueryShape::RowWise;
    for text in texts {
        match classify(language, text) {
            QueryShape::Aggregating => return QueryShape::Aggregating,
            QueryShape::Unknown => shape = QueryShape::Unknown,
            QueryShape::RowWise => {}
        }
    }
    shape
}

/// The text a replay sends for `text`: the rule's query with
/// [`Extracted::append_search`] appended as a further pipeline stage.
pub fn replayed_text(extracted: &Extracted, text: &str) -> String {
    match &extracted.append_search {
        Some(append) => format!("{text}\n| {append}"),
        None => text.to_owned(),
    }
}

/// The plan for `input`.
///
/// Pure and deterministic: the same input gives the same plan, byte for byte.
/// An error only when the schedule cannot enumerate its runs yet
/// ([`Schedule::runs`]).
pub fn plan(input: &PlanInput<'_>) -> Result<Plan, NotModelled> {
    let runs = |window: &Window, anchor: Duration| input.extracted.schedule.runs(window, anchor);
    plan_with(
        input,
        &Env {
            runs: &runs,
            time_relative: &time_relative,
            rebase: &rebase,
            source_filter: &source_filter,
        },
    )
}

/// [`plan`] with `runs` enumerating the schedule's runs where [`plan`] calls
/// [`Schedule::runs`]: for a host or a test that has the runs another way.
pub fn plan_with_runs(
    input: &PlanInput<'_>,
    runs: &dyn Fn(&Window, Duration) -> Result<Runs, NotModelled>,
) -> Result<Plan, NotModelled> {
    plan_with(
        input,
        &Env {
            runs,
            time_relative: &time_relative,
            rebase: &rebase,
            source_filter: &source_filter,
        },
    )
}

/// What the planner reads from outside itself: the schedule's runs and the
/// language analysis, as functions so that a test can stand in for the parts
/// that are filled in by other issues.
struct Env<'a> {
    runs: &'a dyn Fn(&Window, Duration) -> Result<Runs, NotModelled>,
    time_relative: &'a dyn Fn(LanguageId, &str) -> bool,
    rebase: &'a dyn Fn(LanguageId, &str, Timestamp) -> Result<Rebase, NotRebasable>,
    source_filter: &'a dyn Fn(LanguageId, &str) -> Option<SourceFilter>,
}

/// What the plan chooses once the runs are known.
struct Context<'a> {
    input: &'a PlanInput<'a>,
    env: &'a Env<'a>,
    effective: Window,
    required: TimeWindow,
    seed: u64,
    cap: usize,
    labels: usize,
    columns: Vec<String>,
    /// How many runs the effective window holds at the first anchor.
    runs: u32,
    /// `--phases`, bounded.
    phases: u32,
    /// A query reads the clock.
    time_relative: bool,
}

/// A partly built plan: what each kind fills in.
#[derive(Default)]
struct Parts {
    queries: Vec<PlannedQuery>,
    phases: Vec<Phase>,
    chunks: Vec<TimeWindow>,
    sample: Option<Sample>,
    self_check: Vec<(usize, usize)>,
    notes: Vec<Note>,
}

fn plan_with(input: &PlanInput<'_>, env: &Env<'_>) -> Result<Plan, NotModelled> {
    build(input, env, false)
}

/// The plan; `per_run_only` builds the run-by-run plan whatever the rule is, for
/// a folded plan's fallback.
#[expect(clippy::too_many_lines, reason = "one pass that reads top to bottom")]
fn build(input: &PlanInput<'_>, env: &Env<'_>, per_run_only: bool) -> Result<Plan, NotModelled> {
    let extracted = input.extracted;
    let schedule = &extracted.schedule;
    let lead = schedule.delay().saturating_add(schedule.lookback());
    let retention = input.retention.or(extracted.retention);
    let mut notes = Vec::new();
    let mut warnings = Vec::new();

    let native = input.native_allowed
        && input.limits.native_chunk.is_some()
        && !matches!(input.compiled, Json::Null);

    // Retention and the effective window.
    let needed_from = back(input.window.from, lead);
    let retention_needed = since(input.now, needed_from);
    let mut effective = *input.window;
    let mut required_from_floor = None;
    if let Some(kept) = retention {
        if retention_needed > kept {
            warnings.push(Warning::RetentionExceeded {
                needed: retention_needed,
                kept,
            });
        }
        let oldest = back(input.now, kept);
        if lead >= kept {
            // One run reads as much as the platform keeps or more, so no run
            // has its whole read span: approximated by what is kept, over the
            // whole window.
            notes.push(Note::RetentionLimit);
            required_from_floor = Some(oldest);
        } else {
            let first_run = oldest.checked_add(lead).unwrap_or(Timestamp::MAX);
            effective = input.window.effective(first_run);
            if effective.from > input.window.from {
                notes.push(Note::Clipped);
                // The window of runs starts at the first run that has its whole
                // read span (`specs/backtest.md`, The window): that run's time,
                // not the instant the data begins plus the lead. A native or a
                // streaming plan has no runs to start at.
                if !native && !schedule.is_streaming() {
                    effective = match (env.runs)(&effective, Duration::ZERO)?.next() {
                        Some(run) => input.window.effective(run.t),
                        None => input.window.effective(input.window.to),
                    };
                }
            }
        }
    }

    let mut start = back(effective.from, lead);
    if let Some(floor) = required_from_floor {
        start = start.max(floor);
    }
    let mut required = TimeWindow {
        start,
        end: effective.to,
    };

    let phases = if input.phases > MAX_PHASES {
        warnings.push(Warning::PhasesLimited);
        MAX_PHASES
    } else {
        input.phases
    };

    if !native && !input.native_allowed && input.limits.native_chunk.is_some() {
        warnings.push(Warning::NativeNotAllowed);
    }
    let time_relative_any = input
        .queries
        .iter()
        .any(|query| (env.time_relative)(input.language, &replayed_text(extracted, &query.text)));
    let row_wise = input.shape == QueryShape::RowWise && !time_relative_any;

    let mut kind = if per_run_only {
        PlanKind::RunByRun
    } else if native {
        PlanKind::Native
    } else if schedule.is_streaming() {
        PlanKind::Estimate
    } else if row_wise {
        PlanKind::Folded
    } else {
        PlanKind::RunByRun
    };

    // Bins start on the grid of run times, so that a bin is a run's read.
    let folds = row_wise && !native;
    let cron_runs: Vec<Run> = if folds && matches!(schedule, Schedule::Cron { .. }) {
        (env.runs)(&effective, Duration::ZERO)?.collect()
    } else {
        Vec::new()
    };
    let bin = bin_width(extracted, input.limits, folds, &cron_runs);
    if let (PlanKind::Folded, Some(every)) = (kind, bin) {
        let grid = nanos(every);
        let floored = required.start.as_nanosecond().div_euclid(grid) * grid;
        required.start = instant(floored);
    }

    let context = Context {
        input,
        env,
        effective,
        required,
        seed: sample::seed(input.rule_uuid, input.window.from, input.window.to),
        cap: usize::try_from(input.max_queries_per_rule).unwrap_or(usize::MAX),
        labels: input.queries.len().max(1),
        columns: extracted.model.columns(),
        runs: 0,
        phases,
        time_relative: time_relative_any,
    };

    // A native plan needs the window and its chunks, not the runs.
    let runs = if schedule.is_streaming() || kind == PlanKind::Native {
        0
    } else {
        (env.runs)(&effective, Duration::ZERO)?.len()
    };

    let context = Context {
        runs: u32::try_from(runs).unwrap_or(u32::MAX),
        ..context
    };
    let mut parts = match kind {
        PlanKind::Native => native_parts(&context, &mut warnings),
        PlanKind::Estimate => estimate_parts(&context, &mut warnings),
        PlanKind::Folded => match folded_parts(&context, bin)? {
            Some(parts) => parts,
            // More chunks than the cost bound allows: replay a sample of runs.
            None => {
                kind = PlanKind::RunByRun;
                run_by_run_parts(&context, &mut warnings)?
            }
        },
        PlanKind::RunByRun => run_by_run_parts(&context, &mut warnings)?,
    };
    if phases > 1 && parts.phases.len() <= 1 && kind != PlanKind::RunByRun {
        warnings.push(Warning::PhasesIgnored);
    }
    notes.append(&mut parts.notes);
    sources(&context, &mut parts.queries, kind == PlanKind::Native);

    let degraded = notes.iter().any(|note| {
        matches!(
            note,
            Note::Sampled | Note::Streaming | Note::RetentionLimit | Note::TimeRelativeQuery
        )
    });
    let fidelity = if degraded {
        Fidelity::Estimated
    } else {
        match kind {
            PlanKind::Native => Fidelity::Native,
            PlanKind::Folded | PlanKind::RunByRun => Fidelity::Replayed,
            PlanKind::Estimate => Fidelity::Estimated,
        }
    };
    notes.sort_unstable();
    notes.dedup();
    let incomplete = effective.whole_days() < MIN_EFFECTIVE_DAYS
        || warnings
            .iter()
            .any(|warning| matches!(warning, Warning::CostBoundTooLow | Warning::SpanTooFine));

    let fallback = match kind {
        PlanKind::Folded => Some(Box::new(build(input, env, true)?)),
        // The tenant may refuse the platform's own replay for what the
        // credential may do (Elastic's preview, `403`): the rule is then measured
        // by the plan it would have had without it. A rule that plan cannot
        // model has no fallback, and the refusal stands.
        PlanKind::Native => {
            let replay = PlanInput {
                native_allowed: false,
                ..input.clone()
            };
            build(&replay, env, false).ok().map(Box::new)
        }
        _ => None,
    };

    Ok(Plan {
        kind,
        fidelity,
        runs,
        phases: parts.phases,
        queries: parts.queries,
        effective,
        required,
        retention_needed,
        retention,
        chunks: parts.chunks,
        sample: parts.sample,
        self_check: parts.self_check,
        incomplete,
        notes,
        warnings,
        fallback,
    })
}

/// How many of `runs` fall on each UTC day of `window`: one entry per day it
/// touches, the first day being the one `window.from` is in.
fn by_day(runs: &[Run], window: &Window) -> Vec<u32> {
    let first_day = window.from.as_second().div_euclid(86_400);
    let mut days = vec![0_u32; usize::try_from(window.days()).unwrap_or(0)];
    for run in runs {
        let day = run.t.as_second().div_euclid(86_400) - first_day;
        if let Some(count) = usize::try_from(day).ok().and_then(|day| days.get_mut(day)) {
            *count += 1;
        }
    }
    days
}

/// The bin width of a folded replay that counts instead of reading rows: the
/// rule's `every`, when a run's count is the sum of whole bins (both ends of its
/// read are on the grid) and nothing but the count is needed. A cron schedule
/// has no `every`: its bin is the widest that divides a day and starts and ends
/// every read of `runs`, the schedule's over the window (an hour for `0 * * * *` over an hour, 15 minutes for
/// `*/45 * * * *`, a minute for `17 * * * *`). `None` reads rows.
// unproved(pending #5281)
fn bin_width(
    extracted: &Extracted,
    limits: Limits,
    folded: bool,
    runs: &[Run],
) -> Option<Duration> {
    let counts_only = extracted.model.columns().is_empty() && extracted.model.dedup == Dedup::None;
    let (every, lookback, delay) = match &extracted.schedule {
        Schedule::Interval {
            every,
            lookback,
            delay,
            // The end instant is the start of a bin the run reads no more of.
            end_inclusive: false,
            ..
        } => (every, lookback, delay),
        Schedule::Cron { .. } => {
            let width = cron_bin(runs)?;
            return (folded && counts_only && limits.max_span >= width).then_some(width);
        }
        Schedule::Interval { .. } | Schedule::Recurrence { .. } | Schedule::Streaming { .. } => {
            return None;
        }
    };
    let width = nanos(*every);
    let aligned = width > 0
        && DAY_NANOS % width == 0
        && nanos(*lookback) % width == 0
        && nanos(*delay) % width == 0
        && nanos(limits.max_span) >= width;
    (folded && counts_only && aligned).then_some(*every)
}

/// The widest bin that divides a day and has every read of `runs` start and end
/// on its grid, which starts at the epoch ([`grid::widest`]); `None` for no run,
/// or for a read that is not on a whole second (a bin is whole seconds).
fn cron_bin(runs: &[Run]) -> Option<Duration> {
    const DAY: i64 = 86_400;
    if runs.is_empty() {
        return None;
    }
    let edges = runs
        .iter()
        .flat_map(|run| [run.read_from, run.read_to])
        .map(|edge| {
            let second = u64::try_from(edge.as_second().rem_euclid(DAY)).ok()?;
            (edge.subsec_nanosecond() == 0).then_some(second)
        })
        .collect::<Option<Vec<u64>>>()?;
    Some(Duration::from_secs(grid::widest(
        DAY.unsigned_abs(),
        &edges,
    )))
}

/// A request's chunk length: the platform's `max_span`, a whole number of bins
/// when counting (`max_span` itself when it is whole days, as a bin divides a
/// day: [`bin_width`]).
fn chunk_len(limits: Limits, bin: Option<Duration>) -> Duration {
    let span = limits.max_span.as_nanos();
    match bin.map(|every| every.as_nanos()) {
        Some(every) => span.checked_div(every).map_or(limits.max_span, |whole| {
            Duration::from_nanos(u64::try_from(whole * every).unwrap_or(u64::MAX))
        }),
        None => limits.max_span,
    }
}

fn rows_request(context: &Context<'_>, text: String, span: TimeWindow) -> PlannedRequest {
    PlannedRequest::Rows(RowsRequest {
        scope: context.input.extracted.scope.clone(),
        text,
        language: context.input.language,
        span,
        columns: context.columns.clone(),
        chunk_hint: None,
        clock: context.input.extracted.schedule.clock(),
    })
}

fn folded_parts(
    context: &Context<'_>,
    bin: Option<Duration>,
) -> Result<Option<Parts>, NotModelled> {
    let input = context.input;
    let Some(chunks) = tile(
        context.required.start,
        context.required.end,
        chunk_len(input.limits, bin),
        false,
        context.cap / context.labels,
    ) else {
        // More chunks than the cost bound allows.
        return Ok(None);
    };
    // Folding replaces a query per run with a query per chunk: it is only
    // cheaper when the runs outnumber the chunks (a daily rule with a day of
    // lookback has about as many of each, and goes run by run).
    if usize::try_from(context.runs).unwrap_or(usize::MAX) <= chunks.len() {
        return Ok(None);
    }
    let mut parts = Parts::default();
    for chunk in &chunks {
        for query in input.queries {
            let text = replayed_text(input.extracted, &query.text);
            let request = match bin {
                Some(every) => PlannedRequest::Bins(BinsRequest {
                    scope: input.extracted.scope.clone(),
                    text,
                    language: input.language,
                    span: *chunk,
                    columns: context.columns.clone(),
                    chunk_hint: None,
                    bin: every,
                    clock: input.extracted.schedule.clock(),
                }),
                None => rows_request(context, text, *chunk),
            };
            parts.queries.push(PlannedQuery {
                request,
                label: query.label.clone(),
                run: None,
            });
        }
    }
    parts.chunks = chunks;

    // The self-check: three runs, sent one by one.
    let runs: Vec<Run> = (context.env.runs)(&context.effective, Duration::ZERO)?.collect();
    let picks = sample::spread(runs.len(), SELF_CHECK_RUNS, context.seed);
    let phase_runs: Vec<Run> = picks.iter().map(|index| runs[*index]).collect();
    for (position, run) in phase_runs.iter().enumerate() {
        for query in input.queries {
            let text = replayed_text(input.extracted, &query.text);
            parts.queries.push(PlannedQuery {
                request: rows_request(
                    context,
                    text,
                    TimeWindow {
                        start: run.read_from,
                        end: run.read_to,
                    },
                ),
                label: query.label.clone(),
                run: Some((0, position)),
            });
        }
        parts.self_check.push((0, position));
    }
    parts.phases = vec![Phase {
        anchor: Duration::ZERO,
        runs: phase_runs,
        population: context.runs,
        population_by_day: by_day(&runs, &context.effective),
        folded_runs: runs,
    }];
    Ok(Some(parts))
}

fn run_by_run_parts(
    context: &Context<'_>,
    warnings: &mut Vec<Warning>,
) -> Result<Parts, NotModelled> {
    let input = context.input;
    let schedule = &input.extracted.schedule;
    let aggregating = input.shape != QueryShape::RowWise;
    let anchors = match (schedule.every(), aggregating) {
        // `anchors` is the epoch's alone for one phase (or none).
        (Some(every), true) => phase::anchors(every, context.phases),
        _ => vec![Duration::ZERO],
    };
    if context.phases > 1 && anchors.len() == 1 {
        warnings.push(Warning::PhasesIgnored);
    }
    if aggregating
        && context.phases <= 1
        && schedule
            .every()
            .is_some_and(|every| every > Duration::from_hours(1))
    {
        warnings.push(Warning::EveryOverAnHour);
    }

    let mut all: Vec<Vec<Run>> = Vec::with_capacity(anchors.len());
    for anchor in &anchors {
        all.push((context.env.runs)(&context.effective, *anchor)?.collect());
    }
    let total: usize = all.iter().map(Vec::len).sum();
    // A query per sub-query for each run: the bound never goes over, and when
    // not even one run fits, nothing is sent.
    let budget = context.cap / context.labels;

    let mut parts = Parts::default();
    // The population, phase by phase, run by run.
    let mut chosen: Vec<(usize, usize)> = Vec::new();
    if budget == 0 {
        warnings.push(Warning::CostBoundTooLow);
    } else if total <= budget {
        for (phase, runs) in all.iter().enumerate() {
            chosen.extend((0..runs.len()).map(|run| (phase, run)));
        }
    } else {
        let flat: Vec<(usize, usize)> = all
            .iter()
            .enumerate()
            .flat_map(|(phase, runs)| (0..runs.len()).map(move |run| (phase, run)))
            .collect();
        let times: Vec<Timestamp> = flat.iter().map(|(p, r)| all[*p][*r].t).collect();
        let drawn = sample::draw(&times, budget, context.seed);
        chosen = drawn.picked.iter().map(|unit| flat[*unit]).collect();
        parts.sample = Some(drawn);
        parts.notes.push(Note::Sampled);
    }

    // The phases hold the replayed runs only, so a query's index is into them.
    let mut phases: Vec<Phase> = anchors
        .iter()
        .zip(&all)
        .map(|(anchor, runs)| Phase {
            anchor: *anchor,
            runs: Vec::new(),
            population: u32::try_from(runs.len()).unwrap_or(u32::MAX),
            population_by_day: by_day(runs, &context.effective),
            folded_runs: Vec::new(),
        })
        .collect();
    let mut time_relative_unrebased = false;
    for (phase, run) in chosen {
        let run = all[phase][run];
        let index = phases[phase].runs.len();
        phases[phase].runs.push(run);
        for query in input.queries {
            let mut text = replayed_text(input.extracted, &query.text);
            if (context.env.time_relative)(input.language, &text) {
                match (context.env.rebase)(input.language, &text, run.t) {
                    Ok(Rebase::Rewritten { text: moved, .. }) => text = moved,
                    Ok(Rebase::JobParameter) => {}
                    Err(_) => time_relative_unrebased = true,
                }
            }
            parts.queries.push(PlannedQuery {
                request: rows_request(
                    context,
                    text,
                    TimeWindow {
                        start: run.read_from,
                        end: run.read_to,
                    },
                ),
                label: query.label.clone(),
                run: Some((phase, index)),
            });
        }
    }
    if time_relative_unrebased {
        parts.notes.push(Note::TimeRelativeQuery);
    }
    parts.phases = phases;
    Ok(parts)
}

fn estimate_parts(context: &Context<'_>, warnings: &mut Vec<Warning>) -> Parts {
    let input = context.input;
    let mut parts = Parts::default();
    parts.notes.push(Note::Streaming);
    parts.phases = vec![Phase {
        anchor: Duration::ZERO,
        runs: Vec::new(),
        population: context.runs,
        population_by_day: Vec::new(),
        folded_runs: Vec::new(),
    }];
    if context.time_relative {
        // One search over history has no single "now" to rebase on.
        parts.notes.push(Note::TimeRelativeQuery);
        warnings.push(Warning::StreamingReadsTheClock);
    }
    let Some(chunks) = tile(
        context.required.start,
        context.required.end,
        input.limits.max_span,
        false,
        MAX_CHUNKS,
    ) else {
        warnings.push(Warning::SpanTooFine);
        return parts;
    };
    let budget = context.cap / context.labels;
    if budget == 0 {
        warnings.push(Warning::CostBoundTooLow);
        return parts;
    }
    let taken = if chunks.len() > budget {
        let times: Vec<Timestamp> = chunks.iter().map(|chunk| chunk.start).collect();
        let drawn = sample::draw(&times, budget, context.seed);
        let picked: Vec<TimeWindow> = drawn.picked.iter().map(|unit| chunks[*unit]).collect();
        parts.sample = Some(drawn);
        parts.notes.push(Note::Sampled);
        picked
    } else {
        chunks
    };
    for chunk in &taken {
        for query in input.queries {
            let text = replayed_text(input.extracted, &query.text);
            parts.queries.push(PlannedQuery {
                request: rows_request(context, text, *chunk),
                label: query.label.clone(),
                run: None,
            });
        }
    }
    parts.chunks = taken;
    parts
}

fn native_parts(context: &Context<'_>, warnings: &mut Vec<Warning>) -> Parts {
    let input = context.input;
    let len = input.limits.native_chunk.unwrap_or(Duration::ZERO);
    let mut parts = Parts {
        phases: vec![Phase {
            anchor: Duration::ZERO,
            runs: Vec::new(),
            population: context.runs,
            population_by_day: Vec::new(),
            folded_runs: Vec::new(),
        }],
        ..Parts::default()
    };
    // The native windows are the platform's: cut at UTC midnights, and from
    // each one at `native_chunk`, so that a call covers the same window on
    // every day.
    let Some(chunks) = tile(
        context.effective.from,
        context.effective.to,
        len,
        true,
        MAX_CHUNKS,
    ) else {
        warnings.push(Warning::SpanTooFine);
        return parts;
    };
    if context.cap == 0 {
        warnings.push(Warning::CostBoundTooLow);
        return parts;
    }
    let of = u32::try_from(chunks.len()).unwrap_or(u32::MAX);
    let indexes: Vec<usize> = if chunks.len() > context.cap {
        let times: Vec<Timestamp> = chunks.iter().map(|chunk| chunk.start).collect();
        let drawn = sample::draw(&times, context.cap, context.seed);
        let picked = drawn.picked.clone();
        parts.sample = Some(drawn);
        parts.notes.push(Note::Sampled);
        picked
    } else {
        (0..chunks.len()).collect()
    };
    for index in &indexes {
        parts.queries.push(PlannedQuery {
            request: PlannedRequest::Native(NativeRequest {
                compiled: input.compiled.clone(),
                window: chunks[*index],
                invocation: Invocation {
                    chunk: u32::try_from(*index).unwrap_or(u32::MAX),
                    of,
                },
            }),
            label: None,
            run: None,
        });
    }
    parts.chunks = indexes.iter().map(|index| chunks[*index]).collect();
    parts
}

/// The data-presence counts, over the effective window.
///
/// A source is named in the rule's query (`source_filter`) or in its block
/// (`Extracted::scope`: Elastic's `index`, Graylog's `streams`). When the block
/// names one it wins, as in deploy (where Elastic's data view in turn wins over
/// `index`, which extraction refuses as unsupported); the query then adds only
/// its own source filter. A rule that names none but reads the tenant's default
/// asks for a count of that (`SourceOrigin::TenantDefault`); any other rule that
/// names none gets no count, so its presence reads `unknown`, never 0. Sub-queries that ask the same count are asked once.
fn sources(context: &Context<'_>, queries: &mut Vec<PlannedQuery>, native: bool) {
    let input = context.input;
    let scope = &input.extracted.scope;
    // A data view's indices are Kibana's. A replay has the executor resolve the
    // marker to the view's indices before anything is sent, so its count is
    // asked like any other; a native plan resolves nothing, and has nothing to
    // count it with.
    if native
        && scope
            .iter()
            .any(|entry| entry.starts_with(DATA_VIEW_SCOPE_PREFIX))
    {
        return;
    }
    for query in input.queries {
        let filter = (context.env.source_filter)(input.language, &query.text);
        let (origin, filter) = match filter {
            _ if !scope.is_empty() => (SourceOrigin::Scope, filter.unwrap_or_default()),
            Some(filter) => (SourceOrigin::Query, filter),
            // No source in the query or the block: the rule reads the tenant's
            // default, if its platform has one.
            None if input.extracted.reads_tenant_default => {
                (SourceOrigin::TenantDefault, SourceFilter::default())
            }
            None => continue,
        };
        let request = PlannedRequest::Source(SourceRequest {
            origin,
            scope: scope.clone(),
            language: input.language,
            filter,
            span: TimeWindow {
                start: context.effective.from,
                end: context.effective.to,
            },
        });
        if queries.iter().any(|planned| planned.request == request) {
            continue;
        }
        queries.push(PlannedQuery {
            request,
            label: query.label.clone(),
            run: None,
        });
    }
}

#[cfg(test)]
mod tests {
    use opentide_compile::backtest::{AlertModel, Clock, Unit};

    use super::*;

    const MIN: Duration = Duration::from_mins(1);
    const HOUR: Duration = Duration::from_hours(1);
    const DAY: Duration = Duration::from_hours(24);

    fn ts(text: &str) -> Timestamp {
        text.parse().unwrap()
    }

    fn extracted(schedule: Schedule) -> Extracted {
        Extracted {
            schedule,
            model: AlertModel::default(),
            retention: None,
            source_note: None,
            unverified: Vec::new(),
            not_counted: None,
            append_search: None,
            scope: Vec::new(),
            reads_tenant_default: false,
        }
    }

    fn interval(every: Duration, lookback: Duration, delay: Duration) -> Extracted {
        extracted(Schedule::interval(every, lookback, delay, Clock::Event))
    }

    fn streaming() -> Extracted {
        extracted(Schedule::Streaming {
            delay: Duration::ZERO,
            clock: Clock::Ingest,
        })
    }

    fn limits() -> Limits {
        Limits {
            max_span: DAY,
            max_rows: 500_000,
            native_chunk: None,
            concurrency: 5,
            per_minute: None,
            request_timeout: Duration::from_secs(60),
        }
    }

    /// The runs of an interval schedule, as `Schedule::runs` will give them
    /// (issue 04): `t_k = anchor + k * every` inside the window.
    fn interval_runs(
        schedule: &Schedule,
        window: &Window,
        anchor: Duration,
    ) -> Result<Runs, NotModelled> {
        let Schedule::Interval {
            every,
            lookback,
            delay,
            ..
        } = schedule
        else {
            return Ok(Runs::new(Vec::new()));
        };
        let every_ns = nanos(*every);
        let from = window.from.as_nanosecond() - nanos(anchor);
        let first = from.div_euclid(every_ns) + i128::from(from.rem_euclid(every_ns) != 0);
        let mut runs = Vec::new();
        let mut t = first * every_ns + nanos(anchor);
        while t < window.to.as_nanosecond() {
            runs.push(Run::at(instant(t), *lookback, *delay));
            t += every_ns;
        }
        Ok(Runs::new(runs))
    }

    /// Everything a plan reads, owned, with the defaults of a 14-day window.
    struct Case {
        extracted: Extracted,
        queries: Vec<LabeledText>,
        shape: QueryShape,
        compiled: Json,
        uuid: String,
        window: Window,
        now: Timestamp,
        limits: Limits,
        cap: u32,
        phases: u32,
        retention: Option<Duration>,
        native_allowed: bool,
        time_relative: fn(&str) -> bool,
        rebase: fn(&str, Timestamp) -> Result<Rebase, NotRebasable>,
        source: fn(&str) -> Option<SourceFilter>,
        no_runs: bool,
    }

    impl Case {
        fn new(extracted: Extracted, shape: QueryShape) -> Self {
            Self {
                extracted,
                queries: vec![LabeledText {
                    label: None,
                    text: "T | where X".into(),
                }],
                shape,
                compiled: Json::Null,
                uuid: "6f1c2a3e-0000-4000-8000-000000000001".into(),
                window: Window::ending_before(ts("2026-12-04T01:00:00Z"), 14),
                now: ts("2026-12-04T01:00:00Z"),
                limits: limits(),
                cap: 200,
                phases: 1,
                retention: None,
                native_allowed: false,
                time_relative: |_| false,
                rebase: |_, _| Err(NotRebasable::Unsupported),
                source: |_| None,
                no_runs: false,
            }
        }

        fn labeled(mut self, labels: &[&str]) -> Self {
            self.queries = labels
                .iter()
                .map(|label| LabeledText {
                    label: Some((*label).into()),
                    text: format!("T | where {label}"),
                })
                .collect();
            self
        }

        fn days(mut self, days: u32) -> Self {
            self.window = Window::ending_before(self.now, days);
            self
        }

        fn plan(&self) -> Plan {
            self.try_plan().unwrap()
        }

        fn try_plan(&self) -> Result<Plan, NotModelled> {
            let input = PlanInput {
                extracted: &self.extracted,
                queries: &self.queries,
                language: LanguageId::Kql,
                shape: self.shape,
                compiled: &self.compiled,
                rule_uuid: &self.uuid,
                window: &self.window,
                now: self.now,
                limits: self.limits,
                max_queries_per_rule: self.cap,
                phases: self.phases,
                retention: self.retention,
                native_allowed: self.native_allowed,
            };
            let runs = |window: &Window, anchor: Duration| {
                if self.no_runs {
                    return Err(NotModelled::new("schedule::runs"));
                }
                interval_runs(&self.extracted.schedule, window, anchor)
            };
            let time_relative = |_: LanguageId, text: &str| (self.time_relative)(text);
            let rebase = |_: LanguageId, text: &str, now: Timestamp| (self.rebase)(text, now);
            let source = |_: LanguageId, text: &str| (self.source)(text);
            plan_with(
                &input,
                &Env {
                    runs: &runs,
                    time_relative: &time_relative,
                    rebase: &rebase,
                    source_filter: &source,
                },
            )
        }
    }

    fn rows(query: &PlannedQuery) -> &RowsRequest {
        match &query.request {
            PlannedRequest::Rows(rows) => rows,
            other => panic!("expected rows, got {other:?}"),
        }
    }

    fn not_sources(plan: &Plan) -> Vec<&PlannedQuery> {
        plan.queries
            .iter()
            .filter(|query| !matches!(query.request, PlannedRequest::Source(_)))
            .collect()
    }

    /// The chunks tile `[required.start, required.end)`: no gap, no overlap.
    fn assert_tiles_required(plan: &Plan) {
        assert_eq!(plan.chunks.first().unwrap().start, plan.required.start);
        assert_eq!(plan.chunks.last().unwrap().end, plan.required.end);
        for pair in plan.chunks.windows(2) {
            assert_eq!(pair[0].end, pair[1].start);
        }
        assert!(plan.chunks.iter().all(|chunk| chunk.start < chunk.end));
    }

    // ---- folded ----------------------------------------------------------

    fn folded_case() -> Case {
        Case::new(
            interval(5 * MIN, 5 * MIN, Duration::ZERO),
            QueryShape::RowWise,
        )
    }

    #[test]
    fn a_row_wise_rule_that_only_counts_is_folded_into_bins_per_day() {
        let plan = folded_case().plan();
        assert_eq!(plan.kind, PlanKind::Folded);
        assert_eq!(plan.fidelity, Fidelity::Replayed);
        assert_eq!(plan.runs, 14 * 288);
        assert_eq!(
            plan.effective,
            Window::ending_before(ts("2026-12-04T01:00:00Z"), 14)
        );
        // 5 minutes of lookback before 2026-11-20, a short first chunk, then 14 days.
        assert_eq!(plan.required.start, ts("2026-11-19T23:55:00Z"));
        assert_eq!(plan.required.end, ts("2026-12-04T00:00:00Z"));
        assert_eq!(plan.chunks.len(), 15);
        assert_tiles_required(&plan);
        let bins: Vec<&BinsRequest> = plan
            .queries
            .iter()
            .filter_map(|query| match &query.request {
                PlannedRequest::Bins(bins) => Some(bins),
                _ => None,
            })
            .collect();
        assert_eq!(bins.len(), 15);
        assert!(
            bins.iter()
                .all(|b| b.bin == 5 * MIN && b.clock == Clock::Event)
        );
        assert_eq!(bins[0].span, plan.chunks[0]);
        assert_eq!(bins[0].text, "T | where X");
        assert!(
            plan.queries
                .iter()
                .take(15)
                .all(|query| query.run.is_none())
        );
        assert_eq!(plan.notes, []);
        assert_eq!(plan.sample, None);
    }

    #[test]
    fn bins_start_on_the_grid_of_run_times() {
        // A window that retention clips to a start that is not a multiple of
        // every: the span starts on the grid below it.
        let mut case = folded_case();
        case.retention = Some(Duration::from_secs(3 * 86_400 + 3_600 + 3 * 60 + 17));
        let plan = case.plan();
        assert_eq!(plan.kind, PlanKind::Folded);
        let start = plan.required.start.as_nanosecond();
        assert_eq!(start % nanos(5 * MIN), 0);
        assert!(plan.required.start <= back(plan.effective.from, 5 * MIN));
        assert!(plan.required.start > back(plan.effective.from, 11 * MIN));
    }

    #[test]
    fn a_rule_that_needs_group_columns_reads_rows() {
        let mut case = folded_case();
        case.extracted.model = AlertModel::new(Unit::PerGroup);
        case.extracted.model.group_by = vec!["host".into()];
        let plan = case.plan();
        assert_eq!(plan.kind, PlanKind::Folded);
        let first = rows(&plan.queries[0]);
        assert_eq!(first.columns, ["host"]);
        assert_eq!(first.clock, Clock::Event);
        assert!(
            plan.queries
                .iter()
                .all(|query| !matches!(query.request, PlannedRequest::Bins(_)))
        );
    }

    #[test]
    fn a_rule_that_dedups_by_document_reads_rows() {
        let mut case = folded_case();
        case.extracted.model.dedup = Dedup::ByDocument;
        let plan = case.plan();
        assert!(matches!(plan.queries[0].request, PlannedRequest::Rows(_)));
    }

    #[test]
    fn a_read_span_that_is_not_whole_bins_reads_rows() {
        // Lookback 7 minutes on a 5-minute period: a run's read is not whole bins.
        let case = Case::new(
            interval(5 * MIN, 7 * MIN, Duration::ZERO),
            QueryShape::RowWise,
        );
        assert!(matches!(
            case.plan().queries[0].request,
            PlannedRequest::Rows(_)
        ));
        // A delay that is not whole bins either.
        let case = Case::new(interval(5 * MIN, 5 * MIN, 2 * MIN), QueryShape::RowWise);
        assert!(matches!(
            case.plan().queries[0].request,
            PlannedRequest::Rows(_)
        ));
        // Whole bins of both: counted.
        let case = Case::new(interval(5 * MIN, 10 * MIN, 5 * MIN), QueryShape::RowWise);
        assert!(matches!(
            case.plan().queries[0].request,
            PlannedRequest::Bins(_)
        ));
    }

    /// A bin counts at its start, so a read that ends inside one would count
    /// what the platform left for a later run (#5376).
    #[test]
    fn a_read_that_ends_inside_a_bin_reads_rows() {
        let reads_rows = |schedule: Extracted| {
            matches!(
                Case::new(schedule, QueryShape::RowWise).plan().queries[0].request,
                PlannedRequest::Rows(_)
            )
        };
        // Sentinel every 10 minutes over 15, 5 minutes late: [t - 20, t - 5).
        assert!(reads_rows(interval(10 * MIN, 15 * MIN, 5 * MIN)));
        // Elastic reads its end instant too: the bin that starts there is not
        // its own.
        let mut closed = interval(5 * MIN, 5 * MIN, Duration::ZERO);
        closed.schedule = closed.schedule.with_end_inclusive();
        assert!(reads_rows(closed));
        // On both edges: counted.
        assert!(!reads_rows(interval(10 * MIN, 20 * MIN, 10 * MIN)));
    }

    #[test]
    fn a_period_that_does_not_divide_a_day_reads_rows() {
        // 7 minutes does not divide 1,440; 8 does.
        let case = Case::new(
            interval(7 * MIN, 7 * MIN, Duration::ZERO),
            QueryShape::RowWise,
        );
        assert!(matches!(
            case.plan().queries[0].request,
            PlannedRequest::Rows(_)
        ));
        let case = Case::new(
            interval(8 * MIN, 8 * MIN, Duration::ZERO),
            QueryShape::RowWise,
        );
        assert!(matches!(
            case.plan().queries[0].request,
            PlannedRequest::Bins(_)
        ));
    }

    #[test]
    fn a_cron_rule_counts_nothing_where_the_replay_is_not_folded() {
        let mut counting = extracted(Schedule::Cron {
            expression: "0 * * * *".into(),
            zone: "UTC".into(),
            lookback: HOUR,
            delay: Duration::ZERO,
            clock: Clock::Event,
        });
        counting.model.dedup = Dedup::None;
        let runs = [Run::at(ts("2026-12-01T01:00:00Z"), HOUR, Duration::ZERO)];
        assert_eq!(bin_width(&counting, limits(), true, &runs), Some(HOUR));
        assert_eq!(bin_width(&counting, limits(), false, &runs), None);
    }

    #[test]
    fn a_rule_that_runs_every_zero_seconds_has_no_bin() {
        let counting = interval(Duration::ZERO, 5 * MIN, Duration::ZERO);
        assert_eq!(bin_width(&counting, limits(), true, &[]), None);
    }

    #[test]
    fn a_native_cron_rule_is_planned_without_its_runs() {
        let mut case = native_case();
        // Its rows would fold, were they replayed.
        case.shape = QueryShape::RowWise;
        case.extracted.schedule = Schedule::Cron {
            expression: "0 * * * *".into(),
            zone: "UTC".into(),
            lookback: HOUR,
            delay: Duration::ZERO,
            clock: Clock::Event,
        };
        case.no_runs = true;
        assert_eq!(case.plan().kind, PlanKind::Native);
    }

    #[test]
    fn a_platform_span_shorter_than_a_bin_reads_rows() {
        let counting = interval(5 * MIN, 5 * MIN, Duration::ZERO);
        let mut limits = limits();
        limits.max_span = 4 * MIN;
        assert_eq!(bin_width(&counting, limits, true, &[]), None);
        limits.max_span = 5 * MIN;
        assert_eq!(bin_width(&counting, limits, true, &[]), Some(5 * MIN));
        // And a replay that is not folded counts nothing.
        assert_eq!(bin_width(&counting, limits, false, &[]), None);
        // A platform span of 10 minutes is cut into whole bins.
        let mut case = folded_case();
        case.limits.max_span = 10 * MIN;
        case.cap = 10_000;
        let case = case.days(1);
        let plan = case.plan();
        assert_eq!(plan.kind, PlanKind::Folded);
        assert!(matches!(plan.queries[0].request, PlannedRequest::Bins(_)));
        assert_eq!(since(plan.chunks[1].end, plan.chunks[1].start), 10 * MIN);
    }

    #[test]
    fn a_row_wise_rule_is_folded_only_when_its_runs_outnumber_the_chunks() {
        // A day of period and no lookback: 14 runs and 14 chunks. One query each
        // either way, so the runs are replayed as they are.
        let case = Case::new(
            interval(DAY, Duration::ZERO, Duration::ZERO),
            QueryShape::RowWise,
        );
        let plan = case.plan();
        assert_eq!(plan.runs, 14);
        assert_eq!(plan.kind, PlanKind::RunByRun);
        assert_eq!(plan.queries.len(), 14);
        assert_eq!(plan.fallback, None);
        assert_eq!(plan.fidelity, Fidelity::Replayed);
        // Twice a day: 28 runs against 14 chunks.
        let case = Case::new(
            interval(12 * HOUR, Duration::ZERO, Duration::ZERO),
            QueryShape::RowWise,
        );
        let plan = case.plan();
        assert_eq!(plan.runs, 28);
        assert_eq!(plan.kind, PlanKind::Folded);
        // A day of lookback adds a chunk (15): 14 runs no longer cover it.
        let case = Case::new(interval(DAY, DAY, Duration::ZERO), QueryShape::RowWise);
        assert_eq!(case.plan().kind, PlanKind::RunByRun);
    }

    #[test]
    fn a_rule_that_reads_back_further_than_its_period_is_folded_into_whole_bins() {
        // Lookback 6 hours on a 1-hour period: 336 runs read overlapping spans.
        let case = Case::new(
            interval(HOUR, 6 * HOUR, Duration::ZERO),
            QueryShape::RowWise,
        );
        let plan = case.plan();
        assert_eq!(plan.kind, PlanKind::Folded);
        assert_eq!(plan.required.start, ts("2026-11-19T18:00:00Z"));
        assert_tiles_required(&plan);
        let PlannedRequest::Bins(first) = &plan.queries[0].request else {
            panic!("bins");
        };
        assert_eq!(first.bin, HOUR);
        assert_eq!(first.span.start, plan.required.start);
        // The self-check reads each run's whole span, six hours long.
        let sent: Vec<&PlannedQuery> = plan.queries.iter().filter(|q| q.run.is_some()).collect();
        assert_eq!(sent.len(), 3);
        for query in sent {
            let span = rows(query).span;
            assert_eq!(since(span.end, span.start), 6 * HOUR);
        }
    }

    #[test]
    fn a_counting_chunk_is_whole_bins_of_the_platform_span() {
        let limits = |max_span: Duration| Limits {
            max_span,
            ..folded_case().limits
        };
        let mins = Duration::from_mins;
        // Rows: the span as it is.
        assert_eq!(chunk_len(limits(mins(10)), None), mins(10));
        // Counts: as many whole bins as the span holds, under a day too.
        assert_eq!(chunk_len(limits(mins(10)), Some(mins(3))), mins(9));
        assert_eq!(chunk_len(limits(mins(10)), Some(mins(5))), mins(10));
        // A span of whole days is whole bins of any bin that divides a day.
        let month = Duration::from_hours(30 * 24);
        assert_eq!(chunk_len(limits(month), Some(mins(5))), month);
        // A day and a half is not whole bins of 4 h 48 min (a fifth of a day).
        assert_eq!(
            chunk_len(limits(Duration::from_hours(36)), Some(mins(288))),
            mins(7 * 288)
        );
        // A bin of zero (never planned) leaves the span.
        assert_eq!(chunk_len(limits(mins(10)), Some(Duration::ZERO)), mins(10));
    }

    #[test]
    fn the_platform_span_sets_the_chunk_length() {
        let mut case = folded_case();
        case.limits.max_span = Duration::from_hours(6);
        let plan = case.plan();
        // 14 days and 5 minutes cut into 6-hour chunks from the start.
        assert_eq!(plan.chunks.len(), 57);
        assert_tiles_required(&plan);
        let longest = plan
            .chunks
            .iter()
            .map(|chunk| since(chunk.end, chunk.start))
            .max()
            .unwrap();
        assert_eq!(longest, Duration::from_hours(6));
    }

    #[test]
    fn the_chunks_tile_the_span_for_every_window_length() {
        for days in [1, 2, 14, 90] {
            for max_span in [Duration::from_hours(6), DAY, Duration::from_hours(72)] {
                let mut case = folded_case();
                case.limits.max_span = max_span;
                case.cap = 10_000;
                let plan = case.days(days).plan();
                assert_eq!(plan.kind, PlanKind::Folded, "{days} days, {max_span:?}");
                assert_tiles_required(&plan);
                assert_eq!(plan.runs, days as usize * 288);
            }
        }
    }

    #[test]
    fn a_one_day_window_and_a_ninety_day_window() {
        let one = folded_case().days(1).plan();
        assert_eq!(one.chunks.len(), 2); // the 5 minutes before midnight, then the day
        assert_eq!(one.runs, 288);
        let ninety = folded_case().days(90).plan();
        assert_eq!(ninety.chunks.len(), 91);
        assert_eq!(ninety.runs, 90 * 288);
        assert_eq!(not_sources(&ninety).len(), 91 + SELF_CHECK_RUNS);
    }

    #[test]
    fn each_sub_query_is_folded_and_self_checked_on_its_own() {
        let plan = folded_case().labeled(&["step-1", "step-2"]).plan();
        assert_eq!(plan.kind, PlanKind::Folded);
        // 15 chunks per step, then 3 runs per step.
        assert_eq!(plan.queries.len(), 15 * 2 + SELF_CHECK_RUNS * 2);
        assert_eq!(plan.queries[0].label.as_deref(), Some("step-1"));
        assert_eq!(plan.queries[1].label.as_deref(), Some("step-2"));
        assert_eq!(rows_or_bins_text(&plan.queries[1]), "T | where step-2");
    }

    fn rows_or_bins_text(query: &PlannedQuery) -> &str {
        match &query.request {
            PlannedRequest::Rows(rows) => &rows.text,
            PlannedRequest::Bins(bins) => &bins.text,
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn the_self_check_is_three_runs_one_in_each_third_sent_one_by_one() {
        let case = folded_case();
        let plan = case.plan();
        assert_eq!(plan.self_check, [(0, 0), (0, 1), (0, 2)]);
        assert_eq!(plan.phases.len(), 1);
        let runs = &plan.phases[0].runs;
        assert_eq!(runs.len(), 3);
        let all: Vec<Run> =
            interval_runs(&case.extracted.schedule, &plan.effective, Duration::ZERO)
                .unwrap()
                .collect();
        let at: Vec<usize> = runs
            .iter()
            .map(|run| all.iter().position(|candidate| candidate == run).unwrap())
            .collect();
        assert!(at[0] < 1344, "{at:?}");
        assert!((1344..2688).contains(&at[1]), "{at:?}");
        assert!((2688..4032).contains(&at[2]), "{at:?}");
        // They are sent as rows over each run's read span.
        let sent: Vec<&PlannedQuery> = plan.queries.iter().filter(|q| q.run.is_some()).collect();
        assert_eq!(sent.len(), 3);
        for (position, query) in sent.iter().enumerate() {
            assert_eq!(query.run, Some((0, position)));
            let request = rows(query);
            assert_eq!(request.span.start, runs[position].read_from);
            assert_eq!(request.span.end, runs[position].read_to);
        }
    }

    #[test]
    fn a_window_with_fewer_than_three_runs_checks_the_runs_it_has() {
        let case = Case::new(
            interval(12 * HOUR, Duration::ZERO, Duration::ZERO),
            QueryShape::RowWise,
        );
        let plan = case.days(1).plan();
        assert_eq!(plan.kind, PlanKind::Folded);
        assert_eq!(plan.runs, 2);
        assert_eq!(plan.self_check, [(0, 0), (0, 1)]);
        let case = Case::new(
            interval(8 * HOUR, Duration::ZERO, Duration::ZERO),
            QueryShape::RowWise,
        );
        assert_eq!(case.days(1).plan().self_check.len(), 3);
    }

    #[test]
    fn a_folded_plan_with_more_chunks_than_the_cost_bound_samples_runs_instead() {
        let mut case = folded_case();
        case.cap = 15; // the 15 chunks fit exactly
        let plan = case.plan();
        assert_eq!(plan.kind, PlanKind::Folded);
        assert_eq!(plan.sample, None);
        let mut case = folded_case();
        case.cap = 14;
        let plan = case.plan();
        assert_eq!(plan.kind, PlanKind::RunByRun);
        assert!(plan.notes.contains(&Note::Sampled));
        assert_eq!(plan.fidelity, Fidelity::Estimated);
        assert_eq!(not_sources(&plan).len(), 14);
    }

    // ---- run by run ------------------------------------------------------

    fn per_run_case(every: Duration) -> Case {
        let mut case = Case::new(
            interval(every, every, Duration::ZERO),
            QueryShape::Aggregating,
        );
        case.cap = 1_000;
        case
    }

    #[test]
    fn an_aggregating_rule_is_replayed_run_by_run_with_each_runs_own_window() {
        let case = per_run_case(HOUR);
        let plan = case.plan();
        assert_eq!(plan.kind, PlanKind::RunByRun);
        assert_eq!(plan.fidelity, Fidelity::Replayed);
        assert_eq!(plan.runs, 336);
        assert_eq!(plan.queries.len(), 336);
        assert_eq!(plan.phases.len(), 1);
        assert_eq!(plan.phases[0].anchor, Duration::ZERO);
        assert_eq!(plan.phases[0].runs.len(), 336);
        assert_eq!(plan.sample, None);
        assert_eq!(plan.notes, []);
        assert_eq!(plan.chunks, []);
        for (index, query) in plan.queries.iter().enumerate() {
            let run = plan.phases[0].runs[index];
            assert_eq!(query.run, Some((0, index)));
            let request = rows(query);
            assert_eq!(request.span.start, run.read_from);
            assert_eq!(request.span.end, run.read_to);
            assert_eq!(request.text, "T | where X");
        }
        assert_eq!(
            plan.phases[0].runs[0].t,
            ts("2026-11-20T00:00:00Z"),
            "the first run is the first hour in the window"
        );
    }

    #[test]
    fn runs_at_the_cost_bound_are_all_sent_and_one_more_is_sampled() {
        let mut case = per_run_case(HOUR);
        case.cap = 336;
        let plan = case.plan();
        assert_eq!(plan.queries.len(), 336);
        assert_eq!(plan.sample, None);
        assert_eq!(plan.fidelity, Fidelity::Replayed);

        case.cap = 335;
        let plan = case.plan();
        assert_eq!(plan.queries.len(), 335);
        assert_eq!(plan.runs, 336);
        assert_eq!(plan.notes, [Note::Sampled]);
        assert_eq!(plan.fidelity, Fidelity::Estimated);
        let sample = plan.sample.as_ref().unwrap();
        assert_eq!(sample.population, 336);
        assert_eq!(sample.picked.len(), 335);
        assert_eq!(plan.phases[0].runs.len(), 335);
    }

    #[test]
    fn a_sample_replays_the_runs_it_took_in_order() {
        let mut case = per_run_case(HOUR);
        case.cap = 50;
        let plan = case.plan();
        let sample = plan.sample.as_ref().unwrap();
        let all: Vec<Run> =
            interval_runs(&case.extracted.schedule, &plan.effective, Duration::ZERO)
                .unwrap()
                .collect();
        let expected: Vec<Run> = sample.picked.iter().map(|unit| all[*unit]).collect();
        assert_eq!(plan.phases[0].runs, expected);
        assert_eq!(plan.queries.len(), 50);
        for (index, query) in plan.queries.iter().enumerate() {
            assert_eq!(query.run, Some((0, index)));
            assert_eq!(rows(query).span.start, expected[index].read_from);
        }
    }

    #[test]
    fn a_sub_query_costs_one_query_per_run_and_the_bound_counts_them() {
        let mut case = per_run_case(HOUR).labeled(&["a", "b"]);
        case.cap = 672;
        assert_eq!(case.plan().queries.len(), 672);
        assert_eq!(case.plan().sample, None);
        case.cap = 671; // 335 runs of 2 queries
        let plan = case.plan();
        assert_eq!(plan.queries.len(), 670);
        assert_eq!(plan.sample.as_ref().unwrap().picked.len(), 335);
    }

    #[test]
    fn a_query_that_is_not_classified_is_replayed_run_by_run() {
        let case = Case::new(interval(HOUR, HOUR, Duration::ZERO), QueryShape::Unknown);
        assert_eq!(case.plan().kind, PlanKind::RunByRun);
    }

    #[test]
    fn the_group_columns_and_the_clock_go_into_every_request() {
        let mut case = Case::new(
            extracted(Schedule::interval(
                HOUR,
                HOUR,
                Duration::ZERO,
                Clock::Ingest,
            )),
            QueryShape::Aggregating,
        );
        case.extracted.model = AlertModel::new(Unit::PerGroup);
        case.extracted.model.group_by = vec!["user".into(), "host".into()];
        let plan = case.days(1).plan();
        for query in &plan.queries {
            let request = rows(query);
            assert_eq!(request.columns, ["user", "host"]);
            assert_eq!(request.clock, Clock::Ingest);
            assert_eq!(request.language, LanguageId::Kql);
            assert_eq!(request.chunk_hint, None);
        }
    }

    // ---- phases ----------------------------------------------------------

    #[test]
    fn phases_enumerate_the_runs_at_evenly_spaced_anchors() {
        let mut case = per_run_case(6 * HOUR);
        case.phases = 3;
        let plan = case.plan();
        assert_eq!(plan.phases.len(), 3);
        let anchors: Vec<Duration> = plan.phases.iter().map(|phase| phase.anchor).collect();
        assert_eq!(anchors, [Duration::ZERO, 2 * HOUR, 4 * HOUR]);
        assert!(plan.phases.iter().all(|phase| phase.runs.len() == 56));
        assert_eq!(plan.runs, 56);
        assert_eq!(plan.queries.len(), 168);
        assert_eq!(plan.phases[1].runs[0].t, ts("2026-11-20T02:00:00Z"));
        assert_eq!(plan.queries[56].run, Some((1, 0)));
        assert_eq!(plan.queries[167].run, Some((2, 55)));
        assert_eq!(plan.warnings, []);
    }

    #[test]
    fn the_cost_bound_counts_every_phase() {
        let mut case = per_run_case(6 * HOUR);
        case.phases = 3;
        case.cap = 168;
        assert_eq!(case.plan().sample, None);
        case.cap = 167;
        let plan = case.plan();
        assert_eq!(plan.queries.len(), 167);
        assert_eq!(plan.sample.as_ref().unwrap().population, 168);
        let replayed: usize = plan.phases.iter().map(|phase| phase.runs.len()).sum();
        assert_eq!(replayed, 167);
    }

    #[test]
    fn an_aggregating_rule_over_an_hour_warns_when_one_phase_is_replayed() {
        let plan = per_run_case(61 * MIN).plan();
        assert_eq!(plan.warnings, [Warning::EveryOverAnHour]);
        let plan = per_run_case(HOUR).plan();
        assert_eq!(plan.warnings, []);
        let mut case = per_run_case(61 * MIN);
        case.phases = 2;
        assert_eq!(case.plan().warnings, []);
    }

    #[test]
    fn a_row_wise_rule_over_an_hour_does_not_warn_and_ignores_phases() {
        let case = Case::new(
            interval(6 * HOUR, 6 * HOUR, Duration::ZERO),
            QueryShape::RowWise,
        );
        assert_eq!(case.plan().warnings, []);
        let mut case = case;
        case.phases = 3;
        let plan = case.plan();
        assert_eq!(plan.warnings, [Warning::PhasesIgnored]);
        assert_eq!(plan.phases.len(), 1);
    }

    /// A cron rule that only counts is replayed with bins too: the widest grid
    /// every read is on, so the hours of a frequency (which deploys as a cron,
    /// #4687) cost what they cost as an interval.
    #[test]
    fn a_cron_rule_counts_in_the_widest_bins_its_reads_are_on() {
        let bin = |expression: &str, lookback: Duration, delay: Duration| {
            let mut counting = extracted(Schedule::Cron {
                expression: expression.into(),
                zone: "UTC".into(),
                lookback,
                delay,
                clock: Clock::Event,
            });
            counting.model.dedup = Dedup::None;
            let window = Window::new(ts("2026-12-01T00:00:00Z"), ts("2026-12-08T00:00:00Z"));
            let runs: Vec<Run> = counting
                .schedule
                .runs(&window.unwrap(), Duration::ZERO)
                .unwrap()
                .collect();
            bin_width(&counting, limits(), true, &runs)
        };
        let none = Duration::ZERO;
        assert_eq!(bin("0 * * * *", HOUR, none), Some(HOUR));
        assert_eq!(bin("*/45 * * * *", 45 * MIN, none), Some(15 * MIN));
        assert_eq!(bin("17 * * * *", HOUR, none), Some(MIN));
        assert_eq!(bin("30 */2 * * *", 2 * HOUR, none), Some(30 * MIN));
        // The read's length and its delay count as much as the run's time.
        assert_eq!(bin("0 * * * *", 65 * MIN, none), Some(5 * MIN));
        assert_eq!(bin("0 * * * *", HOUR, 10 * MIN), Some(10 * MIN));
        // Never wider than a day, and none without a run.
        assert_eq!(bin("0 0 * * *", 2 * DAY, none), Some(DAY));
        assert_eq!(bin("0 0 30 2 *", DAY, none), None);
        // A span off the second has no grid of whole seconds.
        assert_eq!(bin("0 * * * *", Duration::from_millis(1500), none), None);
    }

    #[test]
    fn phases_do_nothing_for_a_cron_rule() {
        let schedule = Schedule::Cron {
            expression: "0 9 * * *".into(),
            zone: "UTC".into(),
            lookback: DAY,
            delay: Duration::ZERO,
            clock: Clock::Event,
        };
        let mut case = Case::new(extracted(schedule), QueryShape::Aggregating);
        case.phases = 4;
        let plan = case.plan();
        assert_eq!(plan.phases.len(), 1);
        assert_eq!(plan.warnings, [Warning::PhasesIgnored]);
    }

    // ---- estimate and native ---------------------------------------------

    #[test]
    fn a_streaming_rule_is_estimated_from_one_search_in_chunks() {
        let plan = Case::new(streaming(), QueryShape::RowWise).plan();
        assert_eq!(plan.kind, PlanKind::Estimate);
        assert_eq!(plan.fidelity, Fidelity::Estimated);
        assert_eq!(plan.notes, [Note::Streaming]);
        assert_eq!(plan.runs, 0);
        assert_eq!(plan.chunks.len(), 14);
        assert_tiles_required(&plan);
        assert_eq!(plan.required.start, ts("2026-11-20T00:00:00Z"));
        assert_eq!(plan.queries.len(), 14);
        assert!(plan.queries.iter().all(|q| q.run.is_none()));
        assert_eq!(rows(&plan.queries[0]).clock, Clock::Ingest);
        assert_eq!(rows(&plan.queries[0]).span, plan.chunks[0]);
        assert_eq!(
            plan.phases,
            [Phase {
                anchor: Duration::ZERO,
                runs: vec![],
                population: 0,
                population_by_day: vec![],
                folded_runs: vec![]
            }]
        );
    }

    #[test]
    fn a_streaming_rule_reads_its_delay_before_the_window() {
        let case = Case::new(
            extracted(Schedule::Streaming {
                delay: 30 * MIN,
                clock: Clock::Event,
            }),
            QueryShape::RowWise,
        );
        let plan = case.plan();
        assert_eq!(plan.required.start, ts("2026-11-19T23:30:00Z"));
    }

    #[test]
    fn a_streaming_rule_past_the_cost_bound_searches_a_sample_of_chunks() {
        let mut case = Case::new(streaming(), QueryShape::RowWise);
        case.cap = 14;
        assert_eq!(case.plan().sample, None);
        case.cap = 13;
        let plan = case.plan();
        assert_eq!(plan.queries.len(), 13);
        assert_eq!(plan.chunks.len(), 13);
        assert_eq!(plan.notes, [Note::Sampled, Note::Streaming]);
        assert_eq!(plan.sample.as_ref().unwrap().population, 14);
    }

    fn native_case() -> Case {
        let mut case = Case::new(
            interval(5 * MIN, 5 * MIN, Duration::ZERO),
            QueryShape::Aggregating,
        );
        case.compiled = Json::Str("compiled rule".into());
        case.native_allowed = true;
        case.limits.native_chunk = Some(DAY);
        case
    }

    /// A rule on a data view carries a scope marker only the replay refuses
    /// (`DATA_VIEW_SCOPE_PREFIX`): where the tenant allows the preview the plan
    /// is native, and the marker is on no request.
    #[test]
    fn a_rule_on_a_data_view_still_plans_native_where_the_preview_is_allowed() {
        let mut case = native_case();
        case.extracted.scope = vec!["#data_view:dv-1".to_owned()];
        let plan = case.plan();
        assert_eq!(plan.kind, PlanKind::Native);
        assert_eq!(plan.fidelity, Fidelity::Native);
        assert!(
            plan.queries
                .iter()
                .all(|query| matches!(query.request, PlannedRequest::Native(_)))
        );
    }

    #[test]
    fn a_platform_with_a_native_plan_is_measured_natively_in_chunks() {
        let plan = native_case().plan();
        assert_eq!(plan.kind, PlanKind::Native);
        assert_eq!(plan.fidelity, Fidelity::Native);
        assert_eq!(plan.notes, []);
        // The vendor replays the schedule: no runs are enumerated.
        assert_eq!(plan.runs, 0);
        assert_eq!(plan.chunks.len(), 14);
        assert_eq!(plan.queries.len(), 14);
        for (index, query) in plan.queries.iter().enumerate() {
            let PlannedRequest::Native(request) = &query.request else {
                panic!("native");
            };
            assert_eq!(request.compiled, Json::Str("compiled rule".into()));
            assert_eq!(request.window, plan.chunks[index]);
            assert_eq!(
                request.window.start,
                plan.effective.from + DAY * u32::try_from(index).unwrap()
            );
            assert_eq!(
                request.invocation,
                Invocation {
                    chunk: u32::try_from(index).unwrap(),
                    of: 14
                }
            );
            assert_eq!(query.label, None);
        }
        assert_eq!(plan.chunks.first().unwrap().start, plan.effective.from);
        assert_eq!(plan.chunks.last().unwrap().end, plan.effective.to);
    }

    #[test]
    fn native_needs_the_platform_the_credential_and_a_compiled_rule() {
        let mut case = native_case();
        case.native_allowed = false;
        let plan = case.plan();
        assert_eq!(plan.kind, PlanKind::RunByRun);
        assert_eq!(plan.warnings, [Warning::NativeNotAllowed]);

        let mut case = native_case();
        case.limits.native_chunk = None;
        let plan = case.plan();
        assert_eq!(plan.kind, PlanKind::RunByRun);
        assert_eq!(plan.warnings, []);

        let mut case = native_case();
        case.compiled = Json::Null;
        assert_eq!(case.plan().kind, PlanKind::RunByRun);
    }

    #[test]
    fn native_wins_over_a_row_wise_shape_and_a_streaming_schedule() {
        let mut case = native_case();
        case.shape = QueryShape::RowWise;
        assert_eq!(case.plan().kind, PlanKind::Native);
        let mut case = native_case();
        case.extracted = streaming();
        let plan = case.plan();
        assert_eq!(plan.kind, PlanKind::Native);
        assert_eq!(plan.runs, 0);
    }

    #[test]
    fn native_chunks_past_the_cost_bound_are_sampled() {
        let mut case = native_case();
        case.cap = 14;
        let plan = case.plan();
        assert_eq!(plan.sample, None);
        assert_eq!(plan.fidelity, Fidelity::Native);
        case.cap = 13;
        let plan = case.plan();
        assert_eq!(plan.queries.len(), 13);
        assert_eq!(plan.fidelity, Fidelity::Estimated);
        assert_eq!(plan.notes, [Note::Sampled]);
        let PlannedRequest::Native(request) = &plan.queries[0].request else {
            panic!("native");
        };
        assert_eq!(request.invocation.of, 14);
    }

    // ---- retention and the effective window ---------------------------------

    #[test]
    fn the_retention_a_plan_needs_is_counted_back_from_now_to_the_first_read() {
        let mut case = per_run_case(HOUR);
        case.retention = Some(Duration::from_hours(30 * 24));
        let plan = case.plan();
        // From 2026-11-19T23:00 (one hour of lookback before the window) to
        // 2026-12-04T01:00: 13 days and 2 hours.
        assert_eq!(plan.retention_needed, Duration::from_hours(14 * 24 + 2));
        assert_eq!(plan.warnings, []);
        assert_eq!(plan.notes, []);
        assert!(!plan.incomplete);
    }

    #[test]
    fn a_lookback_longer_than_the_window_reaches_back_further() {
        let case = Case::new(
            interval(DAY, 20 * DAY, Duration::ZERO),
            QueryShape::Aggregating,
        );
        let plan = case.plan();
        assert_eq!(plan.required.start, ts("2026-10-31T00:00:00Z"));
        assert_eq!(plan.retention_needed, Duration::from_hours(34 * 24 + 1));
    }

    #[test]
    fn the_delay_counts_towards_what_is_needed() {
        let case = Case::new(interval(HOUR, HOUR, 5 * MIN), QueryShape::Aggregating);
        let plan = case.plan();
        assert_eq!(plan.required.start, ts("2026-11-19T22:55:00Z"));
    }

    #[test]
    fn retention_that_holds_the_first_read_exactly_does_not_clip_or_warn() {
        let mut case = per_run_case(HOUR);
        case.retention = Some(Duration::from_hours(14 * 24 + 2));
        let plan = case.plan();
        assert_eq!(plan.warnings, []);
        assert_eq!(plan.notes, []);
        assert_eq!(plan.effective, case.window);
    }

    #[test]
    fn retention_one_second_short_clips_the_window_and_warns() {
        let mut case = per_run_case(HOUR);
        let kept = Duration::from_hours(14 * 24 + 2) - Duration::from_secs(1);
        case.retention = Some(kept);
        let plan = case.plan();
        assert_eq!(
            plan.warnings,
            [Warning::RetentionExceeded {
                needed: Duration::from_hours(14 * 24 + 2),
                kept
            }]
        );
        assert_eq!(plan.notes, [Note::Clipped]);
        // The first hourly run whose read span is held: its time, not the instant
        // the data begins (00:00:01) plus the lead.
        assert_eq!(plan.effective.from, ts("2026-11-20T01:00:00Z"));
        assert_eq!(plan.effective.to, case.window.to);
        // Clipped is not a lower bound: the fidelity is as before.
        assert_eq!(plan.fidelity, Fidelity::Replayed);
        // The runs are those of the effective window.
        assert_eq!(plan.runs, 335);
    }

    #[test]
    fn the_retention_of_the_backtester_wins_over_the_blocks() {
        let mut case = per_run_case(HOUR);
        case.extracted.retention = Some(Duration::from_hours(5 * 24));
        assert_eq!(case.plan().notes, [Note::Clipped]);
        case.retention = Some(Duration::from_hours(60 * 24));
        assert_eq!(case.plan().notes, []);
    }

    #[test]
    fn an_effective_window_of_exactly_three_days_is_complete_and_just_under_is_not() {
        // The first run with its read span held is 2026-12-01T00:00:00Z
        // (3 days before the end of the window) when the platform keeps
        // 3 days and 2 hours (one hour of lookback, one of margin to now).
        let mut case = per_run_case(HOUR);
        case.retention = Some(Duration::from_hours(3 * 24 + 2));
        let plan = case.plan();
        assert_eq!(plan.effective.from, ts("2026-12-01T00:00:00Z"));
        assert_eq!(plan.effective.whole_days(), 3);
        assert!(!plan.incomplete);

        case.retention = Some(Duration::from_hours(3 * 24 + 2) - Duration::from_secs(1));
        let plan = case.plan();
        // The first run is at 01:00:00: 2 days and 23 hours, so 2 whole days.
        assert_eq!(plan.effective.from, ts("2026-12-01T01:00:00Z"));
        assert_eq!(plan.effective.whole_days(), 2);
        assert!(plan.incomplete);
    }

    #[test]
    fn a_window_of_one_day_is_incomplete_whatever_the_retention() {
        let plan = per_run_case(HOUR).days(1).plan();
        assert!(plan.incomplete);
        let plan = per_run_case(HOUR).days(3).plan();
        assert!(!plan.incomplete);
        let plan = per_run_case(HOUR).days(2).plan();
        assert!(plan.incomplete);
    }

    #[test]
    fn a_single_run_that_reads_more_than_is_kept_is_approximated_over_the_window() {
        let mut case = Case::new(
            interval(DAY, 30 * DAY, Duration::ZERO),
            QueryShape::Aggregating,
        );
        case.retention = Some(20 * DAY);
        let plan = case.plan();
        assert_eq!(plan.notes, [Note::RetentionLimit]);
        assert_eq!(plan.fidelity, Fidelity::Estimated);
        assert_eq!(plan.effective, case.window);
        assert_eq!(plan.required.start, ts("2026-11-14T01:00:00Z"));
        assert_eq!(plan.runs, 14);
        assert_eq!(
            plan.warnings,
            [
                Warning::RetentionExceeded {
                    needed: since(case.now, ts("2026-10-21T00:00:00Z")),
                    kept: 20 * DAY
                },
                Warning::EveryOverAnHour
            ]
        );
        // One that reads exactly what is kept has no run with its whole span:
        // the same approximation, not an empty window.
        case.retention = Some(30 * DAY);
        let plan = case.plan();
        assert_eq!(plan.notes, [Note::RetentionLimit]);
        assert_eq!(plan.effective, case.window);
        assert_eq!(plan.runs, 14);
        // One day more than a run reads: the window really is clipped. The one
        // daily run after the data begins (12-03T01:00) is at the window's end,
        // outside it: no run has its whole span, so the window is empty, from
        // the end.
        case.retention = Some(31 * DAY);
        let plan = case.plan();
        assert_eq!(plan.notes, [Note::Clipped]);
        assert_eq!(plan.effective.from, ts("2026-12-04T00:00:00Z"));
        assert_eq!(plan.effective.to, case.window.to);
        assert_eq!(plan.runs, 0);
        assert!(plan.incomplete);
    }

    // ---- time-relative text -----------------------------------------------

    fn relative_case() -> Case {
        let mut case = Case::new(interval(HOUR, HOUR, Duration::ZERO), QueryShape::RowWise);
        case.queries[0].text = "T | where t > ago(1h)".into();
        case.time_relative = |text| text.contains("ago(");
        case.cap = 1_000;
        case
    }

    #[test]
    fn a_row_wise_query_that_reads_the_clock_is_not_folded() {
        let mut case = relative_case();
        case.rebase = |text, now| {
            Ok(Rebase::Rewritten {
                text: format!("{text} @ {now}"),
                substitutions: 1,
            })
        };
        let plan = case.plan();
        assert_eq!(plan.kind, PlanKind::RunByRun);
        assert_eq!(plan.fidelity, Fidelity::Replayed);
        assert_eq!(plan.notes, []);
        let first = rows(&plan.queries[0]);
        assert_eq!(first.text, "T | where t > ago(1h) @ 2026-11-20T00:00:00Z");
        let second = rows(&plan.queries[1]);
        assert_eq!(second.text, "T | where t > ago(1h) @ 2026-11-20T01:00:00Z");
    }

    #[test]
    fn time_functions_that_cannot_be_rebased_are_replayed_as_written_and_estimated() {
        for error in [
            NotRebasable::Unsupported,
            NotRebasable::Shadowed,
            NotRebasable::Malformed,
            NotRebasable::Generator,
        ] {
            let mut case = relative_case();
            case.rebase = |_, _| Err(NotRebasable::Shadowed);
            if error != NotRebasable::Shadowed {
                case.rebase = match error {
                    NotRebasable::Unsupported => |_, _| Err(NotRebasable::Unsupported),
                    NotRebasable::Malformed => |_, _| Err(NotRebasable::Malformed),
                    _ => |_, _| Err(NotRebasable::Generator),
                };
            }
            let plan = case.plan();
            assert_eq!(plan.notes, [Note::TimeRelativeQuery], "{error:?}");
            assert_eq!(plan.fidelity, Fidelity::Estimated, "{error:?}");
            assert_eq!(rows(&plan.queries[0]).text, "T | where t > ago(1h)");
        }
    }

    #[test]
    fn a_job_parameter_instant_sends_the_text_as_it_is_without_a_note() {
        let mut case = relative_case();
        case.rebase = |_, _| Ok(Rebase::JobParameter);
        case.cap = 1_000;
        let plan = case.plan();
        assert_eq!(plan.notes, []);
        assert_eq!(plan.fidelity, Fidelity::Replayed);
        assert_eq!(rows(&plan.queries[3]).text, "T | where t > ago(1h)");
    }

    #[test]
    fn a_query_that_does_not_read_the_clock_is_not_rebased() {
        let mut case = relative_case();
        case.queries[0].text = "T | where t > startofday(now)".into();
        case.time_relative = |_| false;
        case.rebase = |_, _| Err(NotRebasable::Generator);
        let plan = case.plan();
        assert_eq!(plan.kind, PlanKind::Folded);
        assert_eq!(plan.notes, []);
    }

    #[test]
    fn one_sub_query_that_cannot_be_rebased_marks_the_whole_plan() {
        let mut case = relative_case().labeled(&["a", "b"]);
        case.queries[1].text = "T | where t > ago(1h) | where b".into();
        case.rebase = |text, _| {
            if text.ends_with(" b") || text.ends_with("| where b") {
                Err(NotRebasable::Shadowed)
            } else {
                Ok(Rebase::JobParameter)
            }
        };
        case.queries[0].text = "T | where t > ago(1h)".into();
        let plan = case.plan();
        assert_eq!(plan.notes, [Note::TimeRelativeQuery]);
    }

    // ---- appended search, sources ------------------------------------------

    #[test]
    fn the_blocks_appended_search_is_part_of_every_replayed_text() {
        let mut case = per_run_case(HOUR).days(1);
        case.extracted.append_search = Some("where count > 5".into());
        let plan = case.plan();
        assert_eq!(
            rows(&plan.queries[0]).text,
            "T | where X\n| where count > 5"
        );
        let mut folded = folded_case().days(1);
        folded.extracted.append_search = Some("where count > 5".into());
        let plan = folded.plan();
        assert_eq!(
            rows_or_bins_text(&plan.queries[0]),
            "T | where X\n| where count > 5"
        );
        assert_eq!(
            rows_or_bins_text(plan.queries.last().unwrap()),
            "T | where X\n| where count > 5"
        );
        let mut streaming = Case::new(streaming(), QueryShape::RowWise).days(1);
        streaming.extracted.append_search = Some("where n > 1".into());
        assert_eq!(
            rows(&streaming.plan().queries[0]).text,
            "T | where X\n| where n > 1"
        );
    }

    #[test]
    fn a_rule_with_no_appended_search_is_sent_as_it_is() {
        assert_eq!(
            replayed_text(&interval(HOUR, HOUR, Duration::ZERO), "T | where X"),
            "T | where X"
        );
    }

    #[test]
    fn the_events_of_each_queries_sources_are_counted_over_the_effective_window() {
        let mut case = per_run_case(HOUR).labeled(&["a", "b"]).days(1);
        case.source = |text| {
            text.ends_with('a')
                .then(|| SourceFilter::new(["SecurityEvent"], "SecurityEvent | count"))
        };
        let plan = case.plan();
        let sources: Vec<&PlannedQuery> = plan
            .queries
            .iter()
            .filter(|query| matches!(query.request, PlannedRequest::Source(_)))
            .collect();
        assert_eq!(sources.len(), 1);
        assert_eq!(sources[0].label.as_deref(), Some("a"));
        let PlannedRequest::Source(request) = &sources[0].request else {
            panic!("source");
        };
        assert_eq!(request.filter.sources, ["SecurityEvent"]);
        assert_eq!(request.span.start, plan.effective.from);
        assert_eq!(request.span.end, plan.effective.to);
        assert_eq!(request.language, LanguageId::Kql);
        assert!(sources[0].run.is_none());
    }

    /// The sources the block names reach every request the plan sends: the
    /// bins, the rows of the self-check and the data-presence count.
    #[test]
    fn the_blocks_scope_is_on_every_request_and_empty_when_it_names_none() {
        let scopes = |plan: &Plan| -> Vec<Vec<String>> {
            plan.queries
                .iter()
                .map(|query| match &query.request {
                    PlannedRequest::Rows(rows) => rows.scope.clone(),
                    PlannedRequest::Bins(bins) => bins.scope.clone(),
                    PlannedRequest::Source(source) => source.scope.clone(),
                    PlannedRequest::Native(_) => panic!("no native plan"),
                })
                .collect()
        };
        let source: fn(&str) -> Option<SourceFilter> =
            |_| Some(SourceFilter::new(["a"], "a | count"));
        let mut named = folded_case();
        named.source = source;
        named.extracted.scope = vec!["logs-*".to_owned(), "b-*".to_owned()];
        let plan = named.plan();
        let kinds: Vec<&str> = plan
            .queries
            .iter()
            .map(|query| match &query.request {
                PlannedRequest::Rows(_) => "rows",
                PlannedRequest::Bins(_) => "bins",
                PlannedRequest::Source(_) => "source",
                PlannedRequest::Native(_) => "native",
            })
            .collect();
        assert!(
            ["rows", "bins", "source"]
                .iter()
                .all(|kind| kinds.contains(kind))
        );
        let want = vec!["logs-*".to_owned(), "b-*".to_owned()];
        assert!(scopes(&plan).iter().all(|scope| *scope == want));
        let mut none = folded_case();
        none.source = source;
        assert!(scopes(&none.plan()).iter().all(Vec::is_empty));
    }

    fn source_requests(plan: &Plan) -> Vec<(&SourceRequest, Option<&str>)> {
        plan.queries
            .iter()
            .filter_map(|query| match &query.request {
                PlannedRequest::Source(request) => Some((request, query.label.as_deref())),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn a_rule_whose_block_names_the_source_and_whose_query_does_not_is_counted_from_its_scope() {
        // Graylog: the streams are in the block, the Lucene query names none.
        let mut case = per_run_case(HOUR).days(1);
        case.extracted.scope = vec!["streamA".to_owned(), "streamB".to_owned()];
        let plan = case.plan();
        let sources = source_requests(&plan);
        assert_eq!(sources.len(), 1);
        let (request, label) = sources[0];
        assert_eq!(request.origin, SourceOrigin::Scope);
        assert_eq!(request.scope, ["streamA", "streamB"]);
        assert_eq!(request.filter, SourceFilter::default());
        assert_eq!(label, None);
        assert_eq!(request.span.start, plan.effective.from);
        assert_eq!(request.span.end, plan.effective.to);
        // The same query with no scope, as it always was: no count, unknown.
        assert_eq!(source_requests(&per_run_case(HOUR).days(1).plan()), []);
    }

    #[test]
    fn an_elastic_index_in_the_block_is_counted_even_when_the_query_names_a_source() {
        // Both name one: the block's wins (deploy sends it), and the query adds
        // its own source filter to the count.
        let mut case = per_run_case(HOUR).days(1);
        case.source = |_| Some(SourceFilter::new(["from-the-query"], "event.dataset:auth"));
        case.extracted.scope = vec!["logs-*".to_owned()];
        let plan = case.plan();
        let sources = source_requests(&plan);
        assert_eq!(sources.len(), 1);
        let (request, _) = sources[0];
        assert_eq!(request.origin, SourceOrigin::Scope);
        assert_eq!(request.scope, ["logs-*"]);
        assert_eq!(request.filter.count_query, "event.dataset:auth");
        // With no scope the query's source is the one counted.
        case.extracted.scope = Vec::new();
        let plan = case.plan();
        let sources = source_requests(&plan);
        assert_eq!(sources[0].0.origin, SourceOrigin::Query);
        assert_eq!(sources[0].0.filter.sources, ["from-the-query"]);
        assert!(sources[0].0.scope.is_empty());
    }

    #[test]
    fn sub_queries_that_ask_the_same_scope_count_ask_it_once() {
        let mut case = per_run_case(HOUR).labeled(&["a", "b"]).days(1);
        case.extracted.scope = vec!["streamA".to_owned()];
        let plan = case.plan();
        assert_eq!(source_requests(&plan).len(), 1);
        // Different source filters are different counts.
        case.source = |text| {
            Some(SourceFilter::new(
                Vec::<String>::new(),
                format!("count {}", text.len()),
            ))
        };
        case.queries[1].text.push_str(" longer");
        assert_eq!(source_requests(&case.plan()).len(), 2);
    }

    #[test]
    fn a_native_plan_on_a_data_view_asks_for_no_count_and_a_replay_asks_it_resolved_by_the_executor()
     {
        let mut native = native_case();
        native.source = |_| Some(SourceFilter::new(["x"], "x | count"));
        native.extracted.scope = vec!["#data_view:dv-1".to_owned()];
        assert_eq!(source_requests(&native.plan()), []);
        // A pattern with a `#` elsewhere is not the marker.
        native.extracted.scope = vec!["a#data_view:b".to_owned()];
        assert_eq!(source_requests(&native.plan()).len(), 1);
        // A replay carries the marker: the executor resolves it to the view's
        // indices on every request, the count's included.
        let mut replay = per_run_case(HOUR).days(1);
        replay.source = |_| Some(SourceFilter::new(["x"], "x | count"));
        replay.extracted.scope = vec!["#data_view:dv-1".to_owned()];
        let plan = replay.plan();
        let sources = source_requests(&plan);
        assert_eq!(sources.len(), 1);
        assert_eq!(sources[0].0.origin, SourceOrigin::Scope);
        assert_eq!(sources[0].0.scope, ["#data_view:dv-1"]);
    }

    #[test]
    fn a_rule_that_reads_the_tenants_default_asks_for_that_count() {
        let mut case = per_run_case(HOUR).days(1);
        case.extracted.reads_tenant_default = true;
        let plan = case.plan();
        let sources = source_requests(&plan);
        assert_eq!(sources.len(), 1);
        let (request, label) = sources[0];
        assert_eq!(request.origin, SourceOrigin::TenantDefault);
        assert!(request.scope.is_empty());
        assert_eq!(request.filter, SourceFilter::default());
        assert_eq!(label, None);
        assert_eq!(request.span.start, plan.effective.from);
        assert_eq!(request.span.end, plan.effective.to);
        // Identical sub-query counts are asked once.
        let mut labeled = per_run_case(HOUR).labeled(&["a", "b"]).days(1);
        labeled.extracted.reads_tenant_default = true;
        assert_eq!(source_requests(&labeled.plan()).len(), 1);
        // A native plan asks for it too: the tenant's default needs no
        // resolving.
        let mut native = native_case();
        native.extracted.reads_tenant_default = true;
        assert_eq!(source_requests(&native.plan()).len(), 1);
    }

    #[test]
    fn the_tenants_default_is_asked_only_where_the_rule_names_no_source_at_all() {
        // A rule that does not say it reads the default asks for nothing.
        assert_eq!(source_requests(&per_run_case(HOUR).days(1).plan()), []);
        // The query's own source is the one counted, as before.
        let mut named = per_run_case(HOUR).days(1);
        named.extracted.reads_tenant_default = true;
        named.source = |_| Some(SourceFilter::new(["x"], "x | count"));
        let plan = named.plan();
        let sources = source_requests(&plan);
        assert_eq!(sources.len(), 1);
        assert_eq!(sources[0].0.origin, SourceOrigin::Query);
        // The block's scope beats the default.
        let mut scoped = per_run_case(HOUR).days(1);
        scoped.extracted.reads_tenant_default = true;
        scoped.extracted.scope = vec!["logs-*".to_owned()];
        let plan = scoped.plan();
        let sources = source_requests(&plan);
        assert_eq!(sources.len(), 1);
        assert_eq!(sources[0].0.origin, SourceOrigin::Scope);
    }

    #[test]
    fn an_unscoped_rule_whose_query_names_no_source_still_gets_no_count() {
        // Never a count of 0 where nothing can be counted.
        let plan = per_run_case(HOUR).labeled(&["a", "b"]).days(1).plan();
        assert_eq!(source_requests(&plan), []);
    }

    #[test]
    fn a_query_whose_sources_cannot_be_told_adds_no_count() {
        let plan = per_run_case(HOUR).days(1).plan();
        assert!(
            plan.queries
                .iter()
                .all(|query| !matches!(query.request, PlannedRequest::Source(_)))
        );
    }

    // ---- determinism --------------------------------------------------------

    #[test]
    fn two_plans_of_one_rule_over_one_window_are_identical() {
        let mut case = per_run_case(5 * MIN);
        case.cap = 100;
        assert_eq!(case.plan(), case.plan());
        let mut folded = folded_case();
        folded.cap = 100;
        assert_eq!(folded.plan(), folded.plan());
    }

    #[test]
    fn another_rule_or_another_window_samples_other_runs() {
        let mut case = per_run_case(5 * MIN);
        case.cap = 100;
        let base = case.plan();
        case.uuid = "6f1c2a3e-0000-4000-8000-000000000002".into();
        let other_rule = case.plan();
        assert_ne!(
            base.sample.as_ref().unwrap().picked,
            other_rule.sample.as_ref().unwrap().picked
        );
        assert_eq!(base.sample.as_ref().unwrap().picked.len(), 100);
        assert_eq!(other_rule.sample.as_ref().unwrap().picked.len(), 100);
        case.uuid = "6f1c2a3e-0000-4000-8000-000000000001".into();
        let case = case.days(13);
        assert_ne!(
            base.sample.unwrap().picked,
            case.plan().sample.unwrap().picked
        );
    }

    // ---- the real runs, until issue 04 fills them -----------------------------

    #[test]
    fn a_streaming_rule_needs_no_runs_so_the_real_planner_answers() {
        let extracted = streaming();
        let window = Window::ending_before(ts("2026-12-04T01:00:00Z"), 14);
        let queries = [LabeledText {
            label: None,
            text: "T | where X".into(),
        }];
        let input = PlanInput {
            extracted: &extracted,
            queries: &queries,
            language: LanguageId::Kql,
            shape: QueryShape::Unknown,
            compiled: &Json::Null,
            rule_uuid: "u",
            window: &window,
            now: ts("2026-12-04T01:00:00Z"),
            limits: limits(),
            max_queries_per_rule: 200,
            phases: 1,
            retention: None,
            native_allowed: false,
        };
        let plan = plan(&input).unwrap();
        assert_eq!(plan.kind, PlanKind::Estimate);
    }

    #[test]
    fn the_shape_of_several_queries_is_the_least_row_wise_of_them() {
        let row = "T | where a == 1".to_owned();
        let agg = "T | summarize count() by a".to_owned();
        assert_eq!(
            shape_of(LanguageId::Kql, std::slice::from_ref(&row)),
            QueryShape::RowWise
        );
        assert_eq!(
            shape_of(LanguageId::Kql, &[row.clone(), agg.clone()]),
            QueryShape::Aggregating
        );
        assert_eq!(
            shape_of(LanguageId::Kql, &[agg, row.clone()]),
            QueryShape::Aggregating
        );
        // A language with no classification is unknown, which is not row-wise.
        assert_eq!(
            shape_of(LanguageId::Yara, std::slice::from_ref(&row)),
            QueryShape::Unknown
        );
        assert_eq!(shape_of(LanguageId::Kql, &[]), QueryShape::RowWise);
    }

    // ---- population and the fallback ----------------------------------------

    #[test]
    fn each_phase_holds_its_population_before_sampling() {
        let plan = folded_case().plan();
        assert_eq!(plan.phases[0].population, 4032);
        assert_eq!(plan.phases[0].runs.len(), 3);
        let mut case = per_run_case(5 * MIN);
        case.cap = 100;
        let plan = case.plan();
        assert_eq!(plan.phases[0].population, 4032);
        assert_eq!(plan.phases[0].runs.len(), 100);
        let mut case = per_run_case(6 * HOUR);
        case.phases = 3;
        let plan = case.plan();
        assert!(plan.phases.iter().all(|phase| phase.population == 56));
        let plan = Case::new(streaming(), QueryShape::RowWise).plan();
        assert_eq!(plan.phases[0].population, 0);
        assert_eq!(native_case().plan().phases[0].population, 0);
    }

    #[test]
    fn a_phases_population_by_day_sums_to_its_population() {
        let plan = folded_case().plan();
        assert_eq!(plan.phases[0].population_by_day, vec![288; 14]);
        let plan = per_run_case(6 * HOUR).plan();
        assert_eq!(plan.phases[0].population_by_day, vec![4; 14]);
        // Sampling does not change it.
        let mut case = per_run_case(5 * MIN);
        case.cap = 50;
        let plan = case.plan();
        assert_eq!(plan.phases[0].population_by_day, vec![288; 14]);
        // A window clipped to the middle of a day starts with a partial one.
        let mut case = per_run_case(HOUR);
        case.retention = Some(Duration::from_hours(3 * 24 + 10));
        let plan = case.plan();
        let days = &plan.phases[0].population_by_day;
        assert_eq!(days.len(), plan.effective.days() as usize);
        assert!(
            days[0] < 24 && days[1..].iter().all(|n| *n == 24),
            "{days:?}"
        );
        for phase in &plan.phases {
            assert_eq!(
                phase.population_by_day.iter().sum::<u32>(),
                phase.population
            );
        }
        // No runs enumerated, no days.
        assert_eq!(
            native_case().plan().phases[0].population_by_day,
            Vec::<u32>::new()
        );
        let streaming = Case::new(streaming(), QueryShape::RowWise).plan();
        assert_eq!(streaming.phases[0].population_by_day, Vec::<u32>::new());
    }

    #[test]
    fn each_phases_days_sum_to_its_population_whatever_the_anchor() {
        let mut case = per_run_case(6 * HOUR);
        case.phases = 4;
        for phase in &case.plan().phases {
            assert_eq!(
                phase.population_by_day.iter().sum::<u32>(),
                phase.population
            );
            assert_eq!(phase.population_by_day.len(), 14);
        }
    }

    #[test]
    fn a_folded_plan_carries_the_run_by_run_plan_it_falls_back_to() {
        let plan = folded_case().plan();
        let fallback = plan.fallback.as_ref().unwrap();
        assert_eq!(fallback.kind, PlanKind::RunByRun);
        assert_eq!(fallback.fallback, None);
        assert_eq!(fallback.runs, 4032);
        // 4032 runs under a cap of 200: sampled.
        assert_eq!(fallback.notes, [Note::Sampled]);
        assert_eq!(fallback.queries.len(), 200);
        assert!(fallback.queries.iter().all(|query| query.run.is_some()));
        assert_eq!(fallback.phases[0].population, 4032);
        // The folded plan itself is unchanged by it.
        assert_eq!(plan.kind, PlanKind::Folded);
        assert_eq!(plan.fidelity, Fidelity::Replayed);
    }

    #[test]
    fn the_fallback_is_not_sampled_when_the_runs_fit_the_cost_bound() {
        let mut case = Case::new(interval(HOUR, HOUR, Duration::ZERO), QueryShape::RowWise);
        case.cap = 1_000;
        let plan = case.plan();
        let fallback = plan.fallback.unwrap();
        assert_eq!(fallback.notes, []);
        assert_eq!(fallback.queries.len(), 336);
        assert_eq!(fallback.fidelity, Fidelity::Replayed);
    }

    #[test]
    fn only_a_folded_or_a_native_plan_has_a_fallback() {
        assert_eq!(per_run_case(HOUR).plan().fallback, None);
        assert_eq!(
            Case::new(streaming(), QueryShape::RowWise).plan().fallback,
            None
        );
        // A native plan's is the replay the rule would have had without the
        // platform's own engine, for a tenant that refuses it for privilege.
        let native = native_case().plan();
        let replay = native.fallback.as_ref().expect("a native plan's replay");
        assert_ne!(replay.kind, PlanKind::Native);
        assert_ne!(replay.fidelity, Fidelity::Native);
        assert_eq!(replay.effective, native.effective);
        let mut case = folded_case();
        case.cap = 14;
        assert_eq!(case.plan().fallback, None);
    }

    // ---- review: native, streaming, limits ----------------------------------

    #[test]
    fn a_native_plan_does_not_enumerate_the_runs() {
        let mut case = native_case();
        case.no_runs = true;
        let plan = case.plan();
        assert_eq!(plan.kind, PlanKind::Native);
        assert_eq!(plan.queries.len(), 14);
        // Every other kind needs them, and says so when they are not modelled.
        let mut case = per_run_case(HOUR);
        case.no_runs = true;
        assert_eq!(case.try_plan(), Err(NotModelled::new("schedule::runs")));
    }

    #[test]
    fn native_windows_are_cut_at_midnights_and_then_every_native_chunk() {
        let mut case = native_case().days(2);
        case.limits.native_chunk = Some(5 * HOUR);
        let plan = case.plan();
        // Per day: 00-05, 05-10, 10-15, 15-20, 20-24.
        assert_eq!(plan.chunks.len(), 10);
        assert_eq!(plan.chunks[4].start, case.window.from + 20 * HOUR);
        assert_eq!(plan.chunks[4].end, case.window.from + DAY);
        assert_eq!(plan.chunks[5].start, case.window.from + DAY);
        assert_tiles_window(&plan);
        let mut whole = native_case();
        whole.limits.native_chunk = Some(3 * DAY);
        assert_eq!(whole.plan().chunks.len(), 5); // 3-day windows rounded to 3 days: 4 x 3 + 2
    }

    fn assert_tiles_window(plan: &Plan) {
        assert_eq!(plan.chunks.first().unwrap().start, plan.effective.from);
        assert_eq!(plan.chunks.last().unwrap().end, plan.effective.to);
        for pair in plan.chunks.windows(2) {
            assert_eq!(pair[0].end, pair[1].start);
        }
    }

    #[test]
    fn a_streaming_rule_that_reads_the_clock_is_noted_and_warned() {
        let mut case = Case::new(streaming(), QueryShape::RowWise);
        case.queries[0].text = "T | where t > ago(1h)".into();
        case.time_relative = |text| text.contains("ago(");
        case.rebase = |_, _| panic!("a streaming search has no run to rebase on");
        let plan = case.plan();
        assert_eq!(plan.kind, PlanKind::Estimate);
        assert_eq!(plan.notes, [Note::Streaming, Note::TimeRelativeQuery]);
        assert_eq!(plan.fidelity, Fidelity::Estimated);
        assert_eq!(plan.warnings, [Warning::StreamingReadsTheClock]);
        assert_eq!(rows(&plan.queries[0]).text, "T | where t > ago(1h)");
        // One that does not is not warned.
        let quiet = Case::new(streaming(), QueryShape::RowWise).plan();
        assert_eq!(quiet.warnings, []);
        assert_eq!(quiet.notes, [Note::Streaming]);
    }

    #[test]
    fn a_query_of_unknown_shape_that_reads_the_clock_is_replayed_per_run_as_written() {
        let mut case = Case::new(interval(HOUR, HOUR, Duration::ZERO), QueryShape::Unknown);
        case.queries[0].text = "T | where t > ago(1h)".into();
        case.time_relative = |text| text.contains("ago(");
        case.rebase = |_, _| Err(NotRebasable::Unsupported);
        case.cap = 1_000;
        let plan = case.plan();
        assert_eq!(plan.kind, PlanKind::RunByRun);
        assert_eq!(plan.notes, [Note::TimeRelativeQuery]);
        assert_eq!(plan.fidelity, Fidelity::Estimated);
        assert!(
            plan.queries
                .iter()
                .all(|query| rows(query).text == "T | where t > ago(1h)")
        );
    }

    #[test]
    fn more_phases_than_the_limit_are_cut_to_it() {
        let mut case = per_run_case(6 * HOUR).days(1);
        case.phases = MAX_PHASES;
        let plan = case.plan();
        assert_eq!(plan.phases.len(), 60);
        assert_eq!(plan.warnings, []);
        case.phases = MAX_PHASES + 1;
        let plan = case.plan();
        assert_eq!(plan.phases.len(), 60);
        assert_eq!(plan.warnings, [Warning::PhasesLimited]);
        case.phases = u32::MAX;
        assert_eq!(case.plan().phases.len(), 60);
    }

    #[test]
    fn a_cost_bound_below_one_run_sends_nothing_and_is_incomplete() {
        // Three sub-queries need 3 queries a run: a cap of 2 fits none.
        let mut case = per_run_case(HOUR).labeled(&["a", "b", "c"]);
        case.cap = 2;
        let plan = case.plan();
        assert_eq!(plan.queries, []);
        assert_eq!(plan.warnings, [Warning::CostBoundTooLow]);
        assert!(plan.incomplete);
        assert_eq!(plan.phases[0].runs, []);
        assert_eq!(plan.phases[0].population, 336);
        // A cap of 3 fits one run of them.
        case.cap = 3;
        let plan = case.plan();
        assert_eq!(plan.queries.len(), 3);
        assert_eq!(plan.warnings, []);
        assert!(!plan.incomplete);
        // And a cap of 0 fits nothing for a native or streaming plan too.
        let mut native = native_case();
        native.cap = 0;
        let plan = native.plan();
        assert_eq!(plan.queries, []);
        assert_eq!(plan.warnings, [Warning::CostBoundTooLow]);
        let mut streaming = Case::new(streaming(), QueryShape::RowWise);
        streaming.cap = 0;
        assert_eq!(streaming.plan().warnings, [Warning::CostBoundTooLow]);
    }

    #[test]
    fn a_platform_that_cuts_the_span_to_nothing_sends_nothing_and_is_incomplete() {
        let mut case = Case::new(streaming(), QueryShape::RowWise);
        case.limits.max_span = Duration::from_nanos(1);
        let plan = case.plan();
        assert_eq!(plan.queries, []);
        assert_eq!(plan.warnings, [Warning::SpanTooFine]);
        assert!(plan.incomplete);
        let mut native = native_case();
        native.limits.native_chunk = Some(Duration::from_nanos(1));
        let plan = native.plan();
        assert_eq!(plan.queries, []);
        assert_eq!(plan.warnings, [Warning::SpanTooFine]);
    }

    #[test]
    fn extreme_durations_do_not_overflow() {
        let huge = Duration::from_secs(u64::MAX / 4);
        let case = Case::new(interval(HOUR, huge, huge), QueryShape::Aggregating);
        let plan = case.plan();
        assert_eq!(plan.kind, PlanKind::RunByRun);
        let case = Case::new(interval(HOUR, huge, huge), QueryShape::RowWise);
        let _ = case.plan();
        let mut with_retention = Case::new(interval(HOUR, huge, huge), QueryShape::RowWise);
        with_retention.retention = Some(huge);
        let _ = with_retention.plan();
    }

    mod property {
        use proptest::prelude::*;

        use super::*;

        proptest! {
            #![proptest_config(ProptestConfig::with_cases(48))]

            /// A plan never sends more than `max_queries_per_rule` (plus a folded
            /// plan's self-check), whatever the window, the cap and the number of
            /// sub-queries, and the folded or per-run choice does not change that.
            #[test]
            fn the_bound_holds(
                days in prop_oneof![Just(1_u32), Just(14), Just(90)],
                cap in 0_u32..400,
                labels in 1_usize..4,
                every in prop_oneof![Just(5_u64), Just(60), Just(360)],
                folded in any::<bool>(),
            ) {
                let names = ["a", "b", "c"];
                let shape = if folded { QueryShape::RowWise } else { QueryShape::Aggregating };
                let mut case = Case::new(
                    interval(Duration::from_mins(every), Duration::from_mins(every), Duration::ZERO),
                    shape,
                )
                .labeled(&names[..labels])
                .days(days);
                case.cap = cap;
                let plan = case.plan();
                let allowed = cap as usize
                    + if plan.kind == PlanKind::Folded { SELF_CHECK_RUNS * labels } else { 0 };
                prop_assert!(
                    not_sources(&plan).len() <= allowed,
                    "{:?}: {} queries of {allowed}", plan.kind, plan.queries.len()
                );
                if let Some(fallback) = &plan.fallback {
                    prop_assert!(not_sources(fallback).len() <= cap as usize);
                }
            }

            /// The chunks of a folded plan tile its span exactly.
            #[test]
            fn a_folded_plans_chunks_tile_its_span(
                days in 1_u32..60,
                max_span_hours in 1_u64..200,
            ) {
                let mut case = folded_case().days(days);
                case.cap = 100_000;
                case.limits.max_span = Duration::from_hours(max_span_hours);
                let plan = case.plan();
                prop_assert_eq!(plan.kind, PlanKind::Folded);
                prop_assert_eq!(plan.chunks.first().unwrap().start, plan.required.start);
                prop_assert_eq!(plan.chunks.last().unwrap().end, plan.required.end);
                for pair in plan.chunks.windows(2) {
                    prop_assert_eq!(pair[0].end, pair[1].start);
                }
            }
        }
    }

    /// A planned query carries what the executor sends, the sub-query it is and
    /// the run it replays.
    #[test]
    fn a_planned_query_holds_its_request_label_and_run() {
        let span = TimeWindow {
            start: ts("2026-12-01T00:00:00Z"),
            end: ts("2026-12-02T00:00:00Z"),
        };
        let query = PlannedQuery {
            request: PlannedRequest::Rows(RowsRequest {
                scope: Vec::new(),
                text: "T | where X".into(),
                language: LanguageId::Kql,
                span,
                columns: vec!["host".into()],
                chunk_hint: None,
                clock: Clock::Event,
            }),
            label: Some("step-2".into()),
            run: Some((1, 7)),
        };
        assert_eq!(rows(&query).text, "T | where X");
        assert_eq!(rows(&query).columns, ["host"]);
        assert_eq!(query.label.as_deref(), Some("step-2"));
        assert_eq!(query.run, Some((1, 7)));
        assert_ne!(
            query,
            PlannedQuery {
                run: None,
                ..query.clone()
            }
        );
    }
}
