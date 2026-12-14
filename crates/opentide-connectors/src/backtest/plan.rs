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

use opentide_compile::Json;
use opentide_compile::backtest::{Extracted, Fidelity, NotModelled, Note, PlanKind, Run, Window};
use opentide_core::LanguageId;

use super::{BinsRequest, Limits, NativeRequest, RowsRequest, SourceRequest};
use crate::connector::TimeWindow;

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
    /// The compiled rule as a deploy sends it to this tenant, for a native plan.
    pub compiled: &'a Json,
    /// The window to measure.
    pub window: &'a Window,
    /// The platform's bounds.
    pub limits: Limits,
    /// `[backtest] max_queries_per_rule`.
    pub max_queries_per_rule: u32,
    /// `--phases N`: how many anchors the runs are enumerated at; 1 by default.
    pub phases: u32,
    /// How long the tenant keeps its data, where known.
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

/// The runs of one anchor.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Phase {
    /// The anchor the runs are enumerated at ([`Schedule::runs`](opentide_compile::backtest::Schedule::runs)).
    pub anchor: Duration,
    /// The runs the window holds at that anchor (empty for a streaming rule),
    /// sampled past the cost bound.
    pub runs: Vec<Run>,
    /// How many runs the window holds at that anchor before sampling: more
    /// than `runs.len()` when they were sampled, and then the executor
    /// extrapolates (`0` for a phase that states none: not sampled).
    pub population: u32,
    /// The runs of each UTC day of the window before sampling, one entry per
    /// day from the window's first, in order; `population` is their sum. Empty
    /// where the planner does not give them: the executor then spreads
    /// `population` evenly over the days, an approximation that errs high.
    pub population_by_day: Vec<u32>,
}

/// The plan for one rule on one tenant: what `--plan` prints and the executor
/// runs.
#[derive(Debug, Clone, PartialEq)]
pub struct Plan {
    /// Which of the four plans.
    pub kind: PlanKind,
    /// The fidelity it is expected to reach.
    pub fidelity: Fidelity,
    /// One phase per anchor.
    pub phases: Vec<Phase>,
    /// The queries it would send.
    pub queries: Vec<PlannedQuery>,
    /// The data span it needs, from the first run's read span to the end.
    pub required: TimeWindow,
    /// The notes the plan already implies (`sampled`, `streaming`,
    /// `time_relative_query`, `retention_limit`).
    pub notes: Vec<Note>,
    /// For a folded plan: the run-by-run plan the executor measures instead
    /// when the self-check disagrees (sampled past the cost bound), with the
    /// note `self_check_mismatch`.
    pub fallback: Option<Box<Plan>>,
}

/// The plan for `input`.
///
/// Not modelled yet: issue 07 fills it.
pub fn plan(input: &PlanInput<'_>) -> Result<Plan, NotModelled> {
    let _ = input;
    Err(NotModelled::new("backtest::plan"))
}

#[cfg(test)]
mod tests {
    use opentide_compile::backtest::{AlertModel, Clock, Schedule};

    use super::*;

    fn limits() -> Limits {
        Limits {
            max_span: Duration::from_hours(24),
            max_rows: 500_000,
            native_chunk: None,
            concurrency: 5,
            per_minute: None,
            request_timeout: Duration::from_secs(60),
        }
    }

    #[test]
    fn planning_is_not_modelled_yet() {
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
        };
        let window = Window::ending_before("2026-12-04T01:00:00Z".parse().unwrap(), 14);
        let queries = [
            LabeledText {
                label: Some("step-1".into()),
                text: "T | where X".into(),
            },
            LabeledText {
                label: Some("step-2".into()),
                text: "T | where Y".into(),
            },
        ];
        let input = PlanInput {
            extracted: &extracted,
            queries: &queries,
            language: LanguageId::Kql,
            compiled: &Json::Null,
            window: &window,
            limits: limits(),
            max_queries_per_rule: 200,
            phases: 3,
            retention: None,
            native_allowed: false,
        };
        assert_eq!(plan(&input), Err(NotModelled::new("backtest::plan")));
    }

    /// A planned query carries what the executor sends, the sub-query it is and
    /// the run it replays.
    #[test]
    fn a_planned_query_holds_its_request_label_and_run() {
        let span = TimeWindow {
            start: "2026-12-01T00:00:00Z".parse().unwrap(),
            end: "2026-12-02T00:00:00Z".parse().unwrap(),
        };
        let query = PlannedQuery {
            request: PlannedRequest::Rows(RowsRequest {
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
        let PlannedRequest::Rows(rows) = &query.request else {
            panic!("a rows request");
        };
        assert_eq!(rows.text, "T | where X");
        assert_eq!(rows.columns, ["host"]);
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
