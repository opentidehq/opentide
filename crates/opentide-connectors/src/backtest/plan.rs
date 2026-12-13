//! The planner: which of the four plans measures a rule on a tenant, and what
//! it would send (`specs/backtest.md`, Execution plans). Issue 07 fills it.
//!
//! The planner picks the most faithful plan the platform, the rule and
//! `max_queries_per_rule` allow: native; a folded replay for a row-wise query;
//! a run-by-run replay for an aggregating one; an estimate for a streaming
//! rule. It reads the classification of [`opentide_analysis::backtest`] and
//! the extraction of [`opentide_compile::backtest::extract`], so it lives
//! here, above both (decision D1).

use std::time::Duration;

use opentide_compile::backtest::{Extracted, Fidelity, NotModelled, Note, PlanKind, Run, Window};
use opentide_core::LanguageId;

use super::Limits;
use crate::connector::TimeWindow;

/// What the planner is given for one rule on one tenant.
#[derive(Debug, Clone, PartialEq)]
pub struct PlanInput<'a> {
    /// The rule's schedule and alert model.
    pub extracted: &'a Extracted,
    /// The rule's query text, after the tenant's modifiers.
    pub text: &'a str,
    /// Its language.
    pub language: LanguageId,
    /// The window to measure.
    pub window: &'a Window,
    /// The platform's bounds.
    pub limits: Limits,
    /// `[backtest] max_queries_per_rule`.
    pub max_queries_per_rule: u32,
    /// How long the tenant keeps its data, where known.
    pub retention: Option<Duration>,
    /// Whether the credential can run the vendor's own replay.
    pub native_allowed: bool,
}

/// What one planned query is for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Purpose {
    /// Rows ([`super::Backtester::rows`]).
    Rows,
    /// Bins ([`super::Backtester::bins`]).
    Bins,
    /// Source events ([`super::Backtester::source_events`]).
    SourceEvents,
    /// One chunk of the vendor's replay ([`super::Backtester::native`]).
    Native,
}

/// One query the plan would send.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlannedQuery {
    /// What it is for.
    pub purpose: Purpose,
    /// The span it covers.
    pub span: TimeWindow,
}

/// The plan for one rule on one tenant: what `--plan` prints and the executor
/// runs.
#[derive(Debug, Clone, PartialEq)]
pub struct Plan {
    /// Which of the four plans.
    pub kind: PlanKind,
    /// The fidelity it is expected to reach.
    pub fidelity: Fidelity,
    /// The runs the window holds (empty for a streaming rule), sampled past
    /// the cost bound.
    pub runs: Vec<Run>,
    /// The queries it would send.
    pub queries: Vec<PlannedQuery>,
    /// The data span it needs, from the first run's read span to the end.
    pub required: TimeWindow,
    /// The notes the plan already implies (`sampled`, `streaming`,
    /// `time_relative_query`, `retention_limit`).
    pub notes: Vec<Note>,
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
    use opentide_compile::backtest::{AlertModel, Schedule};

    use super::*;

    #[test]
    fn planning_is_not_modelled_yet() {
        let extracted = Extracted {
            schedule: Schedule::Streaming {
                delay: Duration::ZERO,
                clock: opentide_compile::backtest::Clock::Event,
            },
            model: AlertModel::default(),
            retention: None,
            source_note: None,
        };
        let window = Window::ending_before("2026-12-04T01:00:00Z".parse().unwrap(), 14);
        let input = PlanInput {
            extracted: &extracted,
            text: "T | where X",
            language: LanguageId::Kql,
            window: &window,
            limits: Limits {
                max_span: Duration::from_hours(24),
                max_rows: 500_000,
                native_chunk: None,
                concurrency: 5,
                per_minute: None,
            },
            max_queries_per_rule: 200,
            retention: None,
            native_allowed: false,
        };
        assert_eq!(plan(&input), Err(NotModelled::new("backtest::plan")));
    }
}
