//! How a platform turns one run's results into alerts (`specs/backtest.md`,
//! The alert model): unit, trigger, per-run cap, deduplication across runs,
//! suppression, guardrail.
//!
//! The types only. Extraction from a block is issue 04 (`extract/`); the walk
//! that applies a model to runs is issue 05 (`simulate/`).

use std::time::Duration;

string_enum! {
    /// What one alert is.
    #[derive(Default)]
    pub enum Unit {
        /// One alert per run whose result meets the trigger (Sentinel
        /// `grouping.event = SingleAlert`).
        #[default]
        PerRun => "per_run",
        /// One per result row (Sentinel `AlertPerResult`).
        PerResult => "per_result",
        /// One per group of a `group_by` (Graylog aggregation buckets).
        PerGroup => "per_group",
        /// One per matching event (a streaming rule).
        PerEvent => "per_event",
    }
}

string_enum! {
    /// A result-count operator.
    pub enum Comparator {
        /// Greater than the threshold.
        Gt => "gt",
        /// Greater than or equal.
        Ge => "ge",
        /// Less than.
        Lt => "lt",
        /// Less than or equal.
        Le => "le",
        /// Equal.
        Eq => "eq",
        /// Not equal.
        Ne => "ne",
    }
}

string_enum! {
    /// What happens to the results past a per-run cap.
    pub enum Past {
        /// The last alert within the cap is a summary of the rest (Sentinel).
        Summary => "summary",
        /// The rest are dropped (Graylog `event_limit`).
        Drop => "drop",
        /// The rest are folded into the next run.
        Fold => "fold",
    }
}

/// A result-count condition per run: Sentinel `trigger.operator` and
/// `threshold`, Splunk `trigger.comparator` and `threshold`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Trigger {
    /// The comparison of a run's result count with the threshold.
    pub comparator: Comparator,
    /// The threshold.
    pub threshold: u64,
}

/// A per-run cap: at most `n` alerts a run, and what happens past it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Cap {
    /// The most alerts one run raises.
    pub n: u32,
    /// What happens to the results past it.
    pub past: Past,
}

/// Deduplication across runs: what happens when consecutive runs read the same
/// data. Whether that duplicates alerts is the platform's choice, so it lives
/// here, not in the schedule.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum Dedup {
    /// Overlapping lookbacks duplicate (Sentinel; Graylog once per hop).
    #[default]
    None,
    /// By document: a document raises one alert however many runs read it
    /// (Elastic).
    ByDocument,
    /// By the values of these columns (Defender's entity columns).
    ByColumns(Vec<String>),
    /// An open signal absorbs matches until `keep_alive` passes without one,
    /// or `max_duration` after it opened (Datadog `signal.keep_alive`).
    OpenSignal {
        /// How long without a match closes the signal.
        keep_alive: Duration,
        /// How long a signal stays open at most.
        max_duration: Duration,
    },
}

/// Suppression: after an alert, none for `duration`, for the whole rule or per
/// group (Sentinel `alert.suppression`, Splunk `trigger.throttling`, SecOps
/// `options.suppression_window`, SentinelOne `condition.cool_off`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Suppression {
    /// How long after an alert the next one is suppressed.
    pub duration: Duration,
    /// The columns that name a group; empty suppresses the whole rule.
    pub group_by: Vec<String>,
}

/// The volume past which the platform disables the rule (CrowdStrike 50 or 100
/// outcomes a day, Exabeam 50 triggers in 5 minutes).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Guardrail {
    /// More outcomes than this in `per` crosses the guardrail.
    pub outcomes: u32,
    /// The period it is counted over.
    pub per: Duration,
    /// Whether a probe or calibration settled the number. A guardrail that is
    /// not verified MUST NOT produce `would_deactivate` (spec, Platforms).
    pub verified: bool,
}

/// How matches of several sub-queries combine before they raise an alert:
/// EQL-style sequences, Exabeam `sequences[]`, SentinelOne correlation,
/// Datadog `sequence`.
///
/// Issue 05b fills the semantics; the shape is here so extraction (04) and the
/// simulator (05) agree on it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Correlation {
    /// The labels of the sub-queries ([`Observation::label`](super::Observation::label)).
    pub labels: Vec<String>,
    /// The time within which the matches must fall (`correlation.within`,
    /// `time_window`).
    pub within: Duration,
    /// How many matches per entity are required (`matches_required`).
    pub matches_required: u32,
    /// Whether the labels must match in order (`match_in_order`).
    pub ordered: bool,
}

/// A platform's alert model for one rule.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct AlertModel {
    /// What one alert is.
    pub unit: Unit,
    /// The per-run condition, when the platform has one.
    pub trigger: Option<Trigger>,
    /// The per-run cap.
    pub cap: Option<Cap>,
    /// Deduplication across runs.
    pub dedup: Dedup,
    /// Suppression.
    pub suppression: Option<Suppression>,
    /// The guardrail.
    pub guardrail: Option<Guardrail>,
    /// Correlation of sub-queries.
    pub correlation: Option<Correlation>,
}

impl AlertModel {
    /// A model of `unit` with nothing else: no trigger, cap, dedup,
    /// suppression, guardrail or correlation.
    pub fn new(unit: Unit) -> Self {
        Self {
            unit,
            ..Self::default()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn units_name_themselves_in_the_spec_spelling() {
        let names: Vec<_> = Unit::ALL.iter().map(|unit| unit.name()).collect();
        assert_eq!(names, ["per_run", "per_result", "per_group", "per_event"]);
        for unit in Unit::ALL {
            assert_eq!(Unit::parse(unit.name()), Some(*unit));
        }
        assert_eq!(Unit::parse("PerRun"), None);
    }

    #[test]
    fn comparators_and_caps_name_themselves() {
        let names: Vec<_> = Comparator::ALL.iter().map(|c| c.name()).collect();
        assert_eq!(names, ["gt", "ge", "lt", "le", "eq", "ne"]);
        let past: Vec<_> = Past::ALL.iter().map(|p| p.name()).collect();
        assert_eq!(past, ["summary", "drop", "fold"]);
    }

    #[test]
    fn the_default_unit_is_one_alert_per_run() {
        assert_eq!(Unit::default(), Unit::PerRun);
    }

    #[test]
    fn the_default_model_has_a_unit_and_nothing_else() {
        let model = AlertModel::default();
        assert_eq!(model.unit, Unit::PerRun);
        assert_eq!(model.trigger, None);
        assert_eq!(model.cap, None);
        assert_eq!(model.dedup, Dedup::None);
        assert_eq!(model.suppression, None);
        assert_eq!(model.guardrail, None);
        assert_eq!(model.correlation, None);
    }

    #[test]
    fn a_new_model_keeps_its_unit_and_sets_nothing_else() {
        for unit in Unit::ALL {
            let model = AlertModel::new(*unit);
            assert_eq!(model.unit, *unit);
            assert_eq!(
                model,
                AlertModel {
                    unit: *unit,
                    ..AlertModel::default()
                }
            );
        }
    }

    #[test]
    fn a_model_holds_every_part_it_is_given() {
        let model = AlertModel {
            unit: Unit::PerResult,
            trigger: Some(Trigger {
                comparator: Comparator::Gt,
                threshold: 0,
            }),
            cap: Some(Cap {
                n: 150,
                past: Past::Summary,
            }),
            dedup: Dedup::OpenSignal {
                keep_alive: Duration::from_hours(1),
                max_duration: Duration::from_hours(24),
            },
            suppression: Some(Suppression {
                duration: Duration::from_mins(5),
                group_by: vec!["Account".into()],
            }),
            guardrail: Some(Guardrail {
                outcomes: 50,
                per: Duration::from_hours(24),
                verified: false,
            }),
            correlation: Some(Correlation {
                labels: vec!["a".into(), "b".into()],
                within: Duration::from_secs(60),
                matches_required: 2,
                ordered: true,
            }),
        };
        assert_eq!(model.clone(), model);
        assert_ne!(model, AlertModel::new(Unit::PerResult));
        assert_eq!(model.cap.map(|cap| cap.n), Some(150));
        assert_eq!(model.guardrail.map(|g| g.verified), Some(false));
    }

    #[test]
    fn deduplications_differ_by_kind_and_by_columns() {
        assert_ne!(Dedup::None, Dedup::ByDocument);
        assert_ne!(
            Dedup::ByColumns(vec!["a".into()]),
            Dedup::ByColumns(vec!["b".into()])
        );
        assert_eq!(Dedup::default(), Dedup::None);
    }
}
