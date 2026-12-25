//! How a platform turns one run's results into alerts (`specs/backtest.md`,
//! The alert model): unit, trigger, per-run cap, deduplication across runs,
//! suppression, guardrail.
//!
//! The types only. Extraction from a block is issue 04 (`extract/`); the walk
//! that applies a model to runs is issue 05 (`simulate/`).

use std::time::Duration;

use vstd::prelude::*;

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
    #[verus_verify]
    #[cfg_attr(verus_keep_ghost, verifier::external_derive)]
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
    #[verus_verify]
    #[cfg_attr(verus_keep_ghost, verifier::external_derive)]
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
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Trigger {
    /// The comparison of a run's result count with the threshold.
    pub comparator: Comparator,
    /// The threshold.
    pub threshold: u64,
}

/// A per-run cap: at most `n` alerts a run, and what happens past it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Cap {
    /// The most alerts one run raises.
    pub n: u32,
    /// What happens to the results past it.
    pub past: Past,
}

/// Deduplication across runs: what happens when consecutive runs read the same
/// data. Whether that duplicates alerts is the platform's choice, so it lives
/// here, not in the schedule.
#[derive(Debug, Clone, PartialEq, Eq, Default, serde::Serialize, serde::Deserialize)]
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
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Suppression {
    /// How long after an alert the next one is suppressed.
    pub duration: Duration,
    /// The columns that name a group; empty suppresses the whole rule.
    pub group_by: Vec<String>,
}

/// The volume past which the platform disables the rule (CrowdStrike 50 or 100
/// outcomes a day, Exabeam 50 triggers in 5 minutes).
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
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
/// The semantics are [`simulate::correlate::correlate`](super::simulate::correlate::correlate)'s:
/// per entity, the matches within `within` satisfy it, and `matches_required`
/// is the one count every label needs. That single count is enough because
/// extraction (04b) makes anything but `count more_than N` on a single Exabeam
/// sequence, and any threshold beside a correlation, unsupported; a rule whose
/// outcome is none or that runs under `test_mode` is not counted at all
/// (`Extracted.not_counted`), so the simulator never sees it.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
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
///
/// **Columns.** The model names columns (a deduplication's, a suppression's,
/// the grouping's); an [`Observation`](super::Observation) carries their values
/// by position. [`AlertModel::columns`] is the one order: `group[i]` of every
/// observation is `columns()[i]`, and a backtester selects exactly those
/// columns, in that order.
///
/// `Serialize` and `Deserialize` are the lossless form the cache keys and keeps.
#[derive(Debug, Clone, PartialEq, Eq, Default, serde::Serialize, serde::Deserialize)]
pub struct AlertModel {
    /// What one alert is.
    pub unit: Unit,
    /// The columns that name a group for a per-group unit (Graylog `group_by`,
    /// Datadog `group_by`); empty when the unit is not per group.
    pub group_by: Vec<String>,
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

#[verus_verify]
impl Comparator {
    /// Whether more rows can only help a run meet the trigger: `>` and `>=`.
    /// Under `<`, `<=`, `==` and `!=` a run that reads fewer rows can meet it
    /// as well as miss it. Proved, against what each operator compares.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r <==> only_helped_by_more(self),
    )]
    pub fn is_monotone(self) -> bool {
        proof! {
            // A count and one more that tell each other operator apart.
            if self is Lt { assert(meets(self, 1, 0) && !meets(self, 1, 1)); }
            if self is Le { assert(meets(self, 0, 0) && !meets(self, 0, 1)); }
            if self is Eq { assert(meets(self, 0, 0) && !meets(self, 0, 1)); }
            if self is Ne { assert(meets(self, 1, 0) && !meets(self, 1, 1)); }
        }
        matches!(self, Self::Gt | Self::Ge)
    }
}

impl AlertModel {
    /// Whether a count from a cut read is a lower bound under this model: its
    /// trigger can only be met by more rows (`>`, `>=`, or none). Under `<`,
    /// `<=`, `==` or `!=` a cut read can add an alert as well as drop one.
    #[must_use]
    pub fn cut_is_a_bound(&self) -> bool {
        self.trigger
            .is_none_or(|trigger| trigger.comparator.is_monotone())
    }

    /// A model of `unit` with nothing else: no group, trigger, cap, dedup,
    /// suppression, guardrail or correlation.
    pub fn new(unit: Unit) -> Self {
        Self {
            unit,
            ..Self::default()
        }
    }

    /// The columns an observation carries, in the canonical order: the
    /// deduplication's columns ([`Dedup::ByColumns`]), then the suppression's
    /// (`group_by`), then the unit's grouping (`group_by`), each name once, at
    /// its first position. `Observation.group[i]` is `columns()[i]`.
    pub fn columns(&self) -> Vec<String> {
        let dedup = match &self.dedup {
            Dedup::ByColumns(columns) => columns.as_slice(),
            Dedup::None | Dedup::ByDocument | Dedup::OpenSignal { .. } => &[],
        };
        let suppression = self
            .suppression
            .as_ref()
            .map_or(&[][..], |suppression| suppression.group_by.as_slice());
        let mut columns: Vec<String> = Vec::new();
        for name in dedup.iter().chain(suppression).chain(&self.group_by) {
            if !columns.contains(name) {
                columns.push(name.clone());
            }
        }
        columns
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether `count` results meet `comparator` `threshold`.
pub open spec fn meets(comparator: Comparator, threshold: int, count: int) -> bool {
    match comparator {
        Comparator::Gt => count > threshold,
        Comparator::Ge => count >= threshold,
        Comparator::Lt => count < threshold,
        Comparator::Le => count <= threshold,
        Comparator::Eq => count == threshold,
        Comparator::Ne => count != threshold,
    }
}

/// Whether more results never lose an alert under `comparator`: a count that is
/// a lower bound then gives alerts that are one.
pub open spec fn only_helped_by_more(comparator: Comparator) -> bool {
    forall|threshold: int, count: int, more: int|
        0 <= threshold && 0 <= count <= more && #[trigger] meets(comparator, threshold, count)
            ==> #[trigger] meets(comparator, threshold, more)
}

} // verus!

#[cfg(test)]
mod tests {
    #[test]
    fn only_gt_and_ge_are_met_by_more_rows() {
        let monotone: Vec<_> = Comparator::ALL
            .iter()
            .filter(|comparator| comparator.is_monotone())
            .collect();
        assert_eq!(monotone, [&Comparator::Gt, &Comparator::Ge]);
    }

    #[test]
    fn a_cut_read_is_a_bound_with_no_trigger_gt_or_ge_and_not_otherwise() {
        let mut model = AlertModel::default();
        assert!(model.cut_is_a_bound(), "no trigger");
        for comparator in Comparator::ALL {
            model.trigger = Some(Trigger {
                comparator: *comparator,
                threshold: 1,
            });
            assert_eq!(
                model.cut_is_a_bound(),
                matches!(comparator, Comparator::Gt | Comparator::Ge),
                "{comparator:?}"
            );
        }
    }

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
        assert!(model.group_by.is_empty());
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
            group_by: vec!["Account".into()],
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

    fn model_with(dedup: &[&str], suppression: &[&str], group: &[&str]) -> AlertModel {
        let owned = |names: &[&str]| {
            names
                .iter()
                .map(|name| (*name).to_owned())
                .collect::<Vec<_>>()
        };
        AlertModel {
            dedup: if dedup.is_empty() {
                Dedup::None
            } else {
                Dedup::ByColumns(owned(dedup))
            },
            suppression: (!suppression.is_empty()).then(|| Suppression {
                duration: Duration::from_mins(5),
                group_by: owned(suppression),
            }),
            group_by: owned(group),
            ..AlertModel::default()
        }
    }

    #[test]
    fn a_model_with_no_column_has_none() {
        assert_eq!(AlertModel::default().columns(), Vec::<String>::new());
        assert_eq!(model_with(&[], &[], &[]).columns(), Vec::<String>::new());
    }

    #[test]
    fn each_source_of_columns_alone_is_listed() {
        assert_eq!(model_with(&["a", "b"], &[], &[]).columns(), ["a", "b"]);
        assert_eq!(model_with(&[], &["c"], &[]).columns(), ["c"]);
        assert_eq!(model_with(&[], &[], &["d", "e"]).columns(), ["d", "e"]);
    }

    #[test]
    fn columns_are_the_dedup_then_the_suppression_then_the_grouping() {
        assert_eq!(
            model_with(&["a", "b"], &["c"], &["d"]).columns(),
            ["a", "b", "c", "d"]
        );
    }

    #[test]
    fn a_column_named_twice_is_listed_once_at_its_first_place() {
        assert_eq!(
            model_with(&["a", "b"], &["b", "c"], &["a", "c", "d"]).columns(),
            ["a", "b", "c", "d"]
        );
        assert_eq!(model_with(&[], &["x", "x"], &[]).columns(), ["x"]);
    }

    #[test]
    fn dedup_that_is_not_by_columns_names_none() {
        for dedup in [
            Dedup::None,
            Dedup::ByDocument,
            Dedup::OpenSignal {
                keep_alive: Duration::from_hours(1),
                max_duration: Duration::from_hours(24),
            },
        ] {
            let model = AlertModel {
                dedup,
                group_by: vec!["g".into()],
                ..AlertModel::default()
            };
            assert_eq!(model.columns(), ["g"]);
        }
    }

    #[test]
    fn a_model_round_trips_through_the_cache_form() {
        let model = AlertModel {
            unit: Unit::PerGroup,
            group_by: vec!["host".into()],
            trigger: Some(Trigger {
                comparator: Comparator::Ge,
                threshold: 3,
            }),
            cap: Some(Cap {
                n: 150,
                past: Past::Drop,
            }),
            dedup: Dedup::OpenSignal {
                keep_alive: Duration::from_hours(1),
                max_duration: Duration::from_hours(24),
            },
            suppression: Some(Suppression {
                duration: Duration::from_mins(5),
                group_by: vec!["user".into()],
            }),
            guardrail: Some(Guardrail {
                outcomes: 50,
                per: Duration::from_hours(24),
                verified: true,
            }),
            correlation: Some(Correlation {
                labels: vec!["a".into(), "b".into()],
                within: Duration::from_mins(1),
                matches_required: 2,
                ordered: true,
            }),
        };
        let text = serde_json::to_string(&model).unwrap();
        assert_eq!(serde_json::from_str::<AlertModel>(&text).unwrap(), model);
        let other = AlertModel {
            unit: Unit::PerEvent,
            ..model.clone()
        };
        assert_ne!(serde_json::to_string(&other).unwrap(), text);
    }
}
