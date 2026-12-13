//! The unit and the trigger: how one run's rows become candidate alerts
//! (`specs/backtest.md`, The alert model: unit and trigger).

use jiff::Timestamp;

use crate::backtest::alert_model::{AlertModel, Comparator, Trigger, Unit};
use crate::backtest::observation::Observation;

/// An alert before the cap, the deduplication's later stages and the
/// suppression have had their say.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Candidate {
    /// When it is raised: the run time.
    pub at: Timestamp,
    /// What names it ([`Alert::key`](crate::backtest::Alert::key)).
    pub key: Vec<String>,
    /// The values of the suppression's columns that decide its group.
    pub suppress_key: Vec<String>,
}

/// Whether `count` results meet `trigger`.
pub(super) fn met(trigger: &Trigger, count: u64) -> bool {
    let threshold = trigger.threshold;
    match trigger.comparator {
        Comparator::Gt => count > threshold,
        Comparator::Ge => count >= threshold,
        Comparator::Lt => count < threshold,
        Comparator::Le => count <= threshold,
        Comparator::Eq => count == threshold,
        Comparator::Ne => count != threshold,
    }
}

/// Where each of `names` sits among the model's columns; a name the model
/// does not carry is `None` (a missing field).
pub(super) fn positions(columns: &[String], names: &[String]) -> Vec<Option<usize>> {
    names
        .iter()
        .map(|name| columns.iter().position(|column| column == name))
        .collect()
}

/// The values of the columns at `positions` in `row`. A column the row does
/// not carry, or carries empty, is the empty string: rows that lack a field
/// share one group (modelled so for Splunk's throttling; unverified).
pub(super) fn values(row: &Observation, positions: &[Option<usize>]) -> Vec<String> {
    positions
        .iter()
        .map(|position| {
            position
                .and_then(|position| row.group.get(position))
                .cloned()
                .unwrap_or_default()
        })
        .collect()
}

/// The candidates one run raises from its `rows` (already past the
/// deduplication; `raw` is how many results the query returned).
///
/// - per run: one candidate if the trigger holds on `raw` (any results when
///   there is no trigger);
/// - per result and per event: one per row, if the trigger holds on `raw`;
/// - per group: one per distinct value of `group_by`, in order of first
///   appearance, if the trigger holds on that group's row count.
pub(super) fn candidates(
    model: &AlertModel,
    trigger: Option<&Trigger>,
    columns: &[String],
    t: Timestamp,
    raw: u64,
    rows: &[&Observation],
) -> Vec<Candidate> {
    let group_at = positions(columns, &model.group_by);
    let suppress_at = model
        .suppression
        .as_ref()
        .map(|suppression| positions(columns, &suppression.group_by))
        .unwrap_or_default();
    let candidate = |row: Option<&Observation>, key: Vec<String>| Candidate {
        at: t,
        key,
        suppress_key: row.map(|row| values(row, &suppress_at)).unwrap_or_default(),
    };
    let holds = |count: u64| match trigger {
        Some(trigger) => met(trigger, count),
        None => count > 0,
    };
    match model.unit {
        Unit::PerRun => {
            let any = raw == 0 || !rows.is_empty();
            if holds(raw) && any {
                vec![candidate(rows.first().copied(), Vec::new())]
            } else {
                Vec::new()
            }
        }
        Unit::PerResult | Unit::PerEvent => {
            if !holds(raw) {
                return Vec::new();
            }
            rows.iter()
                .map(|row| candidate(Some(row), values(row, &group_at)))
                .collect()
        }
        Unit::PerGroup => {
            let mut groups: Vec<(Vec<String>, u64, &Observation)> = Vec::new();
            for row in rows {
                let key = values(row, &group_at);
                match groups.iter_mut().find(|(known, _, _)| *known == key) {
                    Some((_, count, _)) => *count += 1,
                    None => groups.push((key, 1, row)),
                }
            }
            groups
                .into_iter()
                .filter(|(_, count, _)| holds(*count))
                .map(|(key, _, row)| candidate(Some(row), key))
                .collect()
        }
    }
}
