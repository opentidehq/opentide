//! The unit and the trigger: how one run's rows become candidate alerts
//! (`specs/backtest.md`, The alert model: unit and trigger).

use std::collections::BTreeMap;

use jiff::Timestamp;

use super::dedup::Key;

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
    /// The deduplication keys of the rows it covers: seen once it is raised.
    pub consumed: Vec<Key>,
    /// Whether it is a cap's summary alert, which names no group.
    pub summary: bool,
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

/// The candidates one run raises. `raw` are the results the query returned,
/// `fresh` those the deduplication has not seen.
///
/// The trigger is judged on the raw count, before the deduplication and the
/// suppression, in every arm:
///
/// - per run: one candidate if the trigger holds on the raw count (any results
///   when there is no trigger) and, when there are results, some are new;
/// - per result and per event: one per new row, if the trigger holds on the
///   raw count;
/// - per group: one per group with a new row, in order of first appearance, if
///   the trigger holds on that group's raw row count.
pub(super) fn candidates(
    model: &AlertModel,
    trigger: Option<&Trigger>,
    columns: &[String],
    t: Timestamp,
    raw: &[&Observation],
    fresh: &[(&Observation, Option<Key>)],
) -> Vec<Candidate> {
    let group_at = positions(columns, &model.group_by);
    let suppress_at = model
        .suppression
        .as_ref()
        .map(|suppression| positions(columns, &suppression.group_by))
        .unwrap_or_default();
    let candidate = |row: Option<&Observation>, key: Vec<String>, consumed: Vec<Key>| Candidate {
        at: t,
        key,
        suppress_key: row.map(|row| values(row, &suppress_at)).unwrap_or_default(),
        consumed,
        summary: false,
    };
    let holds = |count: u64| match trigger {
        Some(trigger) => met(trigger, count),
        None => count > 0,
    };
    let count = |rows: usize| u64::try_from(rows).unwrap_or(u64::MAX);
    match model.unit {
        Unit::PerRun => {
            let any = raw.is_empty() || !fresh.is_empty();
            if holds(count(raw.len())) && any {
                let consumed = fresh.iter().filter_map(|(_, key)| key.clone()).collect();
                vec![candidate(
                    fresh.first().map(|(row, _)| *row),
                    Vec::new(),
                    consumed,
                )]
            } else {
                Vec::new()
            }
        }
        Unit::PerResult | Unit::PerEvent => {
            if !holds(count(raw.len())) {
                return Vec::new();
            }
            fresh
                .iter()
                .map(|(row, key)| {
                    candidate(
                        Some(row),
                        values(row, &group_at),
                        key.iter().cloned().collect(),
                    )
                })
                .collect()
        }
        Unit::PerGroup => {
            let mut raw_counts: BTreeMap<Vec<String>, u64> = BTreeMap::new();
            for row in raw {
                *raw_counts.entry(values(row, &group_at)).or_default() += 1;
            }
            let mut index: BTreeMap<Vec<String>, usize> = BTreeMap::new();
            let mut groups: Vec<(Vec<String>, &Observation, Vec<Key>)> = Vec::new();
            for (row, key) in fresh {
                let group = values(row, &group_at);
                let at = *index.entry(group.clone()).or_insert_with(|| {
                    groups.push((group, row, Vec::new()));
                    groups.len() - 1
                });
                groups[at].2.extend(key.iter().cloned());
            }
            groups
                .into_iter()
                .filter(|(group, _, _)| holds(raw_counts.get(group).copied().unwrap_or(0)))
                .map(|(group, row, consumed)| candidate(Some(row), group, consumed))
                .collect()
        }
    }
}
