//! Deduplication across runs (`specs/backtest.md`, The alert model).

use std::collections::BTreeSet;

use super::unit::{positions, values};
use crate::backtest::alert_model::{AlertModel, Dedup};
use crate::backtest::observation::Observation;

/// What identifies a row for the deduplication.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Key {
    /// A document's id.
    Document(String),
    /// The values of the deduplication's columns.
    Entity(Vec<String>),
}

/// What the platform has already alerted on: a row is marked seen only when
/// an alert is raised for it. A row dropped by the cap, or suppressed, has no
/// alert, so a later overlapping run may still alert it.
#[derive(Debug, Default)]
pub(super) struct Seen {
    keys: BTreeSet<Key>,
    at: Vec<Option<usize>>,
}

impl Seen {
    /// The state for `model`'s deduplication.
    pub fn new(model: &AlertModel, columns: &[String]) -> Self {
        let at = match &model.dedup {
            Dedup::ByColumns(names) => positions(columns, names),
            Dedup::None | Dedup::ByDocument | Dedup::OpenSignal { .. } => Vec::new(),
        };
        Self {
            at,
            ..Self::default()
        }
    }

    fn key(&self, model: &AlertModel, row: &Observation) -> Option<Key> {
        match &model.dedup {
            Dedup::None | Dedup::OpenSignal { .. } => None,
            Dedup::ByDocument => row.id.clone().map(Key::Document),
            Dedup::ByColumns(_) => Some(Key::Entity(values(row, &self.at))),
        }
    }

    /// The rows of `rows` that are new, in order, with their keys.
    ///
    /// - none: every row is new (overlapping lookbacks duplicate);
    /// - by document: a row with an `id` is new if not seen and the first of
    ///   its id here; a row without one is always new (ES|QL results carry no
    ///   `_id`);
    /// - by columns: new once per combination of the values.
    ///
    /// An open signal does not deduplicate here: issue 05b owns it.
    pub fn fresh<'a>(
        &self,
        model: &AlertModel,
        rows: &[&'a Observation],
    ) -> Vec<(&'a Observation, Option<Key>)> {
        let mut here = BTreeSet::new();
        let mut fresh = Vec::new();
        for row in rows {
            let key = self.key(model, row);
            if let Some(key) = &key
                && (self.keys.contains(key) || !here.insert(key.clone()))
            {
                continue;
            }
            fresh.push((*row, key));
        }
        fresh
    }

    /// Marks `keys` seen: an alert was raised for them.
    pub fn mark(&mut self, keys: &[Key]) {
        self.keys.extend(keys.iter().cloned());
    }
}
