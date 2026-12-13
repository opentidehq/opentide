//! Deduplication across runs (`specs/backtest.md`, The alert model).

use std::collections::BTreeSet;

use super::unit::{positions, values};
use crate::backtest::alert_model::{AlertModel, Dedup};
use crate::backtest::observation::Observation;

/// What the platform has already alerted on.
#[derive(Debug, Default)]
pub(super) struct Seen {
    documents: BTreeSet<String>,
    entities: BTreeSet<Vec<String>>,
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

    /// The rows of `rows` not seen before, in order; each is now seen.
    ///
    /// - none: every row is new (overlapping lookbacks duplicate);
    /// - by document: a row with an `id` is new once; a row without one is
    ///   always new (ES|QL results carry no `_id`);
    /// - by columns: a row is new once per combination of the values.
    ///
    /// An open signal does not deduplicate here: issue 05b owns it.
    pub fn fresh<'a>(
        &mut self,
        model: &AlertModel,
        rows: &[&'a Observation],
    ) -> Vec<&'a Observation> {
        match &model.dedup {
            Dedup::None | Dedup::OpenSignal { .. } => rows.to_vec(),
            Dedup::ByDocument => rows
                .iter()
                .copied()
                .filter(|row| match &row.id {
                    Some(id) => self.documents.insert(id.clone()),
                    None => true,
                })
                .collect(),
            Dedup::ByColumns(_) => rows
                .iter()
                .copied()
                .filter(|row| self.entities.insert(values(row, &self.at)))
                .collect(),
        }
    }
}
