//! Correlation of sub-queries: sequences, matches within a window, per entity
//! (`specs/backtest.md`, Platforms: Exabeam `sequences[]`, SentinelOne
//! correlation, Datadog `sequence`, EQL sequences). Issue 05b fills it.

use super::SimError;
use crate::backtest::NotModelled;
use crate::backtest::alert_model::AlertModel;
use crate::backtest::observation::Observation;

/// The observations that complete `model`'s correlation, in order of time: the
/// row that completes a sequence for an entity, not the rows that led to it.
/// A model with no correlation returns `observations` as they are.
///
/// Not modelled yet: issue 05b fills it.
pub fn correlate(
    model: &AlertModel,
    observations: &[Observation],
) -> Result<Vec<Observation>, SimError> {
    let _ = (model, observations);
    Err(NotModelled::new("simulate::correlate").into())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn correlation_is_not_modelled_yet() {
        assert_eq!(
            correlate(&AlertModel::default(), &[]),
            Err(SimError::NotModelled(NotModelled::new(
                "simulate::correlate"
            )))
        );
    }
}
