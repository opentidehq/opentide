//! Open signals, keep-alive and cool-offs: the stateful part of an alert
//! model that threads through runs (`specs/backtest.md`, The alert model:
//! deduplication and suppression). Issue 05b fills it.

use super::SimError;
use crate::backtest::NotModelled;
use crate::backtest::alert_model::AlertModel;
use crate::backtest::observation::Alert;

/// The alerts that survive `model`'s deduplication and suppression of
/// `candidates` (in order of time): an open signal absorbs the matches that
/// fall within its keep-alive until its maximum duration; a suppression window
/// silences the rule, or the group, after an alert.
///
/// Not modelled yet: issue 05b fills it.
pub fn open_signals(model: &AlertModel, candidates: &[Alert]) -> Result<Vec<Alert>, SimError> {
    let _ = (model, candidates);
    Err(NotModelled::new("simulate::signal").into())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn open_signals_are_not_modelled_yet() {
        assert_eq!(
            open_signals(&AlertModel::default(), &[]),
            Err(SimError::NotModelled(NotModelled::new("simulate::signal")))
        );
    }
}
