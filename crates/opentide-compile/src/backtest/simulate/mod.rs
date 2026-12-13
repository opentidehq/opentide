//! The simulator: the rows a query returned become the alerts the platform
//! would have raised (`specs/backtest.md`, The alert model).
//!
//! A pure function of its arguments: it reads no tenant and no clock. It walks
//! the runs in order and threads suppression, throttling, open signals and
//! cool-offs through them as the platform does. Issue 05a fills the walk;
//! issue 05b fills [`signal::open_signals`] and [`correlate::correlate`].

pub mod correlate;
pub mod signal;

use jiff::Timestamp;

use super::NotModelled;
use super::alert_model::AlertModel;
use super::observation::{Alert, Daily, Observation};
use super::schedule::Run;
use super::window::Window;

/// What the simulator says the platform would have done.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Simulated {
    /// The alerts, in order of time.
    pub alerts: Vec<Alert>,
    /// The alerts per UTC day of the window.
    pub daily: Daily,
    /// Whether a verified guardrail was crossed.
    pub would_deactivate: bool,
    /// Where a chunked native backtest lost suppression state (empty for a
    /// replay, which keeps it).
    pub state_resets: Vec<Timestamp>,
}

/// Why the simulator gave no answer.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum SimError {
    /// The part that would answer is not filled in yet.
    #[error(transparent)]
    NotModelled(#[from] NotModelled),
}

/// The alerts `model` raises on `runs` over `window`, given the rows the
/// query returned (`observations`).
///
/// Not modelled yet: issue 05a replaces this body. It calls
/// [`correlate::correlate`] on the rows first, then walks `runs` and hands
/// the candidates to [`signal::open_signals`].
pub fn simulate(
    model: &AlertModel,
    runs: &[Run],
    observations: &[Observation],
    window: &Window,
) -> Result<Simulated, SimError> {
    let _ = (runs, window);
    let correlated = correlate::correlate(model, observations)?;
    let _ = signal::open_signals(model, &[Alert::new(window.from)])?;
    let _ = correlated;
    Err(NotModelled::new("simulate::simulate").into())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn window() -> Window {
        Window::ending_before("2026-12-04T01:00:00Z".parse().unwrap(), 1)
    }

    #[test]
    fn the_walk_stops_at_the_first_part_that_is_not_modelled() {
        assert_eq!(
            simulate(&AlertModel::default(), &[], &[], &window()),
            Err(SimError::NotModelled(NotModelled::new(
                "simulate::correlate"
            )))
        );
    }

    #[test]
    fn a_simulation_starts_empty() {
        let simulated = Simulated::default();
        assert!(simulated.alerts.is_empty());
        assert!(simulated.daily.is_empty());
        assert!(!simulated.would_deactivate);
        assert!(simulated.state_resets.is_empty());
    }

    #[test]
    fn the_error_says_which_part_is_missing() {
        assert_eq!(
            SimError::from(NotModelled::new("simulate::signal")).to_string(),
            "simulate::signal is not modelled yet (backtest epic #3632)"
        );
    }
}
