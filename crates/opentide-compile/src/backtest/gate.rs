//! The gate: a measurement and its budget become one status and one level
//! (`specs/backtest.md`, Statuses and levels; Exit codes).
//!
//! The types and signatures are issue 00's; [`grade`] is issue 03's, and
//! [`GateContext`] and [`Graded`] grow with it. [`exit_code`] is final: no code
//! 3 (decision D3): exit codes are 0, 1 and 2, and 2 is the command's own.

use opentide_schema::configuration::backtest::Level;

use super::NotModelled;
use super::budget_types::ResolvedBudget;
use super::result::{Breach, ExceptionRef, Measurement, Note, SkipReason, Status};

/// What grading needs besides the measurement and the budget: what the command
/// knows of the change.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent facts about one change, each read by its own status rule"
)]
pub struct GateContext {
    /// Set when nothing was measured because the rule is unchanged or retired.
    pub skip: Option<SkipReason>,
    /// The tenant could not be queried.
    pub unreachable: bool,
    /// The platform or the rule's type has no backtest.
    pub unsupported: bool,
    /// The change adds an exception that would cover this result.
    pub exception_pending: bool,
    /// The change touches `.opentide/configurations/`.
    pub config_changed: bool,
    /// The exception that applies or is noted.
    pub exception: Option<ExceptionRef>,
}

/// The verdict on one result.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Graded {
    /// The one status.
    pub status: Status,
    /// Its level.
    pub level: Level,
    /// Why it is `skipped`.
    pub reason: Option<SkipReason>,
    /// The limits it breached.
    pub breaches: Vec<Breach>,
    /// The notes the gate adds (`exception_pending`, `config_changed`).
    pub notes: Vec<Note>,
    /// The exception that applies or is noted.
    pub exception: Option<ExceptionRef>,
}

/// The status and level of `measurement` held to `budget`, with the base
/// version's measurement for grandfathering and `max_increase`.
///
/// Not modelled yet: issue 03 fills it.
pub fn grade(
    measurement: &Measurement,
    budget: &ResolvedBudget,
    base: Option<&Measurement>,
    context: &GateContext,
) -> Result<Graded, NotModelled> {
    let _ = (measurement, budget, base, context);
    Err(NotModelled::new("gate::grade"))
}

/// The command's exit code for the results: 1 when any is at [`Level::Error`],
/// else 0. The status is not consulted: only the level decides.
pub fn exit_code(results: &[(Status, Level)]) -> i32 {
    i32::from(results.iter().any(|(_, level)| *level == Level::Error))
}

#[cfg(test)]
mod tests {
    use super::super::window::Window;
    use super::*;

    #[test]
    fn grading_is_not_modelled_yet() {
        let window = Window::ending_before("2026-12-04T01:00:00Z".parse().unwrap(), 14);
        let measurement = Measurement::empty(window);
        assert_eq!(
            grade(
                &measurement,
                &ResolvedBudget::bundled(),
                None,
                &GateContext::default()
            ),
            Err(NotModelled::new("gate::grade"))
        );
    }

    #[test]
    fn no_result_at_error_is_exit_zero() {
        assert_eq!(exit_code(&[]), 0);
        assert_eq!(
            exit_code(&[
                (Status::Within, Level::Off),
                (Status::Over, Level::Warning),
                (Status::Excepted, Level::Info),
            ]),
            0
        );
    }

    #[test]
    fn one_result_at_error_is_exit_one_wherever_it_is() {
        assert_eq!(exit_code(&[(Status::Over, Level::Error)]), 1);
        assert_eq!(
            exit_code(&[
                (Status::Within, Level::Off),
                (Status::Incomplete, Level::Error)
            ]),
            1
        );
        assert_eq!(
            exit_code(&[
                (Status::Unreachable, Level::Error),
                (Status::Within, Level::Off)
            ]),
            1
        );
    }

    #[test]
    fn the_level_decides_not_the_status() {
        for status in Status::ALL {
            assert_eq!(exit_code(&[(*status, Level::Error)]), 1, "{status}");
            assert_eq!(exit_code(&[(*status, Level::Warning)]), 0, "{status}");
        }
    }

    #[test]
    fn the_default_context_carries_no_fact_about_the_change() {
        let context = GateContext::default();
        assert_eq!(context.skip, None);
        assert!(!context.unreachable);
        assert!(!context.unsupported);
        assert!(!context.exception_pending);
        assert!(!context.config_changed);
        assert_eq!(context.exception, None);
    }
}
