//! The executor: it runs a plan against a [`Backtester`]
//! with bounded concurrency, folds the answers through the simulator, checks a
//! folded replay against three runs sent one by one, and marks every lower
//! bound (`specs/backtest.md`, Execution plans, Completeness, Safety and
//! cost). Issue 08 fills it.

use std::time::Duration;

use opentide_compile::backtest::{Extracted, Measurement, NotModelled, Window};

use super::Backtester;
use super::cache::Cache;
use super::plan::Plan;
use crate::connector::{BoxFuture, TenantContext};
use crate::error::ConnectorError;

/// Why an execution gave no measurement.
#[derive(Debug, thiserror::Error)]
pub enum ExecError {
    /// The executor is not filled in yet.
    #[error(transparent)]
    NotModelled(#[from] NotModelled),
    /// The tenant failed: the result is `unreachable`.
    #[error(transparent)]
    Connector(#[from] ConnectorError),
}

/// What an execution reads besides the backtester and the plan: the queries
/// are in the plan, each with its request; the alert model the simulator
/// applies is `extracted.model`.
#[derive(Clone, Copy)]
pub struct ExecInput<'a> {
    /// The rule's schedule and alert model.
    pub extracted: &'a Extracted,
    /// The window to measure.
    pub window: &'a Window,
    /// What is left of `[backtest] timeout` for this execution: what has not
    /// finished when it runs out is `incomplete` with `timed_out`. `None` is
    /// no bound.
    pub budget: Option<Duration>,
    /// Where measurements are kept and looked up.
    pub cache: &'a dyn Cache,
}

/// Runs `plan` on the tenant `cx` names, and measures it.
///
/// Not modelled yet: issue 08 fills it.
pub fn execute<'a>(
    backtester: &'a dyn Backtester,
    cx: TenantContext<'a>,
    plan: &'a Plan,
    input: ExecInput<'a>,
) -> BoxFuture<'a, Result<Measurement, ExecError>> {
    let _ = (backtester, cx, plan, input);
    Box::pin(async { Err(NotModelled::new("backtest::execute").into()) })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_error_says_which_part_failed() {
        assert_eq!(
            ExecError::from(NotModelled::new("backtest::execute")).to_string(),
            "backtest::execute is not modelled yet (backtest epic #3632)"
        );
    }
}
