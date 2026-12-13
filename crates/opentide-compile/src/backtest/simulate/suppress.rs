//! Suppression (`specs/backtest.md`, The alert model: suppression).
//!
//! After an alert at `s`, none for the group until `s + duration`: an alert at
//! `s + duration` exactly is raised. The window runs from the alert, and
//! starts again from the next alert after it ended; suppressed results do
//! not extend it.
//!
//! - Whole rule (no `group_by`): the rule stops (Sentinel `alert.suppression`),
//!   so a run raises all its alerts and the window opens at the run.
//! - Per group: the first alert of a group in a run wins, the rest of that
//!   group are suppressed (Splunk `trigger.throttling`, SecOps
//!   `options.suppression_window`).

use std::collections::BTreeMap;
use std::time::Duration;

use jiff::Timestamp;

use super::unit::Candidate;
use crate::backtest::alert_model::Suppression;

/// The windows now open.
#[derive(Debug, Default)]
pub(super) struct Windows {
    /// Group → when its window opened.
    opened: BTreeMap<Vec<String>, Timestamp>,
}

/// Whether a window opened at `start` still covers `t`.
fn covers(start: Timestamp, duration: Duration, t: Timestamp) -> bool {
    start.checked_add(duration).is_ok_and(|end| t < end)
}

impl Windows {
    /// The candidates of the run at `t` that are not suppressed.
    pub fn filter(
        &mut self,
        suppression: Option<&Suppression>,
        t: Timestamp,
        candidates: Vec<Candidate>,
    ) -> Vec<Candidate> {
        let Some(suppression) = suppression else {
            return candidates;
        };
        if suppression.group_by.is_empty() {
            let key = Vec::new();
            if let Some(start) = self.opened.get(&key)
                && covers(*start, suppression.duration, t)
            {
                return Vec::new();
            }
            if !candidates.is_empty() {
                self.opened.insert(key, t);
            }
            return candidates;
        }
        candidates
            .into_iter()
            .filter(|candidate| {
                if let Some(start) = self.opened.get(&candidate.suppress_key)
                    && covers(*start, suppression.duration, t)
                {
                    return false;
                }
                self.opened.insert(candidate.suppress_key.clone(), t);
                true
            })
            .collect()
    }
}
