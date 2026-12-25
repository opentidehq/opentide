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
use crate::backtest::window::before_end;

/// The windows now open.
#[derive(Debug, Default)]
pub(super) struct Windows {
    /// Group → when its window opened.
    opened: BTreeMap<Vec<String>, Timestamp>,
}

/// Whether a window opened at `start` still covers `t` ([`before_end`], which is
/// proved).
fn covers(start: Timestamp, duration: Duration, t: Timestamp) -> bool {
    before_end(
        start.as_nanosecond(),
        duration.as_nanos(),
        t.as_nanosecond(),
    )
}

impl Windows {
    fn covered(&self, suppression: &Suppression, key: &[String], t: Timestamp) -> bool {
        self.opened
            .get(key)
            .is_some_and(|start| covers(*start, suppression.duration, t))
    }

    /// The candidates of the run at `t` that no open window suppresses. It
    /// opens none: a candidate the cap then drops raises no alert, so it
    /// suppresses nothing ([`Windows::open`] opens them for the alerts raised).
    /// Per group, the first candidate of a group wins and the rest of it are
    /// suppressed.
    ///
    /// The first *candidate* is kept, not the first *raised* alert, and the
    /// two never differ in what a run raises: the cap keeps a prefix in order
    /// and this keeps the order, so a cap that drops a group's first candidate
    /// has dropped (or summarised) every later one of that group too. A
    /// dropped one opens no window ([`Windows::open`] sees raised alerts
    /// only), so the group is free to alert in the next run; a folded one is
    /// carried and passes the next run's window like any other.
    pub fn pass(
        &self,
        suppression: Option<&Suppression>,
        t: Timestamp,
        candidates: Vec<Candidate>,
    ) -> Vec<Candidate> {
        let Some(suppression) = suppression else {
            return candidates;
        };
        if suppression.group_by.is_empty() {
            if self.covered(suppression, &[], t) {
                return Vec::new();
            }
            return candidates;
        }
        let mut here = std::collections::BTreeSet::new();
        candidates
            .into_iter()
            .filter(|candidate| {
                !self.covered(suppression, &candidate.suppress_key, t)
                    && here.insert(candidate.suppress_key.clone())
            })
            .collect()
    }

    /// Opens the windows of the alerts the run at `t` raised: the rule's, if
    /// any alert was raised; a group's, for each group with one (not for a
    /// summary alert, which names no group).
    pub fn open(&mut self, suppression: Option<&Suppression>, t: Timestamp, raised: &[Candidate]) {
        let Some(suppression) = suppression else {
            return;
        };
        if suppression.group_by.is_empty() {
            if !raised.is_empty() {
                self.opened.insert(Vec::new(), t);
            }
            return;
        }
        for alert in raised.iter().filter(|alert| !alert.summary) {
            self.opened.insert(alert.suppress_key.clone(), t);
        }
    }
}
