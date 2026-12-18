//! Which rules were deployed unchanged and enabled throughout a window
//! (`specs/backtest.md`, Calibration, 1): decided from the default branch's
//! git history, not from deployment state alone.
//!
//! A rule's file changes at commits of the branch. The window is the half-open
//! interval `[from, to)`. The version **in force** at the start is the newest
//! revision at or before `from` (a revision at `from` itself is in force: it
//! is already the version the window starts with). A revision after `from` and
//! before `to` changes the deployed version **during** the window, so the rule
//! is not calibrated; a revision at `to` or later is after the window and
//! does not matter. Any change to the file counts: the deploy sends a block
//! the file's other lines do not alter, but the conservative reading never
//! compares a rule with a version it was not running.

use opentide_compile::git::{FileHistory, Revision};

/// What the history says about one rule over a window.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict<'a> {
    /// The version in force at the start ran through the window.
    Unchanged(&'a Revision),
    /// A revision lies inside the window.
    Changed,
    /// The file was not in force at the start: it was added after it, or the
    /// revision in force deleted it.
    NotDeployed,
    /// The checkout is shallow and ends before the revision in force.
    Unavailable,
}

/// Whether any revision lies inside `[from, to)`, after `from`: the file
/// changed during the window.
pub fn changed_in(history: &FileHistory, from: i64, to: i64) -> bool {
    history
        .revisions
        .iter()
        .any(|revision| revision.seconds > from && revision.seconds < to)
}

/// The verdict on `history` over the window `[from, to)` (seconds since the
/// epoch).
pub fn verdict(history: &FileHistory, from: i64, to: i64) -> Verdict<'_> {
    if changed_in(history, from, to) {
        return Verdict::Changed;
    }
    match history
        .revisions
        .iter()
        .find(|revision| revision.seconds <= from)
    {
        Some(revision) if revision.content.is_some() => Verdict::Unchanged(revision),
        Some(_) => Verdict::NotDeployed,
        None if history.complete => Verdict::NotDeployed,
        None => Verdict::Unavailable,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const DAY: i64 = 86_400;
    /// A window of two days: `[FROM, FROM + 2 * DAY)`.
    const FROM: i64 = 100 * DAY;
    const TO: i64 = FROM + 2 * DAY;

    fn revision(seconds: i64, text: Option<&str>) -> Revision {
        Revision {
            commit: format!("c{seconds}"),
            seconds,
            content: text.map(|text| text.as_bytes().to_vec()),
        }
    }

    fn history(revisions: Vec<Revision>, complete: bool) -> FileHistory {
        FileHistory {
            revisions,
            complete,
        }
    }

    fn in_force(found: &Verdict<'_>) -> Option<i64> {
        match found {
            Verdict::Unchanged(revision) => Some(revision.seconds),
            _ => None,
        }
    }

    /// A change well before the window: the version in force runs through it.
    #[test]
    fn a_change_before_the_window_is_unchanged() {
        let found = history(vec![revision(FROM - 5 * DAY, Some("a"))], true);
        assert_eq!(in_force(&verdict(&found, FROM, TO)), Some(FROM - 5 * DAY));
    }

    /// One second before the window starts: still before it, still unchanged.
    #[test]
    fn a_change_one_second_before_the_start_is_unchanged() {
        let found = history(vec![revision(FROM - 1, Some("a"))], true);
        assert_eq!(in_force(&verdict(&found, FROM, TO)), Some(FROM - 1));
    }

    /// At the start instant: that is the version the window starts with.
    #[test]
    fn a_change_at_the_start_instant_is_the_version_in_force() {
        let found = history(
            vec![revision(FROM, Some("b")), revision(FROM - DAY, Some("a"))],
            true,
        );
        assert_eq!(in_force(&verdict(&found, FROM, TO)), Some(FROM));
    }

    /// One second into the first day: the version changed during the window.
    #[test]
    fn a_change_on_the_first_day_is_a_change_in_the_window() {
        let found = history(
            vec![
                revision(FROM + 1, Some("b")),
                revision(FROM - DAY, Some("a")),
            ],
            true,
        );
        assert_eq!(verdict(&found, FROM, TO), Verdict::Changed);
    }

    /// One second before the end: still inside.
    #[test]
    fn a_change_on_the_last_day_is_a_change_in_the_window() {
        let found = history(
            vec![revision(TO - 1, Some("b")), revision(FROM - DAY, Some("a"))],
            true,
        );
        assert_eq!(verdict(&found, FROM, TO), Verdict::Changed);
    }

    /// At the end instant: after the window (half-open), so it does not count.
    #[test]
    fn a_change_at_the_end_instant_is_after_the_window() {
        let found = history(
            vec![revision(TO, Some("b")), revision(FROM - DAY, Some("a"))],
            true,
        );
        assert_eq!(in_force(&verdict(&found, FROM, TO)), Some(FROM - DAY));
        // And long after it.
        let later = history(
            vec![
                revision(TO + 9 * DAY, Some("b")),
                revision(FROM - DAY, Some("a")),
            ],
            true,
        );
        assert_eq!(in_force(&verdict(&later, FROM, TO)), Some(FROM - DAY));
    }

    /// A file added after the start was not deployed throughout; one the
    /// revision in force deleted was not either.
    #[test]
    fn a_file_not_there_at_the_start_is_not_deployed() {
        let added_in_the_window = history(vec![revision(FROM + DAY, Some("a"))], true);
        // It changed (appeared) during the window.
        assert_eq!(verdict(&added_in_the_window, FROM, TO), Verdict::Changed);
        let added_after = history(vec![revision(TO + DAY, Some("a"))], true);
        assert_eq!(verdict(&added_after, FROM, TO), Verdict::NotDeployed);
        let deleted_then = history(
            vec![
                revision(FROM - DAY, None),
                revision(FROM - 9 * DAY, Some("a")),
            ],
            true,
        );
        assert_eq!(verdict(&deleted_then, FROM, TO), Verdict::NotDeployed);
        // Nothing at all, and nothing missing: not deployed.
        assert_eq!(
            verdict(&history(vec![], true), FROM, TO),
            Verdict::NotDeployed
        );
    }

    /// A shallow clone that ends before the revision in force cannot say, and
    /// a change it does hold inside the window is still a change.
    #[test]
    fn a_shallow_history_is_unavailable_unless_it_shows_a_change() {
        assert_eq!(
            verdict(&history(vec![], false), FROM, TO),
            Verdict::Unavailable
        );
        assert_eq!(
            verdict(
                &history(vec![revision(TO + DAY, Some("a"))], false),
                FROM,
                TO
            ),
            Verdict::Unavailable
        );
        assert_eq!(
            verdict(
                &history(vec![revision(FROM + DAY, Some("a"))], false),
                FROM,
                TO
            ),
            Verdict::Changed
        );
        // A revision in force that the walk reached is enough, complete or not.
        assert_eq!(
            in_force(&verdict(
                &history(vec![revision(FROM - DAY, Some("a"))], false),
                FROM,
                TO
            )),
            Some(FROM - DAY)
        );
    }

    /// `changed_in` alone: the same boundaries, for a deployment-state shard.
    #[test]
    fn changed_in_is_open_at_the_start_and_closed_below_the_end() {
        let at =
            |seconds: i64| changed_in(&history(vec![revision(seconds, Some("a"))], true), FROM, TO);
        assert!(!at(FROM));
        assert!(at(FROM + 1));
        assert!(at(TO - 1));
        assert!(!at(TO));
        assert!(!changed_in(&history(vec![], true), FROM, TO));
    }
}
