//! Whether a run that sent failed: the one decision its exit code is made of.
//!
//! A sender flags the run as it goes. A row that failed with no flag would
//! read as failed in a run that exits 0, so the rows are asked too (#4804).
//!
//! Proved with Verus: a run is called completed only when nothing flagged it,
//! planning refused no rule, every platform and tenant could be used, and each
//! row was deployed or skipped; and then always. What the exit code is of a
//! failed run is proved in `commands::result`. A normal build erases the specs
//! and proofs.

use vstd::prelude::*;

/// What became of one planned rule on one tenant, as its row says.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RowStatus {
    /// Sent, or found as it should be.
    Deployed,
    /// Not sent, by the run's own choice.
    Skipped,
    /// Refused or lost: the row says why.
    Failed,
    /// Not sent, because something before it failed.
    NotAttempted,
}

impl RowStatus {
    /// Its name in `results` and in `summary`.
    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::Deployed => "deployed",
            Self::Skipped => "skipped",
            Self::Failed => "failed",
            Self::NotAttempted => "not_attempted",
        }
    }
}

#[verus_verify]
impl RowStatus {
    /// Whether the row is of a run that failed.
    #[verus_spec(r => ensures r == !self.is_settled())]
    const fn fails(self) -> bool {
        match self {
            Self::Failed | Self::NotAttempted => true,
            Self::Deployed | Self::Skipped => false,
        }
    }
}

/// Whether a run that sent to its platforms failed. `flagged`: the sender
/// reported a failure. `refused`: planning refused a rule. `unusable`: the
/// platforms and tenants that could not be used. `rows`: a status per row.
#[verus_spec(r => ensures !r == completed(flagged, refused, unusable as nat, rows@))]
pub(super) fn run_failed(
    flagged: bool,
    refused: bool,
    unusable: usize,
    rows: &[RowStatus],
) -> bool {
    if flagged || refused || unusable > 0 {
        return true;
    }
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= rows.len(),
            !flagged && !refused && unusable == 0,
            forall|i: int| 0 <= i < at ==> (#[trigger] rows@[i]).is_settled(),
        decreases rows.len() - at,
    ))]
    while at < rows.len() {
        if rows[at].fails() {
            return true;
        }
        at += 1;
    }
    false
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

impl RowStatus {
    /// Deployed, or skipped by the run's own choice.
    pub open spec fn is_settled(self) -> bool {
        self is Deployed || self is Skipped
    }
}

/// A run that may exit 0.
pub open spec fn completed(
    flagged: bool,
    refused: bool,
    unusable: nat,
    rows: Seq<RowStatus>,
) -> bool {
    &&& !flagged
    &&& !refused
    &&& unusable == 0
    &&& forall|i: int| 0 <= i < rows.len() ==> (#[trigger] rows[i]).is_settled()
}

} // verus!

#[cfg(test)]
mod tests {
    use super::RowStatus::{Deployed, Failed, NotAttempted, Skipped};
    use super::*;

    #[test]
    fn a_row_that_failed_or_was_not_attempted_fails_a_run_nothing_flagged() {
        for bad in [Failed, NotAttempted] {
            for rows in [
                [bad, Deployed, Skipped],
                [Deployed, bad, Skipped],
                [Deployed, Skipped, bad],
            ] {
                assert!(run_failed(false, false, 0, &rows), "{rows:?}");
            }
        }
        assert!(!run_failed(false, false, 0, &[Deployed, Skipped]));
        assert!(!run_failed(false, false, 0, &[]));
    }

    #[test]
    fn a_flag_a_refused_rule_or_an_unusable_tenant_fails_a_run_whose_rows_are_settled() {
        assert!(run_failed(true, false, 0, &[Deployed]));
        assert!(run_failed(false, true, 0, &[Deployed]));
        assert!(run_failed(false, false, 1, &[Deployed]));
    }

    #[test]
    fn the_names_are_the_published_ones() {
        assert_eq!(
            [Deployed, Skipped, Failed, NotAttempted].map(RowStatus::as_str),
            ["deployed", "skipped", "failed", "not_attempted"]
        );
    }
}
