//! Which (rule, tenant) pairs `opentide drift` compares, and which it reports as
//! not compiled, decided before anything is read (#4223): a rule that does not
//! compile for a platform no longer stops the comparison of every other rule.
//!
//! Proved with Verus, for every selection: [`split`] puts every selected pair
//! (its index in the plan's order) in exactly one of two lists, `compare` when
//! it compiled and `failed` when it did not, each in the plan's order, and
//! neither list holds an index that was not selected
//! (`theorem_exactly_once`); [`Split::may_be_in_sync`] is false whenever a pair
//! did not compile, or a rule was refused before it was planned. The command
//! reports each failed pair as `unreadable` with its reason, which keeps the
//! run from `passed` (`drift_incomplete`). A normal build erases the specs and
//! proofs.

use vstd::prelude::*;

/// The selected pairs, split: the indexes of those compared and of those that
/// did not compile, each in the order of the selection.
#[verus_verify]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Split {
    /// The pairs read back from their tenant.
    pub compare: Vec<usize>,
    /// The pairs whose rule did not compile for the platform: reported, never
    /// read.
    pub failed: Vec<usize>,
}

/// The pairs of a selection whose `fails` says whether each did not compile,
/// split ([`Split`]): every index of `fails` lands in exactly one list, by its
/// own flag, in order.
#[verus_spec(r =>
    ensures
        split_of(fails@, r.compare@, r.failed@),
)]
pub fn split(fails: &[bool]) -> Split {
    let mut compare: Vec<usize> = Vec::new();
    let mut failed: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= fails@.len(),
            compare@.len() + failed@.len() == i,
            routed(fails@, compare@, i as int, false),
            routed(fails@, failed@, i as int, true),
            forall|j: int|
                0 <= j < i ==> if fails@[j] {
                    failed@.contains(j as usize)
                } else {
                    compare@.contains(j as usize)
                },
        decreases fails@.len() - i,
    ))]
    while i < fails.len() {
        proof! {
            lemma_push_keeps(compare@, failed@, fails@, i as int);
        }
        proof_decl! {
            let ghost before_compare = compare@;
            let ghost before_failed = failed@;
        }
        if fails[i] {
            failed.push(i);
        } else {
            compare.push(i);
        }
        proof! {
            assert forall|j: int| 0 <= j < i + 1 implies if fails@[j] {
                failed@.contains(j as usize)
            } else {
                compare@.contains(j as usize)
            } by {
                if j == i {
                    if fails@[j] {
                        assert(failed@[failed@.len() - 1] == j as usize);
                    } else {
                        assert(compare@[compare@.len() - 1] == j as usize);
                    }
                } else if fails@[j] {
                    // What was in the list before the push still is.
                    let k = choose|k: int|
                        0 <= k < before_failed.len() && before_failed[k] == j as usize;
                    assert(failed@[k] == before_failed[k]);
                } else {
                    let k = choose|k: int|
                        0 <= k < before_compare.len() && before_compare[k] == j as usize;
                    assert(compare@[k] == before_compare[k]);
                }
            }
        }
        i += 1;
    }
    Split { compare, failed }
}

#[verus_verify]
impl Split {
    /// Whether the run may be reported in sync: no pair failed to compile, and
    /// no rule (`refused` of them) was refused before it was planned.
    #[verus_spec(r => ensures r == (self.failed@.len() == 0 && refused == 0))]
    pub fn may_be_in_sync(&self, refused: usize) -> bool {
        self.failed.is_empty() && refused == 0
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// `list` holds, in increasing order, only indexes below `bound` whose flag is
/// `flag`.
pub open spec fn routed(fails: Seq<bool>, list: Seq<usize>, bound: int, flag: bool) -> bool {
    &&& bound <= fails.len()
    &&& forall|k: int|
        0 <= k < list.len() ==> (#[trigger] list[k] as int) < bound && fails[list[k] as int] == flag
    &&& forall|k: int, l: int| 0 <= k < l < list.len() ==> #[trigger] list[k] < #[trigger] list[l]
}

/// The split of a selection: both lists routed by flag, in order, and every
/// index in the list of its flag.
pub open spec fn split_of(fails: Seq<bool>, compare: Seq<usize>, failed: Seq<usize>) -> bool {
    &&& compare.len() + failed.len() == fails.len()
    &&& routed(fails, compare, fails.len() as int, false)
    &&& routed(fails, failed, fails.len() as int, true)
    &&& forall|i: int|
        0 <= i < fails.len() ==> if fails[i] {
            failed.contains(i as usize)
        } else {
            compare.contains(i as usize)
        }
}

/// Pushing `i` onto either list keeps it routed below `i + 1`.
proof fn lemma_push_keeps(compare: Seq<usize>, failed: Seq<usize>, fails: Seq<bool>, i: int)
    requires
        0 <= i < fails.len(),
        i <= usize::MAX,
        routed(fails, compare, i, false),
        routed(fails, failed, i, true),
    ensures
        fails[i] ==> routed(fails, failed.push(i as usize), i + 1, true),
        !fails[i] ==> routed(fails, compare.push(i as usize), i + 1, false),
        routed(fails, compare, i + 1, false),
        routed(fails, failed, i + 1, true),
{
    let f2 = failed.push(i as usize);
    let c2 = compare.push(i as usize);
    assert forall|k: int| 0 <= k < f2.len() implies (#[trigger] f2[k] as int) < i + 1 by {
        if k < failed.len() {
            assert(f2[k] == failed[k]);
        }
    }
    assert forall|k: int| 0 <= k < c2.len() implies (#[trigger] c2[k] as int) < i + 1 by {
        if k < compare.len() {
            assert(c2[k] == compare[k]);
        }
    }
    assert forall|k: int, l: int| 0 <= k < l < f2.len() implies #[trigger] f2[k]
        < #[trigger] f2[l] by {
        if l < failed.len() {
            assert(f2[k] == failed[k] && f2[l] == failed[l]);
        } else {
            assert(f2[k] == failed[k]);
        }
    }
    assert forall|k: int, l: int| 0 <= k < l < c2.len() implies #[trigger] c2[k]
        < #[trigger] c2[l] by {
        if l < compare.len() {
            assert(c2[k] == compare[k] && c2[l] == compare[l]);
        } else {
            assert(c2[k] == compare[k]);
        }
    }
    if fails[i] {
        assert forall|k: int| 0 <= k < f2.len() implies fails[#[trigger] f2[k] as int] == true by {
            if k < failed.len() {
                assert(f2[k] == failed[k]);
            }
        }
    } else {
        assert forall|k: int| 0 <= k < c2.len() implies fails[#[trigger] c2[k] as int] == false by {
            if k < compare.len() {
                assert(c2[k] == compare[k]);
            }
        }
    }
}

/// Every selected index is in exactly one list, and each list holds it once;
/// neither holds an index that was not selected.
pub proof fn theorem_exactly_once(fails: Seq<bool>, compare: Seq<usize>, failed: Seq<usize>, i: int)
    requires
        split_of(fails, compare, failed),
    ensures
        0 <= i < fails.len() ==> (compare.contains(i as usize) != failed.contains(i as usize)),
        forall|k: int, l: int| 0 <= k < l < compare.len() ==> compare[k] != compare[l],
        forall|k: int, l: int| 0 <= k < l < failed.len() ==> failed[k] != failed[l],
        forall|k: int| 0 <= k < compare.len() ==> 0 <= #[trigger] compare[k] < fails.len(),
        forall|k: int| 0 <= k < failed.len() ==> 0 <= #[trigger] failed[k] < fails.len(),
{
    if 0 <= i < fails.len() {
        assert(if fails[i] {
            failed.contains(i as usize)
        } else {
            compare.contains(i as usize)
        });
        if compare.contains(i as usize) && failed.contains(i as usize) {
            let a = choose|k: int| 0 <= k < compare.len() && compare[k] == i as usize;
            let b = choose|k: int| 0 <= k < failed.len() && failed[k] == i as usize;
            assert(fails[compare[a] as int] == false);
            assert(fails[failed[b] as int] == true);
        }
    }
    assert forall|k: int, l: int| 0 <= k < l < compare.len() implies compare[k] != compare[l] by {
        assert(compare[k] < compare[l]);
    }
    assert forall|k: int, l: int| 0 <= k < l < failed.len() implies failed[k] != failed[l] by {
        assert(failed[k] < failed[l]);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// Each pair lands in the list of its own flag, in order, whatever the mix.
    #[test]
    fn every_pair_lands_once_by_its_flag() {
        assert_eq!(split(&[]), Split::default());
        assert_eq!(
            split(&[false, true, false, true, true]),
            Split {
                compare: vec![0, 2],
                failed: vec![1, 3, 4],
            }
        );
        assert_eq!(
            split(&[true]),
            Split {
                compare: vec![],
                failed: vec![0],
            }
        );
        assert_eq!(
            split(&[false, false]),
            Split {
                compare: vec![0, 1],
                failed: vec![],
            }
        );
    }

    /// A run is never in sync with a pair not compiled or a rule refused.
    #[test]
    fn a_failure_keeps_the_run_from_in_sync() {
        assert!(split(&[false, false]).may_be_in_sync(0));
        assert!(!split(&[false, false]).may_be_in_sync(1));
        assert!(!split(&[false, true]).may_be_in_sync(0));
        assert!(!split(&[true]).may_be_in_sync(2));
        assert!(split(&[]).may_be_in_sync(0));
    }
}
