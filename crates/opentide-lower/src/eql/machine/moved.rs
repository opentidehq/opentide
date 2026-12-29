//! What one row does to what waits for its key, at each stage at once.
//!
//! The node goes through the stages from the last down, and each reads the stage below it as it
//! was before the row. So what a row does to a stage is said by what waited before it.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::sequence::{Entry, Found, Search, at_slot, extends};
use vstd::prelude::*;

use crate::told::pending::{Held, Readings, moved, stands_whole};

verus! {

/// What a row at the stage `i` would follow: nothing at the first, and what waits below at a
/// later one.
pub open spec fn before_of(held: Held, i: int) -> Option<Found> {
    if i == 0 {
        Some(Seq::empty())
    } else if held.contains_key(i - 1) {
        Some(held[i - 1])
    } else {
        None
    }
}

/// Whether the stage `i` takes a row.
pub open spec fn takes(x: Search, r: Readings, held: Held, row: Entry, i: int) -> bool {
    &&& 0 <= i < x.wanted.len()
    &&& at_slot(x, row, i) matches Some(own) && before_of(held, i) matches Some(found) && extends(
        x,
        found,
        own,
    ) && (r.passes)(x.slots[x.wanted[i]].step, own, found)
}

/// What a stage that takes a row then has.
pub open spec fn grown(x: Search, held: Held, row: Entry, i: int) -> Found {
    before_of(held, i)->0.push(at_slot(x, row, i)->0)
}

/// What a row does, for the stages below `n`: each that takes it gets what waited below and the
/// row, and that no longer waits below.
pub proof fn lemma_moved(x: Search, r: Readings, held: Held, row: Entry, n: nat)
    requires
        n <= x.wanted.len(),
        forall|j: int| #[trigger] held.contains_key(j) ==> 0 <= j < x.wanted.len() - 1,
    ensures
        ({
            let (after, done) = moved(x, r, held, row, n);
            let last = x.wanted.len() - 1;
            &&& forall|j: int| #[trigger]
                after.contains_key(j) <==> if j < n && takes(x, r, held, row, j) {
                    j < last
                } else if j + 1 < n && takes(x, r, held, row, j + 1) {
                    false
                } else {
                    held.contains_key(j)
                }
            &&& forall|j: int| #[trigger]
                after.contains_key(j) ==> after[j] == if j < n && takes(x, r, held, row, j) {
                    grown(x, held, row, j)
                } else {
                    held[j]
                }
            &&& done == if n == x.wanted.len() && takes(x, r, held, row, last) && stands_whole(
                x,
                r,
                grown(x, held, row, last),
            ) {
                seq![grown(x, held, row, last)]
            } else {
                Seq::<Found>::empty()
            }
        }),
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        let below = i as nat;
        if takes(x, r, held, row, i) {
            let cleared = held.remove(i - 1);
            let next = if n == x.wanted.len() {
                cleared
            } else {
                cleared.insert(i, grown(x, held, row, i))
            };
            assert forall|j: int| #[trigger] next.contains_key(j) implies 0 <= j < x.wanted.len()
                - 1 by {
                if held.contains_key(j) {
                }
            }
            assert forall|m: int| m < i implies #[trigger] takes(x, r, next, row, m) == takes(
                x,
                r,
                held,
                row,
                m,
            ) && grown(x, next, row, m) == grown(x, held, row, m) by {
                assert(before_of(next, m) == before_of(held, m));
            }
            lemma_moved(x, r, next, row, below);
            assert(moved(x, r, held, row, n).0 == moved(x, r, next, row, below).0);
            if n == x.wanted.len() {
                assert(moved(x, r, next, row, below).1 == Seq::<Found>::empty());
                assert(seq![grown(x, held, row, i)] + Seq::<Found>::empty() =~= seq![
                    grown(x, held, row, i),
                ]);
            }
        } else {
            lemma_moved(x, r, held, row, below);
            assert(moved(x, r, held, row, n) == moved(x, r, held, row, below));
        }
    }
}

} // verus!
