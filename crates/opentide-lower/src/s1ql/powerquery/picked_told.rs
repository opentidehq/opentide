//! That the first row of each group, as a `keep` picks them, is the first of its group in one
//! order of the whole table.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Table as Tuples, is_order};
use opentide_semantics::keys::Group;
use opentide_semantics::value::{Record, Value};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

use crate::told::best::is_best_of_each;
use crate::told::rows::is_sorted;

verus! {

/// Whether each pick is the first of its group in an order.
pub open spec fn picks_first(groups: Seq<Group>, picks: Seq<int>, turn: Seq<int>) -> bool {
    forall|g: int, a: int, b: int|
        #![trigger picks[g], turn[a], turn[b]]
        0 <= g < groups.len() && 0 <= a < b < turn.len() && turn[b] == picks[g]
            ==> !groups[g].rows.contains(turn[a])
}

/// What no other of its group stands before may come first: one order of the table has every
/// pick before the rest of its group.
#[verifier::external_body]  // TEMP
pub proof fn lemma_picks_first(
    rows: Tuples,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    picks: Seq<int>,
    out: Tuples,
) -> (turn: Seq<int>)
    requires
        is_best_of_each(rows, keys, by, values, groups, picks, out),
        forall|row: Record| (#[trigger] keys(row)).len() == 1,
        forall|row: Record| (#[trigger] values(row)).len() == by.len(),
    ensures
        is_order(turn, rows.len()),
        is_sorted(rows, turn, by, values),
        picks_first(groups, picks, turn),
{
    arbitrary()
}

} // verus!
