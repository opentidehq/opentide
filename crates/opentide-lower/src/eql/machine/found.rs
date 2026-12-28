//! What the node finds for all keys together is what the meaning finds: each occurrence once,
//! every key, in the order of their last events.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::Sequence;
use opentide_semantics::sequence::{Found, Search, SequenceOf, Shared, turn};
use vstd::prelude::*;

use super::is_set;
use crate::eql::meaning::sequences::{Occurrence, finds_in};
use crate::eql::meaning::steps::Log;
use crate::eql::mirrors::are_occurrences;
use crate::told::pending::{
    Readings, all_of, each_before, found_of, gone_through, of_key, read_in_order, whole,
};

verus! {

/// The occurrences that what the node finds are.
pub proof fn lemma_finds(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    found: Seq<Found>,
) -> (occurrences: Seq<Occurrence>)
    requires
        is_set(log, q, s, r, x, rank),
        forall|k: Shared| #[trigger]
            found_of(found, k) == gone_through(x, r, of_key(read_in_order(x), k)).1,
        forall|i: int| 0 <= i < found.len() ==> whole(x, #[trigger] found[i]),
        forall|i: int, j: int|
            0 <= i < j < found.len() ==> turn(x.broken, (#[trigger] found[i]).last().who) <= turn(
                x.broken,
                (#[trigger] found[j]).last().who,
            ),
    ensures
        are_occurrences(log, found, occurrences),
        finds_in(log, q, rank, occurrences),
        forall|a: int, b: int|
            0 <= a < found.len() && 0 <= b < found[a].len() ==> all_of(x).contains(
                #[trigger] found[a][b],
            ),
        forall|a: int| 0 <= a < found.len() ==> each_before(x, #[trigger] found[a]),
{
    admit();
    Seq::empty()
}

} // verus!
