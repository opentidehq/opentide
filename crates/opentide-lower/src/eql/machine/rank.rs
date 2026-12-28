//! One order of all events that keeps time and tiebreaker, in which the events that are read stand
//! as the node breaks their ties.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::Sequence;
use opentide_semantics::sequence::{Search, SequenceOf};
use vstd::prelude::*;

use super::stands_as;
use crate::eql::meaning::sequences::is_rank;
use crate::eql::meaning::steps::Log;
use crate::eql::mirrors::{is_told, mirrors};
use crate::told::pending::{Readings, is_ranked, is_search, is_waiting, rows_agree};

verus! {

/// Such an order.
pub proof fn lemma_rank(log: Log, q: Sequence, s: SequenceOf, r: Readings, x: Search) -> (rank: Seq<
    int,
>)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        is_search(x, s, r),
        is_told(log, q, s.ties),
        rows_agree(x) ==> is_ranked(x),
        rows_agree(x),
    ensures
        is_rank(log, rank),
        stands_as(log, x, rank),
{
    admit();
    Seq::empty()
}

} // verus!
