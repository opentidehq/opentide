//! What the proofs of a step's parts need beside [`same_says`]: that a part is smaller than
//! what it stands in, and that an expression says the same as itself.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{Expr, lemma_parts_smaller, parts_of, same_says};
use vstd::prelude::*;

verus! {

/// A part of an expression is smaller than it.
pub proof fn lemma_part_is_smaller(e: Expr, i: int)
    requires
        0 <= i < parts_of(e).len(),
    ensures
        is_smaller_than(parts_of(e)[i], e),
{
    lemma_parts_smaller(e);
    assert(is_smaller_than(parts_of(e)[i], e));
}

/// An expression says the same as itself.
pub proof fn lemma_same_as_itself(e: Expr)
    ensures
        same_says(e, e),
    decreases e,
{
    assert forall|i: int| 0 <= i < parts_of(e).len() implies same_says(
        #[trigger] parts_of(e)[i],
        parts_of(e)[i],
    ) by {
        lemma_part_is_smaller(e, i);
        lemma_same_as_itself(parts_of(e)[i]);
    }
}

} // verus!
