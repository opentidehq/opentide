//! The contract between CQL's two halves: when a row of the module is the row
//! that a condition or a value is asked of.
//!
//! The proof of a condition starts from [`fits`] and gives `told::true_when`
//! with [`holds`](super::meaning::holds); that of a value gives `told::worth`
//! with [`value`](super::meaning::value). The proof of a stage has to show that
//! the rows it gives fit the columns it leaves. Neither unfolds the other's
//! meaning.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, Layout, read};

verus! {

/// What is asked of a row that no list function looks into.
pub open spec fn asked_of(w: World, query: Text, cols: Layout, row: Record) -> Asked {
    Asked {
        env: w.env,
        own: w.module.tokenizers,
        query,
        now: w.run.now,
        start: w.run.start,
        end: w.run.end,
        row,
        cols,
        held: Map::empty(),
    }
}

/// Whether a value is a number.
pub open spec fn numeral(v: Value) -> bool {
    v is Int || v is Real
}

/// Whether a row has what the layout says of its columns: a number or nothing
/// where it says a number, and a list or nothing where it says a list. A list of
/// one element may be that element.
pub open spec fn laid_out(q: Asked) -> bool {
    &&& forall|name: Text| #[trigger]
        q.cols.numbers.contains(name) ==> numeral(read(q, name)) || read(q, name) is Missing
    &&& forall|name: Text| #[trigger]
        q.cols.numbers.contains(name) ==> q.cols.made.contains(name) && !q.cols.lists.contains(name)
}

/// Whether a place of the module sees what `q` is asked of: the same answers,
/// run and row, the elements that are looked at under their names, and columns
/// that hold what the layout says.
pub open spec fn fits(q: Asked, w: World, at: Scope) -> bool {
    &&& q.env == w.env
    &&& q.own == w.module.tokenizers
    &&& q.now == w.run.now
    &&& q.start == w.run.start
    &&& q.end == w.run.end
    &&& q.row == at.row
    &&& forall|name: Text| #[trigger]
        q.cols.elements.contains_key(name) ==> q.held.contains_key(q.cols.elements[name])
            && at.elements.contains_key(q.cols.elements[name]) && at.elements[q.cols.elements[name]]
            == q.held[q.cols.elements[name]]
    &&& laid_out(q)
}

/// A row that no list function looks into fits where its place has the row, and
/// the columns hold what the layout says.
pub proof fn lemma_a_row_fits(w: World, query: Text, cols: Layout, at: Scope)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        laid_out(asked_of(w, query, cols, at.row)),
    ensures
        fits(asked_of(w, query, cols, at.row), w, at),
{
}

} // verus!
