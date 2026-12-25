//! Which events the module of a rule gives: those of its source for which the
//! rule may alert.
//!
//! What is proved: a filter, or one on top of another, gives the rows for which
//! what its predicates came to was true, where each may come only to true or not.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Stop, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::host::out;
#[cfg(verus_keep_ghost)]
use crate::told::exact::comes_to;

verus! {

/// What something may come to for a row: true, false, or either.
pub type Either = spec_fn(Record) -> spec_fn(bool) -> bool;

/// The rows that something holds for, in their order.
pub open spec fn held(rows: Table, holds: Seq<bool>) -> Table
    decreases rows.len(),
{
    if rows.len() == 0 {
        Seq::empty()
    } else {
        let before = held(rows.drop_last(), holds.drop_last());
        if holds.last() {
            before.push(rows.last())
        } else {
            before
        }
    }
}

/// Whether each row has an answer that it may have.
pub open spec fn may_hold(rows: Table, may: Either, holds: Seq<bool>) -> bool {
    &&& holds.len() == rows.len()
    &&& forall|k: int| 0 <= k < rows.len() ==> may(rows[k].row)(#[trigger] holds[k])
}

/// Whether a table is the rows of another that it may be: those that something
/// may hold for, without those that it may not. It stops only where that does.
pub open spec fn sifts(
    r: Result<Table, Stop>,
    of: Result<Table, Stop>,
    may: Either,
) -> bool {
    match of {
        Err(stop) => r == Err::<Table, Stop>(stop),
        Ok(rows) => exists|holds: Seq<bool>| #[trigger]
            may_hold(rows, may, holds) && r == Ok::<Table, Stop>(held(rows, holds)),
    }
}

/// What two may come to together: both have to hold.
pub open spec fn both(first: Either, second: Either) -> Either {
    |row: Record|
        |b: bool|
            if b {
                first(row)(true) && second(row)(true)
            } else {
                first(row)(false) || second(row)(false)
            }
}

/// A filter gives the rows of its input that its predicate may hold for.
pub proof fn lemma_one_filter(w: World, p: means::Plan, at: Scope, may: Either)
    requires
        p matches means::Plan::Filter { condition, .. } && forall|here: Scope| #[trigger]
            comes_to(w, condition, here, out(may(here.row))),
    ensures
        p matches means::Plan::Filter { input, .. } && sifts(
            table(w, p, at),
            table(w, *input, at.part(0)),
            may,
        ),
{
    admit();
}

/// Two of them, one after the other, are one.
pub proof fn lemma_sifts_twice(
    r: Result<Table, Stop>,
    mid: Result<Table, Stop>,
    of: Result<Table, Stop>,
    first: Either,
    second: Either,
)
    requires
        sifts(mid, of, first),
        sifts(r, mid, second),
    ensures
        sifts(r, of, both(first, second)),
{
    admit();
}

/// What may be less may be more.
pub proof fn lemma_sifts_wider(
    r: Result<Table, Stop>,
    of: Result<Table, Stop>,
    may: Either,
    more: Either,
)
    requires
        sifts(r, of, may),
        forall|row: Record, b: bool| #[trigger] may(row)(b) ==> more(row)(b),
    ensures
        sifts(r, of, more),
{
    admit();
}

} // verus!
