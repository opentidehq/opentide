//! What a query with its exclusions gives: the rows that the query finds and that no
//! exclusion describes. Each language says of its own trees what the two are, in its
//! `excluded`.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope, Stop, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Module;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::related::same_rows;
#[cfg(verus_keep_ghost)]
use crate::told::{kept, rows::within};

verus! {

/// Of some rows those that are `found`, and of these the ones that are not `described`, in
/// their order. It stops where the reading of the rows does.
pub open spec fn without(
    rows: Fate<Table>,
    found: spec_fn(Record) -> bool,
    described: spec_fn(Record) -> bool,
) -> Fate<Table> {
    match rows {
        Err(stop) => Err(stop),
        Ok(rows) => less(Ok(kept(rows, found)), described),
    }
}

/// Of some rows those that are not `described`, in their order.
pub open spec fn less(rows: Fate<Table>, described: spec_fn(Record) -> bool) -> Fate<Table> {
    match rows {
        Err(stop) => Err(stop),
        Ok(rows) => Ok(kept(rows, |row: Record| !described(row))),
    }
}

/// The rows a query with its exclusions holds for, where it holds for what is found and
/// not described.
pub proof fn lemma_without(
    rows: Table,
    holds: spec_fn(Record) -> bool,
    found: spec_fn(Record) -> bool,
    described: spec_fn(Record) -> bool,
)
    requires
        forall|row: Record| #[trigger] holds(row) == (found(row) && !described(row)),
    ensures
        without(Ok(rows), found, described) == Ok::<Table, Stop>(kept(rows, holds)),
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        lemma_without(rows.drop_last(), holds, found, described);
        let one = rows.last();
        assert(holds(one.row) == (found(one.row) && !described(one.row)));
        let some = kept(rows.drop_last(), found);
        assert(some.push(one).drop_last() =~= some);
    }
}

/// A plan that is named gives what it gave.
pub proof fn lemma_named_gives(m: Module, n: Module, name: Seq<char>, w: World, at: Scope)
    requires
        same_rows(m, n),
        m.plans.dom().contains(name),
        admits(w.module, w.env),
    ensures
        n.plans.dom().contains(name),
        table(w, n.plans[name], at) == table(w, m.plans[name], at),
{
    assert(within(at, at));
}

} // verus!
