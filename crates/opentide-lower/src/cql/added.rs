//! The node of `match()` that adds a row's columns to the events, for one key.
//!
//! What is proved: an inner `apply` whose plan gives one row for a key that the file has,
//! and none for another, keeps the input's rows whose key the file has, each once, in their
//! order, with the columns of the row that the plan gives laid over it ([`lemma_added`]).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table, Tuple};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::merged;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value};

#[cfg(verus_keep_ghost)]
use super::unmatched::lemma_one_passed;
#[cfg(verus_keep_ghost)]
use crate::told::applied::{is_run_of, passed_in};
#[cfg(verus_keep_ghost)]
use crate::told::joined::{laid, lemma_apply_known};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, kept};

verus! {

/// The table that a plan gives for a key: one row where the key is met, and else none.
pub open spec fn one_or_none(met: bool, row: Record) -> Table {
    if met {
        seq![Tuple { row, behind: Set::empty() }]
    } else {
        Seq::empty()
    }
}

/// A row of the input with the columns of the row found for it laid over.
pub open spec fn with_found(one: Tuple, found: Record) -> Tuple {
    Tuple { row: merged(one.row, found), behind: one.behind }
}

/// The input's rows whose key is met, each with what is found for it.
pub open spec fn added(
    rows: Table,
    met: spec_fn(Record) -> bool,
    found: spec_fn(Record) -> Record,
) -> Table {
    kept(rows, met).map_values(|one: Tuple| with_found(one, found(one.row)))
}

/// What one row of the input gives behind the apply.
proof fn lemma_one_added(one: Tuple, met: bool, found: Record)
    ensures
        laid(one, one_or_none(met, found), false) == if met {
            seq![with_found(one, found)]
        } else {
            Seq::<Tuple>::empty()
        },
{
    let made = laid(one, one_or_none(met, found), false);
    if met {
        assert(one.behind.union(Set::empty()) =~= one.behind);
        assert(made =~= seq![with_found(one, found)]);
    } else {
        assert(made =~= Seq::<Tuple>::empty());
    }
}

/// Row by row.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
proof fn lemma_all_added(
    rows: Table,
    met: spec_fn(Record) -> bool,
    found: spec_fn(Record) -> Record,
)
    ensures
        Seq::new(
            rows.len(),
            |i: int| laid(rows[i], one_or_none(met(rows[i].row), found(rows[i].row)), false),
        ).flatten() == added(rows, met, found),
    decreases rows.len(),
{
    let pred = |t: Tuple| met(t.row);
    let over = |one: Tuple| with_found(one, found(one.row));
    let each = |rows: Table|
        Seq::new(
            rows.len(),
            |i: int| laid(rows[i], one_or_none(met(rows[i].row), found(rows[i].row)), false),
        );
    reveal_with_fuel(Seq::filter, 2);
    if rows.len() == 0 {
        assert(each(rows).flatten() =~= Seq::<Tuple>::empty());
        assert(rows.filter(pred) =~= Seq::<Tuple>::empty());
        assert(added(rows, met, found) =~= Seq::<Tuple>::empty());
    } else {
        let rest = rows.drop_last();
        let last = rows.last();
        lemma_all_added(rest, met, found);
        assert(each(rows) =~= each(rest).push(each(rows).last()));
        each(rest).lemma_flatten_push(each(rows).last());
        lemma_one_added(last, met(last.row), found(last.row));
        assert(rows =~= rest + seq![last]);
        Seq::filter_distributes_over_add(rest, seq![last], pred);
        assert(seq![last].drop_last() =~= Seq::<Tuple>::empty());
        assert(seq![last].filter(pred) =~= if met(last.row) {
            seq![last]
        } else {
            Seq::<Tuple>::empty()
        });
        assert(kept(rows, met) == rows.filter(pred));
        assert(kept(rest, met) == rest.filter(pred));
        assert(added(rows, met, found) =~= added(rest, met, found) + if met(last.row) {
            seq![over(last)]
        } else {
            Seq::<Tuple>::empty()
        });
    }
}

/// An inner `apply` by one key whose plan gives one row or none.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
pub proof fn lemma_added(
    w: World,
    p: means::Plan,
    at: Scope,
    key: spec_fn(Record) -> Value,
    good: spec_fn(Record) -> bool,
    met: spec_fn(Value) -> bool,
    found: spec_fn(Value) -> Record,
)
    requires
        p matches means::Plan::Apply { input: read, params, plan, left, max, .. } && {
            &&& !left
            &&& max is None
            &&& params.len() == 1
            &&& forall|here: Scope|
                within(here, at) && good(here.row) ==> #[trigger] gives(
                    w,
                    params[0].1,
                    here,
                    key(here.row),
                )
            &&& forall|here: Scope, row: Record|
                good(row) && #[trigger] is_run_of(here, at, passed_in(params, seq![key(row)]))
                    ==> table(w, *plan, here) == Ok::<Table, Stop>(
                    one_or_none(met(key(row)), found(key(row))),
                )
            &&& table(w, *read, at.part(0)) matches Ok(rows) ==> forall|i: int|
                0 <= i < rows.len() ==> good((#[trigger] rows[i]).row)
        },
    ensures
        p matches means::Plan::Apply { input: read, .. } && table(w, p, at) == match table(
            w,
            *read,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(
                added(rows, |row: Record| met(key(row)), |row: Record| found(key(row))),
            ),
        },
{
    let read = *p->Apply_input;
    let params = p->Apply_params;
    let plan = *p->Apply_plan;
    let values = |row: Record| seq![key(row)];
    let inner = |given: Record| one_or_none(met(given[0].1), found(given[0].1));
    assert forall|here: Scope, k: int|
        within(here, at) && good(here.row) && 0 <= k < params.len() implies #[trigger] gives(
        w,
        params[k].1,
        here,
        values(here.row)[k],
    ) by {
        assert(gives(w, params[0].1, here, key(here.row)));
    }
    assert forall|here: Scope, row: Record|
        good(row) && #[trigger] is_run_of(here, at, passed_in(params, values(row))) implies table(
        w,
        plan,
        here,
    ) == Ok::<Table, Stop>(inner(passed_in(params, values(row)))) by {
        lemma_one_passed(params, key(row));
    }
    lemma_apply_known(w, p, at, values, good, inner);
    let there = |row: Record| met(key(row));
    let over = |row: Record| found(key(row));
    if let Ok(rows) = table(w, read, at.part(0)) {
        let want = Seq::new(
            rows.len(),
            |i: int| laid(rows[i], one_or_none(there(rows[i].row), over(rows[i].row)), false),
        );
        let got = Seq::new(
            rows.len(),
            |i: int| laid(rows[i], inner(passed_in(params, values(rows[i].row))), false),
        );
        assert forall|i: int| 0 <= i < rows.len() implies got[i] == #[trigger] want[i] by {
            lemma_one_passed(params, key(rows[i].row));
        }
        assert(got =~= want);
        lemma_all_added(rows, there, over);
    }
}

} // verus!
