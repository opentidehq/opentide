//! An `apply` whose plan may stop (#5243): the rows of each run beside the row it is for, up to
//! the first stop.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop, Table as Tuples, Tuple, each_row};
use opentide_semantics::equation::{apply_is, giving};
use opentide_semantics::keys::set;
use opentide_semantics::meaning::{World, sets, table};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::{self, merged};
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

use crate::told::applied::{beside, is_run_of, lemma_passed, passed_in};
use crate::told::gives as term_gives;
use crate::told::rows::{lemma_each_row_alike, within};

verus! {

/// Where the plan of an `apply` at `at` runs for the row with this number, which is passed
/// these parameters.
pub(in crate::kql) open spec fn run_at(at: Scope, i: int, row: Record, given: Record) -> Scope {
    Scope { row: Seq::empty(), ..at.part(9).on(i as nat, row).part(1).given(given) }
}

/// What the run for one row gives.
pub(in crate::kql) open spec fn run_gives(
    w: World,
    plan: means_as::Plan,
    at: Scope,
    i: int,
    of: Tuple,
    given: Record,
) -> Fate<Tuples> {
    match table(w, plan, run_at(at, i, of.row, given)) {
        Err(stop) => Err(stop),
        Ok(found) => Ok(beside(of, found)),
    }
}

/// An `apply` with no limit that keeps no row without one: each run in turn.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_apply_each(
    w: World,
    p: means_as::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        p matches means_as::Plan::Apply { params, left, max, .. } && {
            &&& !left
            &&& max is None
            &&& forall|here: Scope, k: int|
                within(here, at) && 0 <= k < params.len() ==> #[trigger] term_gives(
                    w,
                    params[k].1,
                    here,
                    values(here.row)[k],
                )
        },
    ensures
        p matches means_as::Plan::Apply { input, params, plan, .. } && table(w, p, at) == match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => Err::<Tuples, Stop>(stop),
            Ok(rows) => each_row(
                rows.len(),
                |i: int|
                    run_gives(w, *plan, at, i, rows[i], passed_in(params, values(rows[i].row))),
            ),
        },
{
    apply_is(w, p, at);
    if let means_as::Plan::Apply { input, params, plan, left, max, past } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            reveal(nodes::apply);
            let own = at.part(9);
            let all = Seq::new(rows.len(), |i: int| i);
            let g = |i: int|
                run_gives(w, *plan, at, i, rows[i], passed_in(params, values(rows[i].row)));
            let f = |k: int|
                {
                    let t = rows[all[k]];
                    let here = own.on(all[k] as nat, t.row);
                    match set(Seq::empty(), sets(w, params), here.part(0)) {
                        Err(stop) => Err(stop),
                        Ok(given) => match giving(w, *plan)(
                            Scope { row: Seq::empty(), ..here.part(1).given(given) },
                        ) {
                            Err(stop) => Err(stop),
                            Ok(found) => Ok(
                                if found.len() == 0 && left {
                                    seq![t]
                                } else {
                                    found.map_values(
                                        |r: Tuple|
                                            Tuple {
                                                row: merged(t.row, r.row),
                                                behind: t.behind.union(r.behind),
                                            },
                                    )
                                },
                            ),
                        },
                    }
                };
            assert(table(w, p, at) == each_row(rows.len(), f));
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] f(i) == g(i) by {
                let here = own.on(i as nat, rows[i].row);
                assert(within(here.part(0), at));
                lemma_passed(w, params, at, here.part(0), values);
                let there = run_at(at, i, rows[i].row, passed_in(params, values(rows[i].row)));
                assert(giving(w, *plan)(there) == table(w, *plan, there));
                if let Ok(found) = table(w, *plan, there) {
                    assert(found.map_values(
                        |r: Tuple|
                            Tuple {
                                row: merged(rows[i].row, r.row),
                                behind: rows[i].behind.union(r.behind),
                            },
                    ) =~= beside(rows[i], found));
                }
            }
            lemma_each_row_alike(rows.len(), f, g);
        }
    }
}

} // verus!
