//! A lookup by one field or several: each field is passed to the lookup as a parameter of
//! its own, `key0`, `key1` and so on, and a row of the file meets the event where each of
//! its columns holds what the parameter of its number has.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::compared::lemma_one_passes;
#[cfg(verus_keep_ghost)]
use super::filter::lemma_connected;
#[cfg(verus_keep_ghost)]
use super::included::{held, lemma_held};
#[cfg(verus_keep_ghost)]
use super::keyed_test::{How, cell_of, folding, keys_as, passed_to};
#[cfg(verus_keep_ghost)]
use super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::stages::joins::Mode;
#[cfg(verus_keep_ghost)]
use super::unmatched::meets;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_plan};
#[cfg(verus_keep_ghost)]
use crate::placed::each_when;
#[cfg(verus_keep_ghost)]
use crate::told::applied::passed_in;
#[cfg(verus_keep_ghost)]
use crate::told::joined::laid;
#[cfg(verus_keep_ghost)]
use crate::told::lookup::rows_of;
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_filter_within, within};
#[cfg(verus_keep_ghost)]
use crate::told::{kept, tells, true_when};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table, as_map};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::reference_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::unbacked;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, over, place, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case as Folding;

verus! {

/// The name of the parameter that holds the field of the number `i`.
pub open spec fn param(i: int) -> Text {
    seq!['k', 'e', 'y'] + held(i).skip(2)
}

/// Two numbers have two names.
pub proof fn lemma_params(i: int, j: int)
    requires
        0 <= i,
        0 <= j,
        param(i) == param(j),
    ensures
        i == j,
{
    lemma_held(i, j);
    lemma_held(j, i);
    assert(param(i).skip(3) =~= held(i).skip(2));
    assert(param(j).skip(3) =~= held(j).skip(2));
    assert(held(i) =~= seq!['$', 'm'] + held(i).skip(2));
    assert(held(j) =~= seq!['$', 'm'] + held(j).skip(2));
}

/// Whether a row of the file meets what each field holds.
pub open spec fn meets_all(
    mode: Mode,
    case: Folding,
    vs: Seq<Value>,
    columns: Seq<Text>,
    row: Record,
) -> bool {
    forall|i: int| 0 <= i < columns.len() ==> meets(mode, case, #[trigger] vs[i], columns[i], row)
}

/// Whether the values of the fields are passed in, and the row has a text in each column.
pub open spec fn passed_all(s: Scope, vs: Seq<Value>, columns: Seq<Text>) -> bool {
    &&& vs.len() == columns.len()
    &&& forall|i: int|
        0 <= i < columns.len() ==> {
            &&& s.params.contains_pair(param(i), #[trigger] vs[i])
            &&& one_string(vs[i])
            &&& one_string(cell_of(s.row, columns[i]))
        }
}

/// Whether a test of the file's rows takes those that meet every field.
#[verifier::opaque]
pub open spec fn keys_all(h: How, r: Predicate, columns: Seq<Text>) -> bool {
    forall|w: World, s: Scope, vs: Seq<Value>|
        #![trigger true_when(w, r, s, meets_all(h.mode, folding(h, w.env), vs, columns, s.row))]
        passed_all(s, vs, columns) ==> true_when(
            w,
            r,
            s,
            meets_all(h.mode, folding(h, w.env), vs, columns, s.row),
        )
}

/// What the test of one field says of one event.
proof fn lemma_alike_at(
    h: How,
    r: Predicate,
    name: Text,
    column: Text,
    w: World,
    s: Scope,
    v: Value,
)
    requires
        keys_as(h, r, name, column),
        s.params.contains_pair(name, v),
        one_string(v),
        one_string(cell_of(s.row, column)),
    ensures
        true_when(w, r, s, meets(h.mode, folding(h, w.env), v, column, s.row)),
{
    reveal(keys_as);
    assert(passed_to(w, s, name, v));
}

/// The test of one field alone, as the test of all.
pub proof fn lemma_one_key(h: How, r: Predicate, columns: Seq<Text>)
    requires
        columns.len() == 1,
        keys_as(h, r, param(0), columns[0]),
    ensures
        keys_all(h, r, columns),
{
    hide(meets);
    hide(folding);
    reveal(keys_all);
    assert forall|w: World, s: Scope, vs: Seq<Value>|
        #![trigger true_when(w, r, s, meets_all(h.mode, folding(h, w.env), vs, columns, s.row))]
        passed_all(s, vs, columns) implies true_when(
        w,
        r,
        s,
        meets_all(h.mode, folding(h, w.env), vs, columns, s.row),
    ) by {
        let v = vs[0];
        assert(s.params.contains_pair(param(0), v) && one_string(v) && one_string(
            cell_of(s.row, columns[0]),
        ));
        lemma_alike_at(h, r, param(0), columns[0], w, s, v);
        assert(meets_all(h.mode, folding(h, w.env), vs, columns, s.row) == meets(
            h.mode,
            folding(h, w.env),
            v,
            columns[0],
            s.row,
        )) by {
            if meets_all(h.mode, folding(h, w.env), vs, columns, s.row) {
                assert(meets(h.mode, folding(h, w.env), vs[0], columns[0], s.row));
            }
        }
    }
}

/// `all` of the tests of each field.
pub proof fn lemma_every_key(h: How, r: Predicate, tests: Seq<Predicate>, columns: Seq<Text>)
    requires
        tests.len() == columns.len(),
        forall|i: int|
            0 <= i < tests.len() ==> keys_as(h, #[trigger] tests[i], param(i), columns[i]),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && crate::made::each_says(
                tests,
                ps,
            )),
    ensures
        keys_all(h, r, columns),
{
    reveal(keys_all);
    assert forall|w: World, s: Scope, vs: Seq<Value>|
        #![trigger true_when(w, r, s, meets_all(h.mode, folding(h, w.env), vs, columns, s.row))]
        passed_all(s, vs, columns) implies true_when(
        w,
        r,
        s,
        meets_all(h.mode, folding(h, w.env), vs, columns, s.row),
    ) by {
        let hold = Seq::new(
            columns.len(),
            |i: int| meets(h.mode, folding(h, w.env), vs[i], columns[i], s.row),
        );
        assert forall|i: int| 0 <= i < tests.len() implies true_when(
            w,
            #[trigger] tests[i],
            s,
            hold[i],
        ) by {
            let v = vs[i];
            assert(s.params.contains_pair(param(i), v) && one_string(v) && one_string(
                cell_of(s.row, columns[i]),
            ));
            lemma_alike_at(h, tests[i], param(i), columns[i], w, s, v);
        }
        assert(each_when(w, tests, s, hold));
        lemma_connected(w, r, tests, true, s, hold);
        assert((forall|j: int| 0 <= j < hold.len() ==> #[trigger] hold[j]) == meets_all(
            h.mode,
            folding(h, w.env),
            vs,
            columns,
            s.row,
        )) by {
            if meets_all(h.mode, folding(h, w.env), vs, columns, s.row) {
                assert forall|j: int| 0 <= j < hold.len() implies #[trigger] hold[j] by {
                    assert(meets(h.mode, folding(h, w.env), vs[j], columns[j], s.row));
                }
            }
            if forall|j: int| 0 <= j < hold.len() ==> #[trigger] hold[j] {
                assert forall|j: int| 0 <= j < columns.len() implies meets(
                    h.mode,
                    folding(h, w.env),
                    #[trigger] vs[j],
                    columns[j],
                    s.row,
                ) by {
                    assert(hold[j]);
                }
            }
        }
    }
}

/// What a map holds of a row that has a name.
proof fn lemma_as_map_has(r: Record, name: Text)
    requires
        place(r, name) >= 0,
    ensures
        as_map(r).contains_pair(name, value_at(r, name)),
    decreases r.len(),
{
    reveal_with_fuel(place, 2);
    if r.len() > 0 && r.last().0 != name {
        opentide_semantics::demand::lemma_place(r.drop_last(), name);
        lemma_as_map_has(r.drop_last(), name);
    }
}

/// A name that a row has is where `place` says, and no later.
proof fn lemma_placed_at(r: Record, name: Text, i: int)
    requires
        0 <= i < r.len(),
        r[i].0 == name,
    ensures
        i <= place(r, name) < r.len(),
        r[place(r, name)].0 == name,
    decreases r.len(),
{
    reveal_with_fuel(place, 2);
    if r.last().0 != name {
        assert(r.drop_last()[i] == r[i]);
        lemma_placed_at(r.drop_last(), name, i);
        assert(r.drop_last()[place(r.drop_last(), name)] == r[place(r.drop_last(), name)]);
    }
}

/// Every field's value is passed in under the parameter of its number.
pub proof fn lemma_all_passed(params: Seq<(Text, means::Term)>, vs: Seq<Value>)
    requires
        params.len() == vs.len(),
        forall|i: int| 0 <= i < params.len() ==> (#[trigger] params[i]).0 == param(i),
    ensures
        forall|i: int|
            0 <= i < params.len() ==> as_map(passed_in(params, vs)).contains_pair(
                param(i),
                #[trigger] vs[i],
            ),
{
    let set = Seq::new(params.len(), |k: int| (params[k].0, vs[k]));
    assert forall|i: int| 0 <= i < params.len() implies as_map(passed_in(params, vs)).contains_pair(
        param(i),
        #[trigger] vs[i],
    ) by {
        let name = param(i);
        assert(set[i].0 == name);
        lemma_placed_at(set, name, i);
        let at = place(set, name);
        assert(at == i) by {
            assert(set[at].0 == params[at].0 && params[at].0 == param(at));
            lemma_params(at, i);
        }
        opentide_semantics::kept_columns::lemma_over(Seq::empty(), set, name);
        lemma_as_map_has(passed_in(params, vs), name);
    }
}

/// The test of the filter, over the rows of the reference.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
pub proof fn lemma_rows_met(
    h: How,
    w: World,
    p: means::Plan,
    at: Scope,
    cond: Predicate,
    columns: Seq<Text>,
    file: Text,
    vs: Seq<Value>,
)
    requires
        keys_all(h, cond, columns),
        p matches means::Plan::Filter { input, condition } && {
            &&& says(cond.formal(), condition)
            &&& *input matches means::Plan::Reference { name: of, .. } && of == file
        },
        vs.len() == columns.len(),
        forall|k: int|
            0 <= k < columns.len() ==> at.params.contains_pair(param(k), #[trigger] vs[k])
                && one_string(vs[k]),
        forall|i: int, k: int|
            0 <= i < rows_of(w, file).len() && 0 <= k < columns.len() ==> one_string(
                cell_of(#[trigger] rows_of(w, file)[i], #[trigger] columns[k]),
            ),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(
            kept(
                unbacked(rows_of(w, file)),
                |row: Record| meets_all(h.mode, folding(h, w.env), vs, columns, row),
            ),
        ),
{
    let condition = p->Filter_condition;
    let holds = |row: Record| meets_all(h.mode, folding(h, w.env), vs, columns, row);
    let good = |row: Record|
        forall|k: int| 0 <= k < columns.len() ==> one_string(cell_of(row, #[trigger] columns[k]));
    assert forall|here: Scope| within(here, at) && good(here.row) implies #[trigger] tells(
        w,
        condition,
        here,
        holds(here.row),
    ) by {
        reveal(keys_all);
        assert(passed_all(here, vs, columns)) by {
            assert forall|i: int| 0 <= i < columns.len() implies {
                &&& here.params.contains_pair(param(i), #[trigger] vs[i])
                &&& one_string(vs[i])
                &&& one_string(cell_of(here.row, columns[i]))
            } by {
                assert(at.params.contains_pair(param(i), vs[i]));
                assert(one_string(cell_of(here.row, columns[i])));
            }
        }
        assert(true_when(
            w,
            cond,
            here,
            meets_all(h.mode, folding(h, w.env), vs, columns, here.row),
        ));
    }
    reference_is(w, *p->Filter_input, at.part(0));
    let all = unbacked(rows_of(w, file));
    assert forall|i: int| 0 <= i < all.len() implies good(#[trigger] all[i].row) by {
        assert(all[i].row == rows_of(w, file)[i]);
        assert forall|k: int| 0 <= k < columns.len() implies one_string(
            cell_of(all[i].row, #[trigger] columns[k]),
        ) by {}
    }
    crate::told::rows::lemma_filter_on(w, p, at, holds, good);
}

} // verus!
