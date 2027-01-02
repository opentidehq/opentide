//! The nodes of `match()` with an empty `include` over a file, by its keys, in exact or cidr mode.
//!
//! What is proved: an inner `apply` whose plan keeps one of the rows of a reference that
//! `exact_key` takes, and no column of it, gives exactly the input's rows that a row of the
//! reference meets, each once, in their order ([`lemma_matched`]).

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
use opentide_semantics::value::{Record, Text, Value, over};

#[cfg(verus_keep_ghost)]
use super::keyed_all::{keys_all, lemma_all_passed, param};
#[cfg(verus_keep_ghost)]
use super::keyed_test::cell_of;
#[cfg(verus_keep_ghost)]
use super::keyed_test::{How, folding};
#[cfg(verus_keep_ghost)]
use super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::unmatched::{has_meeting, lemma_marked, marked, picks};
#[cfg(verus_keep_ghost)]
use crate::form::Predicate;
#[cfg(verus_keep_ghost)]
use crate::told::applied::{is_run_of, passed_in};
#[cfg(verus_keep_ghost)]
use crate::told::joined::{laid, lemma_apply_known};
#[cfg(verus_keep_ghost)]
use crate::told::lookup::rows_of;
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, kept};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::as_map;

verus! {

/// What one row of the input gives behind the apply: itself where a row was found
/// for it, and else nothing.
proof fn lemma_one_met(one: Tuple, found: bool)
    ensures
        laid(
            one,
            if found {
                seq![Tuple { row: Seq::<(Text, Value)>::empty(), behind: Set::empty() }]
            } else {
                Seq::empty()
            },
            false,
        ) == if found {
            seq![one]
        } else {
            Seq::<Tuple>::empty()
        },
{
    let none = Seq::<(Text, Value)>::empty();
    let table = if found {
        seq![Tuple { row: none, behind: Set::empty() }]
    } else {
        Seq::empty()
    };
    let made = laid(one, table, false);
    if found {
        broadcast use vstd::seq_lib::group_filter_ensures;

        reveal_with_fuel(Seq::filter, 2);
        reveal_with_fuel(over, 2);
        let wins = |c: (Text, Value)|
            !(opentide_semantics::value::value_at(none, c.0) is Missing)
                || !opentide_semantics::value::holds(one.row, c.0);
        assert(none.filter(wins) =~= none);
        assert(merged(one.row, none) =~= one.row);
        assert(one.behind.union(Set::empty()) =~= one.behind);
        assert(made =~= seq![one]);
    } else {
        assert(made =~= Seq::<Tuple>::empty());
    }
}

/// Row by row: the rows for which one was found stay.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
proof fn lemma_all_met(rows: Table, found: spec_fn(Record) -> bool)
    ensures
        Seq::new(
            rows.len(),
            |i: int|
                laid(
                    rows[i],
                    if found(rows[i].row) {
                        seq![Tuple { row: Seq::<(Text, Value)>::empty(), behind: Set::empty() }]
                    } else {
                        Seq::empty()
                    },
                    false,
                ),
        ).flatten() == kept(rows, found),
    decreases rows.len(),
{
    let pred = |t: Tuple| found(t.row);
    let each = |rows: Table|
        Seq::new(
            rows.len(),
            |i: int|
                laid(
                    rows[i],
                    if found(rows[i].row) {
                        seq![Tuple { row: Seq::<(Text, Value)>::empty(), behind: Set::empty() }]
                    } else {
                        Seq::empty()
                    },
                    false,
                ),
        );
    reveal_with_fuel(Seq::filter, 2);
    if rows.len() == 0 {
        assert(each(rows).flatten() =~= Seq::<Tuple>::empty());
        assert(rows.filter(pred) =~= Seq::<Tuple>::empty());
    } else {
        let rest = rows.drop_last();
        let last = rows.last();
        lemma_all_met(rest, found);
        assert(each(rows) =~= each(rest).push(each(rows).last()));
        each(rest).lemma_flatten_push(each(rows).last());
        lemma_one_met(last, found(last.row));
        assert(rows =~= rest + seq![last]);
        Seq::filter_distributes_over_add(rest, seq![last], pred);
        assert(seq![last].drop_last() =~= Seq::<Tuple>::empty());
        assert(seq![last].filter(pred) =~= if found(last.row) {
            seq![last]
        } else {
            Seq::<Tuple>::empty()
        });
        assert(kept(rows, found) == rows.filter(pred));
        assert(kept(rest, found) == rest.filter(pred));
    }
}

/// An inner `apply` that gives the empty row where a row of the file meets the key keeps
/// the rows of the input that a row meets.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
pub proof fn lemma_matched(
    h: How,
    w: World,
    p: means::Plan,
    at: Scope,
    cond: Predicate,
    columns: Seq<Text>,
    file: Text,
    key: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
    every: bool,
)
    requires
        forall|row: Record| #[trigger]
            good(row) ==> key(row).len() == columns.len() && (forall|k: int|
                0 <= k < columns.len() ==> one_string(#[trigger] key(row)[k])),
        p matches means::Plan::Apply { input: read, params, plan, left, max, .. } && {
            &&& left == every
            &&& max is None
            &&& params.len() == columns.len()
            &&& forall|i: int| 0 <= i < params.len() ==> (#[trigger] params[i]).0 == param(i)
            &&& keys_all(h, cond, columns)
            &&& picks(w, *plan, cond, file, Seq::<(Text, Value)>::empty())
            &&& forall|here: Scope| #[trigger]
                within(here, at) && good(here.row) ==> forall|i: int|
                    0 <= i < params.len() ==> #[trigger] gives(
                        w,
                        params[i].1,
                        here,
                        key(here.row)[i],
                    )
            &&& table(w, *read, at.part(0)) matches Ok(rows) ==> forall|i: int|
                0 <= i < rows.len() ==> good((#[trigger] rows[i]).row)
        },
        forall|i: int, k: int|
            0 <= i < rows_of(w, file).len() && 0 <= k < columns.len() ==> one_string(
                cell_of(#[trigger] rows_of(w, file)[i], #[trigger] columns[k]),
            ),
    ensures
        p matches means::Plan::Apply { input: read, .. } && table(w, p, at) == match table(
            w,
            *read,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(
                kept(
                    rows,
                    |row: Record|
                        every || has_meeting(
                            h.mode,
                            folding(h, w.env),
                            rows_of(w, file),
                            columns,
                            key(row),
                        ),
                ),
            ),
        },
{
    let read = *p->Apply_input;
    let params = p->Apply_params;
    let plan = *p->Apply_plan;
    let none = Seq::<(Text, Value)>::empty();
    let values = |row: Record| Seq::new(params.len(), |k: int| key(row)[k]);
    let inner = |given: Record|
        marked(
            w,
            h,
            file,
            columns,
            Seq::new(columns.len(), |k: int| as_map(given)[param(k)]),
            none,
        );
    assert forall|here: Scope, k: int|
        within(here, at) && good(here.row) && 0 <= k < params.len() implies #[trigger] gives(
        w,
        params[k].1,
        here,
        values(here.row)[k],
    ) by {
        assert(gives(w, params[k].1, here, key(here.row)[k]));
    }
    assert forall|here: Scope, row: Record|
        good(row) && #[trigger] is_run_of(here, at, passed_in(params, values(row))) implies table(
        w,
        plan,
        here,
    ) == Ok::<Table, Stop>(inner(passed_in(params, values(row)))) by {
        let v = values(row);
        assert(v =~= key(row));
        lemma_all_passed(params, v);
        let given = passed_in(params, v);
        assert(Seq::new(columns.len(), |k: int| as_map(given)[param(k)]) =~= v);
        assert forall|k: int| 0 <= k < columns.len() implies here.params.contains_pair(
            param(k),
            #[trigger] v[k],
        ) && one_string(v[k]) by {
            assert(as_map(given).contains_pair(param(k), v[k]));
        }
        lemma_marked(h, w, plan, here, cond, columns, file, v, none);
    }
    lemma_apply_known(w, p, at, values, good, inner);
    let found = |row: Record|
        every || has_meeting(h.mode, folding(h, w.env), rows_of(w, file), columns, key(row));
    if let Ok(rows) = table(w, read, at.part(0)) {
        let want = Seq::new(
            rows.len(),
            |i: int|
                laid(
                    rows[i],
                    if found(rows[i].row) {
                        seq![Tuple { row: none, behind: Set::empty() }]
                    } else {
                        Seq::empty()
                    },
                    false,
                ),
        );
        let got = Seq::new(
            rows.len(),
            |i: int| laid(rows[i], inner(passed_in(params, values(rows[i].row))), every),
        );
        assert forall|i: int| 0 <= i < rows.len() implies got[i] == #[trigger] want[i] by {
            let v = values(rows[i].row);
            assert(v =~= key(rows[i].row));
            lemma_all_passed(params, v);
            let given = passed_in(params, v);
            assert(Seq::new(columns.len(), |k: int| as_map(given)[param(k)]) =~= v);
            if every {
                // A row that the file has nothing for stays as it is, and so does one
                // that a row of no columns is laid over.
                let one_ = rows[i];
                let beside = seq![Tuple { row: none, behind: Set::empty() }];
                assert(merged(one_.row, none) =~= one_.row);
                assert(one_.behind.union(Set::empty()) =~= one_.behind);
                assert(laid(one_, beside, false) =~= seq![one_]);
                assert(laid(one_, Seq::empty(), true) =~= seq![one_]);
            }
        }
        assert(got =~= want);
        lemma_all_met(rows, found);
    }
}

} // verus!
