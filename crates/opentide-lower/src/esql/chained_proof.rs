//! How the commands follow one another behind a `SORT`: what a command leaves is again
//! what the next one asks of its input ([`tidy`]), and `WHERE` and `EVAL`, which are
//! proved of the table as the module has it, say what they give in the order of the last
//! `SORT` ([`turned`]).
//!
//! `KEEP`, `DROP` and `RENAME` say both themselves (`esql/columns.rs`). `WHERE` and
//! `EVAL` are proved for every `may`, so both follow here from what they say already:
//! [`lemma_where_turned`] and [`lemma_eval_turned`] are what a query that chains them
//! reads.
//!
//! An expression that is asked of the engine with the whole row would also be asked with
//! the columns that the sort put its keys in. It is not: the engine is shown none of the
//! module's own columns, and none is read (`unsorted_proof`). What is left of it is a
//! premise ([`events_mind_no_sort`]): on the text of a `KQL` or a `QSTR`, on the column of a
//! `FIELD_EXTRACT`, and on the whole of an expression with a test of a casing of a column.
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::{Expr, Field};
use opentide_semantics::env::{Scope, Table, Tuple, is_order};
use opentide_semantics::json::Json;
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::keys::{By, as_keys};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Order, Record, Text, Value, one, value_at, with};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

use super::among_proof::tests_casing;
use super::columns_proof::{
    apart, cols_stand, flat, flat_row, known_to, lemma_flat_reads, lemma_same_keys,
    lemma_same_turns, lemma_sort_own, lemma_stored_kinds, lemma_unmarked_names, lemma_unsorted_at,
    lemma_with_flat, lemma_with_unmarked, named_turns, no_other, row_stands, seen, standing,
    stands_for, tidy, tidy_row,
};
use super::evaluated_proof::{
    chained, cols_at, field_cols, field_row, field_step, field_tuple, named_by,
};
use super::fits::proved;
use super::meaning::{Columns, stored, value};
use super::sorted_proof::{
    Turns, allowed, in_turn, sort_column, turn_values, turned, unsorted, ways,
};
use super::staged::{How, gives, gives_so, is_read, keeps_row, keeps_tuple, then, where_step};
use super::stages::{Flow, Told, asked, of_events};
use super::unsorted_proof::{events_mind_no_sort, lemma_same_kept, lemma_same_value};
use super::value::doubled;
use crate::made::says_plan;
use crate::told::rows::{is_sorted, stands};

verus! {

// What a plan's rows are --------------------------------------------------------------
/// Whether each row of a table is tidy.
pub(super) open spec fn tidy_flow(f: Flow) -> bool {
    forall|i: int| 0 <= i < f.rows.len() ==> tidy_row(f.cols, (#[trigger] f.rows[i]).row)
}

/// The tables of `may` that have these columns and whose rows are tidy.
pub(super) open spec fn tidied(may: spec_fn(Flow) -> bool, cols: Columns) -> spec_fn(Flow) -> bool {
    |f: Flow| may(f) && f.cols == cols && tidy_flow(f)
}

/// A plan that is tidy gives a tidy table.
pub(super) proof fn lemma_gives_tidied(
    j: Json,
    h: How,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        gives(j, h, cols, series, may),
        tidy(j, h, cols),
    ensures
        gives(j, h, cols, series, tidied(may, cols)),
        apart(cols),
{
    reveal(gives);
    reveal(tidy);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(h, w) implies #[trigger] gives_so(
        p,
        h,
        w,
        at,
        cols,
        series,
        tidied(may, cols),
    ) by {
        assert(gives_so(p, h, w, at, cols, series, may));
        let rows = table(w, p, at)->Ok_0;
        assert(tidy_flow(Flow { cols, rows, series }));
    }
}

/// A plan that gives only tidy tables is tidy.
pub(super) proof fn lemma_tidy_given(
    j: Json,
    h: How,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        gives(j, h, cols, series, may),
        apart(cols),
        forall|f: Flow| #[trigger] may(f) && f.cols == cols ==> tidy_flow(f),
    ensures
        tidy(j, h, cols),
{
    reveal(gives);
    reveal(tidy);
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(j, p) && is_read(h, w) implies (table(w, p, at) matches Ok(rows) ==> forall|
        i: int,
    |
        0 <= i < rows.len() ==> tidy_row(cols, (#[trigger] rows[i]).row)) by {
        assert(gives_so(p, h, w, at, cols, series, may));
        let rows = table(w, p, at)->Ok_0;
        let f = Flow { cols, rows, series };
        assert(may(f));
        assert(tidy_flow(f));
        assert forall|i: int| 0 <= i < rows.len() implies tidy_row(
            cols,
            (#[trigger] rows[i]).row,
        ) by {
            assert(f.rows[i] == rows[i]);
        }
    }
}

// Orders that go on ---------------------------------------------------------------
/// Which of two rows stands first by the keys of a sort.
pub(super) open spec fn turn_of(by: Turns, rows: Table) -> spec_fn(int, int) -> Order {
    |i: int, j: int|
        stands(
            ways(by),
            as_keys(turn_values(by)(rows[i].row)),
            as_keys(turn_values(by)(rows[j].row)),
            ways(by).len(),
        )
}

/// How rows stand is an order.
proof fn lemma_turn_order(by: Turns, rows: Table)
    ensures
        forall|i: int, j: int| #[trigger]
            turn_of(by, rows)(j, i) == opentide_semantics::value::turned(turn_of(by, rows)(i, j)),
        forall|i: int, j: int, k: int|
            !(#[trigger] turn_of(by, rows)(i, j) is After) && !(#[trigger] turn_of(by, rows)(
                j,
                k,
            ) is After) ==> !(turn_of(by, rows)(i, k) is After),
{
    hide(stands);
    let of = ways(by);
    let order = Seq::new(of.len(), |k: int| By { dir: of[k].0, missing: of[k].1, ..arbitrary() });
    let place = |i: int| as_keys(turn_values(by)(rows[i].row));
    let cmp = turn_of(by, rows);
    assert forall|i: int, j: int| #[trigger]
        cmp(j, i) == opentide_semantics::value::turned(cmp(i, j)) by {
        crate::told::rows::lemma_places_order(order, place(i), place(j), place(i), of.len());
        crate::told::rows::lemma_places_stand(order, of, place(i), place(j), of.len());
        crate::told::rows::lemma_places_stand(order, of, place(j), place(i), of.len());
    }
    assert forall|i: int, j: int, k: int|
        !(#[trigger] cmp(i, j) is After) && !(#[trigger] cmp(j, k) is After) implies !(cmp(
        i,
        k,
    ) is After) by {
        crate::told::rows::lemma_places_order(order, place(i), place(j), place(k), of.len());
        crate::told::rows::lemma_places_stand(order, of, place(i), place(j), of.len());
        crate::told::rows::lemma_places_stand(order, of, place(j), place(k), of.len());
        crate::told::rows::lemma_places_stand(order, of, place(i), place(k), of.len());
    }
}

/// Whether these places are in an order, each once, with none behind one that it stands
/// before.
pub(super) open spec fn goes(by: Turns, rows: Table, found: Seq<int>) -> bool {
    &&& found.no_duplicates()
    &&& forall|i: int, j: int|
        #![trigger found[i], found[j]]
        0 <= i < j < found.len() ==> !(turn_of(by, rows)(found[i], found[j]) is After)
}

/// Where one more place goes.
pub(super) proof fn lemma_goes_one(by: Turns, rows: Table, found: Seq<int>, x: int) -> (at: int)
    requires
        goes(by, rows, found),
        !found.contains(x),
    ensures
        0 <= at <= found.len(),
        goes(by, rows, found.insert(at, x)),
        // Only what stands behind it is behind it: what ties with it is before it.
        forall|j: int| at <= j < found.len() ==> turn_of(by, rows)(#[trigger] found[j], x) is After,
{
    hide(turn_of);
    let cmp = turn_of(by, rows);
    lemma_turn_order(by, rows);
    let at = crate::told::rows::slot(found, x, cmp);
    crate::told::rows::lemma_placed_slot(found, x, cmp);
    let more = found.insert(at, x);
    assert forall|j: int| at <= j < found.len() implies cmp(#[trigger] found[j], x) is After by {
        assert(found.contains(found[j]));
    }
    assert forall|i: int, j: int| #![trigger more[i], more[j]] 0 <= i < j < more.len() implies !(
    cmp(more[i], more[j]) is After) && more[i] != more[j] by {
        let a = if i < at {
            i
        } else {
            i - 1
        };
        let b = if j < at {
            j
        } else {
            j - 1
        };
        assert(i != at ==> more[i] == found[a]);
        assert(j != at ==> more[j] == found[b]);
        if i != at && j != at {
            assert(found[a] != found[b]);
        } else if j == at {
            assert(found.contains(found[i]));
            if i < at - 1 {
                assert(!(cmp(found[i], found[at - 1]) is After));
                assert(!(cmp(found[at - 1], x) is After));
            }
        } else {
            assert(found.contains(found[j - 1]));
            assert(cmp(found[j - 1], x) is After);
            assert(cmp(x, found[j - 1]) == opentide_semantics::value::turned(cmp(found[j - 1], x)));
        }
    }
    at
}

/// What a filter keeps of a list with one more that it does not keep.
proof fn lemma_filter_insert(of: Seq<int>, at: int, x: int, f: spec_fn(int) -> bool)
    requires
        0 <= at <= of.len(),
        !f(x),
    ensures
        of.insert(at, x).filter(f) == of.filter(f),
    decreases of.len(),
{
    reveal(Seq::filter);
    let more = of.insert(at, x);
    if at == of.len() {
        assert(more.drop_last() =~= of);
        assert(more.last() == x);
    } else {
        assert(more.drop_last() =~= of.drop_last().insert(at, x));
        assert(more.last() == of.last());
        lemma_filter_insert(of.drop_last(), at, x, f);
    }
}

/// A list with one more has what it had, and that one.
pub(super) proof fn lemma_insert_has(of: Seq<int>, at: int, x: int)
    requires
        0 <= at <= of.len(),
    ensures
        forall|i: int| #[trigger] of.insert(at, x).contains(i) <==> of.contains(i) || i == x,
{
    let all = of.insert(at, x);
    assert forall|i: int| #[trigger] all.contains(i) <==> of.contains(i) || i == x by {
        if of.contains(i) {
            let k = of.index_of(i);
            assert(all[if k < at {
                k
            } else {
                k + 1
            }] == i);
        }
        assert(all[at] == x);
        if all.contains(i) && i != x {
            let k = all.index_of(i);
            assert(of[if k < at {
                k
            } else {
                k - 1
            }] == i);
        }
    }
}

/// An order of some of the rows, put in an order of the first `n` of them and these.
proof fn lemma_goes_on(
    by: Turns,
    rows: Table,
    some: Seq<int>,
    f: spec_fn(int) -> bool,
    n: nat,
) -> (all: Seq<int>)
    requires
        goes(by, rows, some),
        some.filter(f) == some,
        forall|i: int| 0 <= i < n && #[trigger] f(i) ==> some.contains(i),
    ensures
        goes(by, rows, all),
        all.filter(f) == some,
        forall|i: int| 0 <= i < n ==> #[trigger] all.contains(i),
        forall|i: int| #[trigger] all.contains(i) ==> some.contains(i) || 0 <= i < n,
    decreases n,
{
    hide(turn_of);
    hide(goes);
    if n == 0 {
        some
    } else {
        let before = lemma_goes_on(by, rows, some, f, (n - 1) as nat);
        let x = n - 1;
        if before.contains(x) {
            before
        } else {
            assert(!f(x)) by {
                if f(x) {
                    assert(some.contains(x));
                    let k = some.index_of(x);
                    assert(before.filter(f)[k] == x);
                    lemma_filter_from(before, f, k);
                }
            }
            let at = lemma_goes_one(by, rows, before, x);
            lemma_filter_insert(before, at, x, f);
            let all = before.insert(at, x);
            lemma_insert_has(before, at, x);
            all
        }
    }
}

/// An element that a filter keeps is one of the list, and is kept.
proof fn lemma_filter_from<T>(of: Seq<T>, f: spec_fn(T) -> bool, k: int)
    requires
        0 <= k < of.filter(f).len(),
    ensures
        of.contains(of.filter(f)[k]),
        f(of.filter(f)[k]),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        if k < rest.filter(f).len() {
            lemma_filter_from(rest, f, k);
            let i = rest.index_of(rest.filter(f)[k]);
            assert(of[i] == rest[i]);
            assert(of.filter(f)[k] == rest.filter(f)[k]);
        } else {
            assert(of.filter(f)[k] == of.last());
            assert(of[of.len() - 1] == of.last());
        }
    }
}

/// Places below a number, each once and all of them, are an order.
pub(super) proof fn lemma_all_order(all: Seq<int>, n: nat)
    requires
        all.no_duplicates(),
        forall|i: int| 0 <= i < n <==> #[trigger] all.contains(i),
    ensures
        is_order(all, n),
{
    all.unique_seq_to_set();
    vstd::set_lib::lemma_int_range(0, n as int);
    assert(all.to_set() =~= vstd::set_lib::set_int_range(0, n as int));
    assert forall|i: int| 0 <= i < all.len() implies 0 <= #[trigger] all[i] < n by {
        assert(all.contains(all[i]));
    }
}

/// An order has every place.
pub(super) proof fn lemma_order_all(found: Seq<int>, n: nat)
    requires
        is_order(found, n),
    ensures
        found.no_duplicates(),
        forall|i: int| 0 <= i < n ==> #[trigger] found.contains(i),
{
    assert(found.no_duplicates());
    found.unique_seq_to_set();
    let range = vstd::set_lib::set_int_range(0, n as int);
    vstd::set_lib::lemma_int_range(0, n as int);
    assert(found.to_set().subset_of(range)) by {
        assert forall|i: int| #[trigger] found.to_set().contains(i) implies range.contains(i) by {
            let k = found.index_of(i);
            assert(0 <= found[k] < n);
        }
    }
    vstd::set_lib::lemma_subset_equality(found.to_set(), range);
    assert forall|i: int| 0 <= i < n implies #[trigger] found.contains(i) by {
        assert(range.contains(i));
        assert(found.to_set().contains(i));
    }
}

/// The rows can stand in an order that the keys allow.
pub(super) proof fn lemma_some_order(by: Turns, rows: Table) -> (all: Seq<int>)
    ensures
        allowed(by, rows, all),
{
    let f = |i: int| false;
    let none: Seq<int> = Seq::empty();
    reveal(Seq::filter);
    assert(none.filter(f) =~= none);
    let all = lemma_goes_on(by, rows, none, f, rows.len());
    lemma_all_order(all, rows.len());
    lemma_goes_allowed(by, rows, all);
    all
}

pub(super) proof fn lemma_goes_allowed(by: Turns, rows: Table, found: Seq<int>)
    requires
        is_order(found, rows.len()),
    ensures
        allowed(by, rows, found) <==> goes(by, rows, found),
{
    hide(stands);
    let cmp = turn_of(by, rows);
    if goes(by, rows, found) {
        assert forall|i: int, j: int|
            #![trigger found[i], found[j]]
            0 <= i < j < found.len() implies !(stands(
            ways(by),
            as_keys(turn_values(by)(rows[found[i]].row)),
            as_keys(turn_values(by)(rows[found[j]].row)),
            ways(by).len(),
        ) is After) by {
            assert(!(cmp(found[i], found[j]) is After));
        }
    }
    if allowed(by, rows, found) {
        assert forall|i: int, j: int|
            #![trigger found[i], found[j]]
            0 <= i < j < found.len() implies !(cmp(found[i], found[j]) is After) by {}
    }
}

// WHERE -------------------------------------------------------------------------------
/// The places of the rows that a filter keeps.
spec fn places_kept(rows: Table, f: spec_fn(Tuple) -> bool) -> Seq<int>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Seq::empty()
    } else {
        let before = places_kept(rows.drop_last(), f);
        if f(rows.last()) {
            before.push(rows.len() - 1)
        } else {
            before
        }
    }
}

proof fn lemma_places_kept(rows: Table, f: spec_fn(Tuple) -> bool)
    ensures
        ({
            let at = places_kept(rows, f);
            &&& at.len() == rows.filter(f).len()
            &&& forall|k: int|
                0 <= k < at.len() ==> 0 <= #[trigger] at[k] < rows.len() && f(rows[at[k]])
                    && rows.filter(f)[k] == rows[at[k]]
            &&& forall|k: int, m: int| 0 <= k < m < at.len() ==> #[trigger] at[k] < #[trigger] at[m]
            &&& forall|i: int| 0 <= i < rows.len() && f(#[trigger] rows[i]) ==> at.contains(i)
        }),
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        let rest = rows.drop_last();
        lemma_places_kept(rest, f);
        let (before, at) = (places_kept(rest, f), places_kept(rows, f));
        assert forall|k: int| 0 <= k < at.len() implies 0 <= #[trigger] at[k] < rows.len() && f(
            rows[at[k]],
        ) && rows.filter(f)[k] == rows[at[k]] by {
            if k < before.len() {
                assert(at[k] == before[k]);
                assert(rest[before[k]] == rows[before[k]]);
            }
        }
        assert forall|k: int, m: int| 0 <= k < m < at.len() implies #[trigger] at[k]
            < #[trigger] at[m] by {
            assert(at[k] == before[k]);
            if m < before.len() {
                assert(at[m] == before[m]);
            }
        }
        assert forall|i: int| 0 <= i < rows.len() && f(#[trigger] rows[i]) implies at.contains(
            i,
        ) by {
            if i < rest.len() {
                assert(rest[i] == rows[i]);
                let k = before.index_of(i);
                assert(at[k] == i);
            } else {
                assert(at[at.len() - 1] == i);
            }
        }
    }
}

/// A filter of what each element is made into.
proof fn lemma_filter_mapped<S, T>(
    of: Seq<S>,
    made: spec_fn(S) -> T,
    f: spec_fn(T) -> bool,
    g: spec_fn(S) -> bool,
)
    requires
        forall|i: int| 0 <= i < of.len() ==> g(#[trigger] of[i]) == f(made(of[i])),
    ensures
        of.map_values(made).filter(f) == of.filter(g).map_values(made),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies g(#[trigger] rest[i]) == f(
            made(rest[i]),
        ) by {
            assert(rest[i] == of[i]);
        }
        lemma_filter_mapped(rest, made, f, g);
        assert(of.map_values(made).drop_last() =~= rest.map_values(made));
        assert(g(of[of.len() - 1]) == f(made(of[of.len() - 1])));
        assert(of.filter(g).map_values(made) =~= if g(of.last()) {
            rest.filter(g).map_values(made).push(made(of.last()))
        } else {
            rest.filter(g).map_values(made)
        });
    } else {
        assert(of.map_values(made).filter(f) =~= of.filter(g).map_values(made));
    }
}

/// A filter that every element meets keeps all.
proof fn lemma_filter_all<T>(of: Seq<T>, f: spec_fn(T) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> f(#[trigger] of[i]),
    ensures
        of.filter(f) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies f(#[trigger] rest[i]) by {
            assert(rest[i] == of[i]);
        }
        lemma_filter_all(rest, f);
        assert(f(of[of.len() - 1]));
        assert(rest.push(of.last()) =~= of);
    } else {
        assert(of.filter(f) =~= of);
    }
}

/// Whether a condition keeps a row whether or not the columns of a sort are in it.
spec fn minds_no_sort(t: Told, cols: Columns, cond: Expr) -> bool {
    forall|row: Record|
        tidy_row(cols, row) ==> #[trigger] keeps_row(t, cols, cond, row) == keeps_row(
            t,
            cols,
            cond,
            unsorted(row),
        )
}

/// So does every condition in which nothing waits.
proof fn lemma_minds_no_sort(t: Told, cols: Columns, cond: Expr)
    requires
        apart(cols),
        proved(cond) || tests_casing(cond),
        events_mind_no_sort(t, cols, cond),
    ensures
        minds_no_sort(t, cols, cond),
{
    hide(super::meaning::kept);
    hide(proved);
    hide(tests_casing);
    assert forall|row: Record| tidy_row(cols, row) implies #[trigger] keeps_row(t, cols, cond, row)
        == keeps_row(t, cols, cond, unsorted(row)) by {
        lemma_same_kept(t, cols, cond, row);
    }
}

/// The rows that `WHERE` keeps, in an order that the keys allow, are those it keeps of
/// all the rows in such an order.
proof fn lemma_where_order(
    t: Told,
    by: Turns,
    cols: Columns,
    cond: Expr,
    rows: Table,
    found: Seq<int>,
) -> (whole: Seq<int>)
    requires
        minds_no_sort(t, cols, cond),
        forall|i: int| 0 <= i < rows.len() ==> tidy_row(cols, (#[trigger] rows[i]).row),
        allowed(by, rows.filter(keeps_tuple(t, cols, cond)), found),
    ensures
        allowed(by, rows, whole),
        in_turn(rows.filter(keeps_tuple(t, cols, cond)), found) == in_turn(rows, whole).filter(
            keeps_tuple(t, cols, cond),
        ),
{
    hide(stands);
    hide(keeps_row);
    hide(unsorted);
    hide(tidy_row);
    let f = keeps_tuple(t, cols, cond);
    let out = rows.filter(f);
    let at = places_kept(rows, f);
    lemma_places_kept(rows, f);
    lemma_order_all(found, out.len());
    let some = found.map_values(|m: int| at[m]);
    let g = |i: int| 0 <= i < rows.len() && f(rows[i]);
    lemma_goes_allowed(by, out, found);
    assert(goes(by, rows, some)) by {
        assert forall|i: int, j: int|
            #![trigger some[i], some[j]]
            0 <= i < j < some.len() implies some[i] != some[j] && !(turn_of(by, rows)(
            some[i],
            some[j],
        ) is After) by {
            assert(found[i] != found[j]);
            assert(0 <= found[i] < out.len() && 0 <= found[j] < out.len());
            assert(at[found[i]] != at[found[j]]);
            assert(out[found[i]] == rows[some[i]] && out[found[j]] == rows[some[j]]);
            assert(!(turn_of(by, out)(found[i], found[j]) is After));
        }
    }
    assert forall|i: int| 0 <= i < some.len() implies g(#[trigger] some[i]) by {
        assert(0 <= found[i] < out.len());
        assert(0 <= at[found[i]] < rows.len());
    }
    lemma_filter_all(some, g);
    assert forall|i: int| 0 <= i < rows.len() && #[trigger] g(i) implies some.contains(i) by {
        assert(f(rows[i]));
        let m = at.index_of(i);
        assert(found.contains(m));
        let k = found.index_of(m);
        assert(some[k] == i);
    }
    let whole = lemma_goes_on(by, rows, some, g, rows.len());
    assert forall|i: int| 0 <= i < rows.len() <==> #[trigger] whole.contains(i) by {
        if some.contains(i) {
            let k = some.index_of(i);
            assert(g(some[k]));
        }
    }
    lemma_all_order(whole, rows.len());
    lemma_goes_allowed(by, rows, whole);
    let made = |i: int| of_events(rows[i], unsorted(rows[i].row));
    assert forall|i: int| 0 <= i < whole.len() implies g(#[trigger] whole[i]) == f(
        made(whole[i]),
    ) by {
        assert(0 <= whole[i] < rows.len());
        assert(tidy_row(cols, rows[whole[i]].row));
        assert(keeps_row(t, cols, cond, rows[whole[i]].row) == keeps_row(
            t,
            cols,
            cond,
            unsorted(rows[whole[i]].row),
        ));
    }
    lemma_filter_mapped(whole, made, f, g);
    assert(in_turn(out, found) =~= some.map_values(made)) by {
        assert forall|i: int| 0 <= i < found.len() implies #[trigger] in_turn(out, found)[i]
            == made(some[i]) by {
            assert(0 <= found[i] < out.len());
            assert(out[found[i]] == rows[at[found[i]]]);
        }
    }
    assert(in_turn(rows, whole) =~= whole.map_values(made));
    whole
}

/// `WHERE` behind a sort: what it gives of a tidy table, whatever that comes from, is in
/// each order of the last sort what the command gives, and is tidy.
///
/// The first of what is asked is what [`Lower::where_stage`](super::expr::Lower) says of
/// the plan it makes, for the tables that its input gives.
pub(super) proof fn lemma_where_turned(
    node: Json,
    h: How,
    cols: Columns,
    cond: Expr,
    series: bool,
    by: Turns,
    may: spec_fn(Flow) -> bool,
)
    requires
        gives(node, h, cols, series, then(tidied(turned(by, may), cols), where_step(h.t, cond))),
        apart(cols),
        proved(cond) || tests_casing(cond),
        events_mind_no_sort(h.t, cols, cond),
    ensures
        gives(node, h, cols, series, turned(by, then(may, where_step(h.t, cond)))),
        tidy(node, h, cols),
{
    lemma_minds_no_sort(h.t, cols, cond);
    let step = where_step(h.t, cond);
    let had = then(tidied(turned(by, may), cols), step);
    let f = keeps_tuple(h.t, cols, cond);
    assert forall|x: Flow| x.cols == cols && x.series == series && had(x) implies #[trigger] turned(
        by,
        then(may, step),
    )(x) by {
        let before = choose|before: Flow| #[trigger]
            tidied(turned(by, may), cols)(before) && step(before, x);
        let g = |r: Tuple| super::meaning::kept(asked(h.t, cols, r.row), cond);
        assert(f =~= g);
        assert(x.rows == before.rows.filter(f));
        assert forall|found: Seq<int>| #[trigger] allowed(by, x.rows, found) implies then(
            may,
            step,
        )(Flow { rows: in_turn(x.rows, found), ..x }) by {
            let whole = lemma_where_order(h.t, by, cols, cond, before.rows, found);
            let first = Flow { rows: in_turn(before.rows, whole), ..before };
            assert(may(first));
            assert(step(first, Flow { rows: in_turn(x.rows, found), ..x }));
        }
    }
    super::sorted_proof::lemma_gives_weaker(
        node,
        h,
        cols,
        series,
        had,
        turned(by, then(may, step)),
    );
    assert forall|x: Flow| #[trigger] had(x) && x.cols == cols implies tidy_flow(x) by {
        let before = choose|before: Flow| #[trigger]
            tidied(turned(by, may), cols)(before) && step(before, x);
        let g = |r: Tuple| super::meaning::kept(asked(h.t, cols, r.row), cond);
        assert(x.rows == before.rows.filter(g));
        assert forall|i: int| 0 <= i < x.rows.len() implies tidy_row(
            x.cols,
            (#[trigger] x.rows[i]).row,
        ) by {
            lemma_filter_from(before.rows, g, i);
            let k = before.rows.index_of(x.rows[i]);
            assert(tidy_row(before.cols, before.rows[k].row));
        }
    }
    lemma_tidy_given(node, h, cols, series, had);
}

/// One field of an `EVAL` up to where a column is stored: what stands for it has the columns
/// that the field leaves, so nothing is lost of what is known of them.
pub(super) open spec fn standing_same(step: spec_fn(Flow, Flow) -> bool) -> spec_fn(
    Flow,
    Flow,
) -> bool {
    |before: Flow, after: Flow|
        exists|meant: Flow| #[trigger]
            step(before, meant) && stands_for(meant, after) && after.cols == meant.cols
}

// EVAL --------------------------------------------------------------------------------
/// What comes of the tables that may come before by the first `n` fields, each up to
/// what stands for what it gives.
pub(super) open spec fn stood(
    may: spec_fn(Flow) -> bool,
    t: Told,
    fields: Seq<Field>,
    flags: Seq<bool>,
    n: nat,
) -> spec_fn(Flow) -> bool
    decreases n,
{
    if n == 0 || n > fields.len() || n > flags.len() {
        may
    } else {
        then(
            stood(may, t, fields, flags, (n - 1) as nat),
            standing_same(
                field_step(t, named_by(t, fields[n - 1]), fields[n - 1].value, flags[n - 1]),
            ),
        )
    }
}

/// Whether the value of an expression is one that a column of Elasticsearch holds, for each
/// row that Elasticsearch can have.
pub(super) open spec fn gives_flat(t: Told, cols: Columns, e: Expr) -> bool {
    forall|row: Record| tidy_row(cols, row) ==> flat(#[trigger] value(asked(t, cols, row), e))
}

/// What an `EVAL` behind a sort asks of each of its fields, with the columns that it reads.
pub(super) open spec fn fields_flat(
    t: Told,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
) -> bool {
    forall|k: int|
        0 <= k < fields.len() ==> {
            let e = (#[trigger] fields[k]).value;
            let read = cols_at(t, cols, fields, flags, k as nat);
            proved(e) && gives_flat(t, read, e) && events_mind_no_sort(t, read, e)
        }
}

/// So each reads the same whether or not the columns of a sort are in the row.
pub(super) proof fn lemma_fields_mind_no_sort(
    t: Told,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
)
    requires
        apart(cols),
        fields_flat(t, cols, fields, flags),
    ensures
        fields_mind_no_sort(t, cols, fields, flags),
{
    hide(proved);
    hide(value);
    hide(tidy_row);
    hide(cols_at);
    assert forall|k: int| 0 <= k < fields.len() implies value_minds_no_sort(
        t,
        cols_at(t, cols, fields, flags, k as nat),
        (#[trigger] fields[k]).value,
    ) by {
        let e = fields[k].value;
        let read = cols_at(t, cols, fields, flags, k as nat);
        lemma_cols_apart(t, cols, fields, flags, k as nat);
        assert forall|row: Record| tidy_row(read, row) implies #[trigger] value(
            asked(t, read, row),
            e,
        ) == value(asked(t, read, unsorted(row)), e) && flat(value(asked(t, read, row), e)) by {
            assert(flat_row(row)) by {
                reveal(tidy_row);
            }
            lemma_same_value(t, read, e, row);
        }
    }
}

/// Whether the value of an expression is one that a column of Elasticsearch holds, and
/// is the same whether or not the columns of a sort are in the row, for each row that
/// Elasticsearch can have.
pub(super) open spec fn value_minds_no_sort(t: Told, cols: Columns, e: Expr) -> bool {
    forall|row: Record|
        tidy_row(cols, row) ==> #[trigger] value(asked(t, cols, row), e) == value(
            asked(t, cols, unsorted(row)),
            e,
        ) && flat(value(asked(t, cols, row), e))
}

/// The same of each field of an `EVAL`, with the columns that it reads.
pub(super) open spec fn fields_mind_no_sort(
    t: Told,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
) -> bool {
    forall|k: int|
        0 <= k < fields.len() ==> value_minds_no_sort(
            t,
            cols_at(t, cols, fields, flags, k as nat),
            (#[trigger] fields[k]).value,
        )
}

/// The columns stay apart when one is set under its own name.
pub(super) proof fn lemma_field_apart(cols: Columns, name: Text, e: Expr, single: bool)
    requires
        apart(cols),
    ensures
        apart(field_cols(cols, name, e, single)),
        stored(field_cols(cols, name, e, single), name) == doubled(name),
        forall|other: Text|
            other != name ==> #[trigger] stored(field_cols(cols, name, e, single), other) == stored(
                cols,
                other,
            ),
{
    let after = field_cols(cols, name, e, single);
    assert forall|a: Text, b: Text| #[trigger]
        stored(after, a) == #[trigger] stored(after, b) implies a == b by {
        lemma_stored_kinds(cols, a);
        lemma_stored_kinds(cols, b);
        super::columns_proof::lemma_doubled_one(a, b);
        assert(a == name || stored(after, a) == stored(cols, a));
        assert(b == name || stored(after, b) == stored(cols, b));
    }
}

/// What a row has once a column is written.
pub(super) proof fn lemma_with_at(row: Record, name: Text, v: Value, s: Text)
    ensures
        value_at(with(row, name, v), s) == if s == name {
            v
        } else {
            value_at(row, s)
        },
{
    lemma_with(row, name, v, s);
}

/// The row with one field set has what it had under every other name.
pub(super) proof fn lemma_field_at(t: Told, cols: Columns, name: Text, e: Expr, row: Record)
    requires
        tidy_row(cols, row),
        value_minds_no_sort(t, cols, e),
    ensures
        forall|s: Text| #[trigger]
            value_at(field_row(t, cols, name, e, row), s) == if s == doubled(name) {
                value(asked(t, cols, row), e)
            } else {
                value_at(row, s)
            },
        forall|s: Text| #[trigger]
            value_at(field_row(t, cols, name, e, unsorted(row)), s) == if s == doubled(name) {
                value(asked(t, cols, row), e)
            } else {
                value_at(unsorted(row), s)
            },
        flat(value(asked(t, cols, row), e)),
{
    let v = value(asked(t, cols, row), e);
    assert(v == value(asked(t, cols, unsorted(row)), e) && flat(v));
    assert forall|s: Text| #[trigger]
        value_at(field_row(t, cols, name, e, row), s) == if s == doubled(name) {
            v
        } else {
            value_at(row, s)
        } by {
        lemma_with_at(row, doubled(name), v, s);
    }
    assert forall|s: Text| #[trigger]
        value_at(field_row(t, cols, name, e, unsorted(row)), s) == if s == doubled(name) {
            v
        } else {
            value_at(unsorted(row), s)
        } by {
        lemma_with_at(unsorted(row), doubled(name), v, s);
    }
}

/// A row with one field set is tidy, and keeps the keys of the sort.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_field_tidy(
    t: Told,
    by: Turns,
    cols: Columns,
    name: Text,
    e: Expr,
    single: bool,
    row: Record,
)
    requires
        apart(cols),
        named_turns(by),
        tidy_row(cols, row),
        value_minds_no_sort(t, cols, e),
    ensures
        tidy_row(field_cols(cols, name, e, single), field_row(t, cols, name, e, row)),
        turn_values(by)(field_row(t, cols, name, e, row)) == turn_values(by)(row),
{
    let after = field_cols(cols, name, e, single);
    let out = field_row(t, cols, name, e, row);
    lemma_field_at(t, cols, name, e, row);
    lemma_field_apart(cols, name, e, single);
    lemma_with_flat(row, doubled(name), value(asked(t, cols, row), e));
    lemma_unmarked_names();
    lemma_with_unmarked(row, doubled(name), value(asked(t, cols, row), e));
    assert forall|k: int| 0 <= k < by.len() implies value_at(out, (#[trigger] by[k]).0) == value_at(
        row,
        by[k].0,
    ) by {
        lemma_sort_own(by[k].0);
    }
    lemma_same_keys(by, out, row);
    assert forall|other: Text|
        !known_to(after, other) || stored(after, other) != doubled(other) implies value_at(
        out,
        #[trigger] doubled(other),
    ) is Missing by {
        super::columns_proof::lemma_doubled_one(other, name);
        assert(other != name);
        assert(stored(after, other) == stored(cols, other));
        assert(value_at(row, doubled(other)) is Missing);
    }
}

/// Without the keys of the sort it reads as the row without them with the field set.
#[verifier::spinoff_prover]
proof fn lemma_field_stands(t: Told, cols: Columns, name: Text, e: Expr, single: bool, row: Record)
    requires
        apart(cols),
        tidy_row(cols, row),
        value_minds_no_sort(t, cols, e),
    ensures
        row_stands(
            field_cols(cols, name, e, single),
            field_row(t, cols, name, e, unsorted(row)),
            field_cols(cols, name, e, single),
            unsorted(field_row(t, cols, name, e, row)),
        ),
{
    let after = field_cols(cols, name, e, single);
    let out = field_row(t, cols, name, e, row);
    let plain = field_row(t, cols, name, e, unsorted(row));
    lemma_field_at(t, cols, name, e, row);
    lemma_field_apart(cols, name, e, single);
    assert forall|other: Text| #[trigger]
        known_to(after, other) && seen(after, plain, other) == seen(after, unsorted(out), other)
            || !known_to(after, other) && value_at(unsorted(out), doubled(other)) is Missing by {
        let s = stored(after, other);
        lemma_stored_kinds(after, other);
        lemma_unsorted_at(row, s);
        lemma_unsorted_at(out, s);
        lemma_unsorted_at(out, doubled(other));
        if !known_to(after, other) {
            super::columns_proof::lemma_doubled_one(other, name);
            assert(other != name);
            assert(value_at(row, doubled(other)) is Missing);
        }
    }
}

/// Tables whose rows have the same keys, one made of the other, behind a sort: each order
/// of the one is an order of the other, and what the field gives stands for what it gives
/// of the rows in that order.
#[verifier::spinoff_prover]
proof fn lemma_field_flow(
    t: Told,
    by: Turns,
    name: Text,
    e: Expr,
    single: bool,
    before: Flow,
    after: Flow,
    prior: spec_fn(Flow) -> bool,
)
    requires
        apart(before.cols),
        named_turns(by),
        tidy_flow(before),
        value_minds_no_sort(t, before.cols, e),
        field_step(t, name, e, single)(before, after),
        turned(by, prior)(before),
    ensures
        tidy_flow(after),
        turned(by, then(prior, standing_same(field_step(t, name, e, single))))(after),
{
    hide(stands);
    hide(row_stands);
    hide(tidy_row);
    hide(field_row);
    hide(field_cols);
    hide(turn_values);
    hide(value_minds_no_sort);
    hide(unsorted);
    let cols = before.cols;
    let step = field_step(t, name, e, single);
    let (rows, out) = (before.rows, after.rows);
    assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] out[i]).row == field_row(
        t,
        cols,
        name,
        e,
        rows[i].row,
    ) && out[i].behind == rows[i].behind && tidy_row(after.cols, out[i].row) && turn_values(by)(
        out[i].row,
    ) == turn_values(by)(rows[i].row) by {
        assert(tidy_row(before.cols, rows[i].row));
        lemma_field_tidy(t, by, cols, name, e, single, rows[i].row);
    }
    assert forall|found: Seq<int>| #[trigger] allowed(by, out, found) implies then(
        prior,
        standing_same(step),
    )(Flow { rows: in_turn(out, found), ..after }) by {
        lemma_same_turns(by, rows, out, found);
        let mine = in_turn(rows, found);
        let first = Flow { rows: mine, ..before };
        assert(prior(first));
        let said = Flow {
            cols: after.cols,
            rows: mine.map_values(field_tuple(t, cols, name, e)),
            series: before.series,
        };
        let last = Flow { rows: in_turn(out, found), ..after };
        assert(step(first, said));
        assert(stands_for(said, last)) by {
            assert forall|i: int| 0 <= i < said.rows.len() implies (#[trigger] said.rows[i]).behind
                == last.rows[i].behind && row_stands(
                said.cols,
                said.rows[i].row,
                last.cols,
                last.rows[i].row,
            ) by {
                let m = found[i];
                assert(0 <= m < rows.len());
                assert(out[m].row == field_row(t, cols, name, e, rows[m].row));
                assert(tidy_row(before.cols, rows[m].row));
                lemma_field_stands(t, cols, name, e, single, rows[m].row);
            }
        }
        assert(standing_same(step)(first, last));
    }
}

/// What each field sets, in an order that the keys allow.
#[verifier::spinoff_prover]
proof fn lemma_fields_turn(
    t: Told,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    by: Turns,
    may: spec_fn(Flow) -> bool,
    n: nat,
    f: Flow,
)
    requires
        apart(cols),
        named_turns(by),
        fields_mind_no_sort(t, cols, fields, flags),
        n <= fields.len(),
        flags.len() == fields.len(),
        chained(tidied(turned(by, may), cols), t, fields, flags, n)(f),
    ensures
        f.cols == cols_at(t, cols, fields, flags, n),
        apart(f.cols),
        tidy_flow(f),
        turned(by, stood(may, t, fields, flags, n))(f),
    decreases n,
{
    if n > 0 {
        let k = (n - 1) as nat;
        let (name, e, single) = (
            named_by(t, fields[k as int]),
            fields[k as int].value,
            flags[k as int],
        );
        let step = field_step(t, name, e, single);
        let prior = chained(tidied(turned(by, may), cols), t, fields, flags, k);
        let before = choose|before: Flow| #[trigger] prior(before) && step(before, f);
        lemma_fields_turn(t, cols, fields, flags, by, may, k, before);
        assert(value_minds_no_sort(t, before.cols, fields[k as int].value));
        lemma_field_apart(before.cols, name, e, single);
        lemma_field_flow(t, by, name, e, single, before, f, stood(may, t, fields, flags, k));
    }
}

/// The columns after an `EVAL` are apart.
pub(super) proof fn lemma_cols_apart(
    t: Told,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    n: nat,
)
    requires
        apart(cols),
    ensures
        apart(cols_at(t, cols, fields, flags, n)),
    decreases n,
{
    if !(n == 0 || n > fields.len() || n > flags.len()) {
        let k = (n - 1) as nat;
        lemma_cols_apart(t, cols, fields, flags, k);
        lemma_field_apart(
            cols_at(t, cols, fields, flags, k),
            named_by(t, fields[k as int]),
            fields[k as int].value,
            flags[k as int],
        );
    }
}

/// `EVAL` behind a sort, of what [`Lower::eval`](super::expr::Lower) says of the plan it
/// makes for the tables that its input gives.
pub(super) proof fn lemma_eval_turned(
    node: Json,
    h: How,
    cols: Columns,
    fields: Seq<Field>,
    flags: Seq<bool>,
    series: bool,
    by: Turns,
    may: spec_fn(Flow) -> bool,
)
    requires
        gives(
            node,
            h,
            cols_at(h.t, cols, fields, flags, fields.len()),
            series,
            chained(tidied(turned(by, may), cols), h.t, fields, flags, fields.len()),
        ),
        apart(cols),
        named_turns(by),
        flags.len() == fields.len(),
        fields_flat(h.t, cols, fields, flags),
    ensures
        gives(
            node,
            h,
            cols_at(h.t, cols, fields, flags, fields.len()),
            series,
            turned(by, stood(may, h.t, fields, flags, fields.len())),
        ),
        tidy(node, h, cols_at(h.t, cols, fields, flags, fields.len())),
{
    lemma_fields_mind_no_sort(h.t, cols, fields, flags);
    let n = fields.len();
    let after = cols_at(h.t, cols, fields, flags, n);
    let had = chained(tidied(turned(by, may), cols), h.t, fields, flags, n);
    let less = turned(by, stood(may, h.t, fields, flags, n));
    assert forall|x: Flow| x.cols == after && x.series == series && had(x) implies #[trigger] less(
        x,
    ) by {
        lemma_fields_turn(h.t, cols, fields, flags, by, may, n, x);
    }
    super::sorted_proof::lemma_gives_weaker(node, h, after, series, had, less);
    assert forall|x: Flow| #[trigger] had(x) && x.cols == after implies tidy_flow(x) by {
        lemma_fields_turn(h.t, cols, fields, flags, by, may, n, x);
    }
    lemma_cols_apart(h.t, cols, fields, flags, n);
    lemma_tidy_given(node, h, after, series, had);
}

} // verus!
