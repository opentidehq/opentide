//! The fields after `by` of a `top` or a `rare` that may hold several values.
//!
//! Splunk counts a row once for each value of each such field, repeated ones too, in the count of
//! a group and in what its share is a share of. So such a field is opened into a row for each of
//! its values ([`opened`]) before anything is counted, and what follows sees one value in it.
//!
//! What is proved: the rows of the table that [`opened`] makes have each key as often, and give
//! each group of `by` as many rows to take a share of, as those before ([`lemma_counts`]), so
//! the meaning's `ranking` of it is that of the table before ([`lemma_ranking_back`]).
//!
//! Left out of what is said, by name ([`may_open`]): such a field that is `_time` or
//! `_indextime`.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table as Tuples, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, one, with};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::cells::{cell, is_plain_row, lemma_reads_itself, lemma_written};
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::counted_rows::{
    flat, lemma_arranged_bag, lemma_flat_add, lemma_flat_bag, lemma_flat_one, lemma_members_bag,
    rows_in_turn,
};
#[cfg(verus_keep_ghost)]
use super::extracted_said::lemma_field_cell;
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flowing, flows, is_row, lemma_a_flow, lemma_goes_on_itself,
    lemma_wider_flow, may_run, names, order_known, rows_in,
};
#[cfg(verus_keep_ghost)]
use super::held::{Whole, is_flat};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{at, field_of};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{
    Ranked, cells_of, groups_layout, members, ranking, ranks, rows_with, times_in, values_of,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched};
#[cfg(verus_keep_ghost)]
use super::meaning::terms::text_of;
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, column_of, known_of, place_of};
#[cfg(verus_keep_ghost)]
use super::pins::{lemma_set_row, set_layout};
#[cfg(verus_keep_ghost)]
use super::renamed::lemma_known_held;
#[cfg(verus_keep_ghost)]
use super::stopped::{carries, is_over, lemma_carries_over, lemma_carries_placed};
use super::table::{Column, Running, Table, own};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{each_two, is_node, lemma_expand_says, lemma_set};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_absent, lemma_there, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::expanded::{
    Opening, count, lemma_count, lemma_expand_tells, lemma_longest, lists_of, row_at, rows_of,
    spread,
};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans, lemma_table_of, table_of};
use crate::words::{DropKeep, Maps};

verus! {

// ---- What is opened
/// The column of a field once it is opened: one value.
pub(in crate::spl) open spec fn one_value(was: Column) -> Column {
    Column { list: false, ..was }
}

/// The rows of one row: one for each value of the column, none where it has none.
pub(in crate::spl) open spec fn opened_row(p: Text) -> spec_fn(Record) -> Seq<Record> {
    |row: Record|
        if at(row, p) is Missing {
            Seq::empty()
        } else {
            listed(at(row, p)).map_values(|x: Value| with(row, p, x))
        }
}

/// The rows once the first `n` fields of `by` that may hold a list are opened.
pub(in crate::spl) open spec fn open_all(
    cols: Layout,
    by: Seq<Text>,
    rows: Seq<Record>,
    n: nat,
) -> Seq<Record>
    decreases n,
{
    if n == 0 {
        rows
    } else {
        let before = open_all(cols, by, rows, (n - 1) as nat);
        let name = by[n - 1];
        if known_of(cols, name).list {
            flat(before, opened_row(column_of(name)))
        } else {
            before
        }
    }
}

/// The columns then.
pub(in crate::spl) open spec fn open_cols(cols: Layout, by: Seq<Text>, n: nat) -> Layout
    decreases n,
{
    if n == 0 {
        cols
    } else {
        let before = open_cols(cols, by, (n - 1) as nat);
        let name = by[n - 1];
        if known_of(cols, name).list {
            set_layout(before, name, one_value(known_of(cols, name)))
        } else {
            before
        }
    }
}

/// Whether the fields of `by` that may hold a list are none of the two times.
pub(in crate::spl) open spec fn are_openable(cols: Layout, by: Seq<Text>) -> bool {
    forall|i: int|
        0 <= i < by.len() && known_of(cols, #[trigger] by[i]).list ==> by[i] != "_time"@ && by[i]
            != "_indextime"@
}

/// Whether the fields of `by` of a row that may hold a list hold no list within a list.
pub(in crate::spl) open spec fn opens_row(cols: Layout, by: Seq<Text>, row: Record) -> bool {
    forall|i: int|
        0 <= i < by.len() && known_of(cols, #[trigger] by[i]).list ==> opens_at(
            row,
            column_of(by[i]),
        )
}

/// The same of one column: it has a value or none, and lists what it has.
pub(in crate::spl) open spec fn opens_at(row: Record, p: Text) -> bool {
    &&& cell(row, p) is Missing <==> at(row, p) is Missing
    &&& listed(cell(row, p)) == listed(at(row, p))
}

/// The same of each row.
pub(in crate::spl) open spec fn all_open(cols: Layout, by: Seq<Text>, rows: Seq<Record>) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> opens_row(cols, by, #[trigger] rows[i])
}

/// The same of each table that is allowed.
pub(in crate::spl) open spec fn opens_tables(
    cols: Layout,
    by: Seq<Text>,
    may: spec_fn(Ground, Flow) -> bool,
) -> bool {
    forall|g: Ground, f: Flow| #[trigger] may(g, f) && f.cols == cols ==> all_open(cols, by, f.rows)
}

/// What is known of the other fields stays, and each opened one holds one value.
pub(in crate::spl) open spec fn same_shape(a: Layout, b: Layout) -> bool {
    &&& b.elements == a.elements
    &&& b.clock == a.clock
    &&& b.arrival == a.arrival
    &&& b.closed == a.closed
    &&& forall|n: Text| (#[trigger] known_of(b, n)).kind == known_of(a, n).kind
    &&& forall|n: Text| (#[trigger] known_of(b, n)).evaluated == known_of(a, n).evaluated
    &&& forall|n: Text| #[trigger] place_of(b, n) == place_of(a, n)
}

/// Opening one field keeps the shape.
#[verifier::spinoff_prover]
proof fn lemma_shape_set(cols: Layout, name: Text)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        known_of(cols, name).list,
        name != "_time"@ && name != "_indextime"@,
    ensures
        same_shape(cols, set_layout(cols, name, one_value(known_of(cols, name)))),
        !known_of(set_layout(cols, name, one_value(known_of(cols, name))), name).list,
        place_of(cols, name) == column_of(name),
        forall|n: Text|
            n != name ==> #[trigger] known_of(
                set_layout(cols, name, one_value(known_of(cols, name))),
                n,
            ) == known_of(cols, n),
{
    let to = set_layout(cols, name, one_value(known_of(cols, name)));
    assert forall|n: Text| n != name implies #[trigger] known_of(to, n) == known_of(cols, n) by {}
    assert(known_of(to, name) == one_value(known_of(cols, name)));
    assert forall|n: Text|
        (#[trigger] known_of(to, n)).kind == known_of(cols, n).kind && known_of(to, n).evaluated
            == known_of(cols, n).evaluated by {
        if n != name {
            assert(known_of(to, n) == known_of(cols, n));
        }
    }
    assert forall|n: Text| #[trigger] place_of(to, n) == place_of(cols, n) by {}
}

/// The columns once the first `n` are opened: the shape stays, and each of them holds one value.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_open_cols(cols: Layout, by: Seq<Text>, n: nat)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        by.no_duplicates(),
        are_openable(cols, by),
        n <= by.len(),
    ensures
        same_shape(cols, open_cols(cols, by, n)),
        forall|i: int| 0 <= i < n ==> !(known_of(open_cols(cols, by, n), #[trigger] by[i])).list,
        forall|m: Text|
            !by.take(n as int).contains(m) ==> #[trigger] known_of(open_cols(cols, by, n), m)
                == known_of(cols, m),
    decreases n,
{
    hide(known_of);
    hide(set_layout);
    hide(place_of);
    if n == 0 {
        assert(same_shape(cols, cols));
    } else {
        let m = (n - 1) as nat;
        lemma_open_cols(cols, by, m);
        let (before, name) = (open_cols(cols, by, m), by[n - 1]);
        assert(!by.take(m as int).contains(name)) by {
            if by.take(m as int).contains(name) {
                let i = choose|i: int| 0 <= i < m && by.take(m as int)[i] == name;
                assert(by[i] == by[n - 1]);
            }
        }
        assert(known_of(before, name) == known_of(cols, name));
        let now = open_cols(cols, by, n);
        assert forall|w: Text| !by.take(n as int).contains(w) implies #[trigger] known_of(now, w)
            == known_of(cols, w) by {
            assert(by.take(n as int)[n - 1] == name);
            assert(!by.take(m as int).contains(w)) by {
                if by.take(m as int).contains(w) {
                    let i = choose|i: int| 0 <= i < m && by.take(m as int)[i] == w;
                    assert(by.take(n as int)[i] == w);
                }
            }
            if known_of(cols, name).list {
                lemma_shape_set(before, name);
                assert(w != name);
            }
        }
        if known_of(cols, name).list {
            lemma_shape_set(before, name);
        }
        assert forall|i: int| 0 <= i < n implies !(known_of(now, #[trigger] by[i])).list by {
            if i < m {
                if known_of(cols, name).list {
                    lemma_shape_set(before, name);
                    assert(by[i] != name);
                }
            }
        }
    }
}

/// Where no field of `by` may hold a list, nothing is opened.
pub(in crate::spl) proof fn lemma_open_none(cols: Layout, by: Seq<Text>, rows: Seq<Record>, n: nat)
    requires
        n <= by.len(),
        forall|i: int| 0 <= i < by.len() ==> !(known_of(cols, #[trigger] by[i])).list,
    ensures
        open_all(cols, by, rows, n) == rows,
    decreases n,
{
    if n > 0 {
        lemma_open_none(cols, by, rows, (n - 1) as nat);
        assert(!known_of(cols, by[n - 1]).list);
    }
}

// ---- How often a row has a key
/// How often a value has a text.
spec fn count_text(v: Value, t: Text) -> nat {
    values_of(v).filter(|x: Value| text_of(x) == Some(t)).len()
}

/// A row has a key as often as the cell at one place has its text, times what the others give.
#[verifier::spinoff_prover]
proof fn lemma_times_at(cells: Seq<Value>, k: Seq<Text>, j: int) -> (others: nat)
    requires
        cells.len() == k.len(),
        0 <= j < k.len(),
    ensures
        forall|v: Value| #[trigger]
            times_in(cells.update(j, v), k, false) == others * count_text(v, k[j]),
    decreases k.len(),
{
    hide(values_of);
    hide(text_of);
    let n = k.len();
    if j == n - 1 {
        let others = times_in(cells.drop_last(), k.drop_last(), false);
        assert forall|v: Value| #[trigger]
            times_in(cells.update(j, v), k, false) == others * count_text(v, k[j]) by {
            let c = cells.update(j, v);
            assert(c.drop_last() =~= cells.drop_last());
            assert(c.last() == v);
        }
        others
    } else {
        let rest = lemma_times_at(cells.drop_last(), k.drop_last(), j);
        let last = count_text(cells.last(), k.last());
        let others = rest * last;
        assert forall|v: Value| #[trigger]
            times_in(cells.update(j, v), k, false) == others * count_text(v, k[j]) by {
            let c = cells.update(j, v);
            assert(c.drop_last() =~= cells.drop_last().update(j, v));
            assert(c.last() == cells.last());
            assert(k.drop_last()[j] == k[j]);
            assert(times_in(c, k, false) == times_in(c.drop_last(), k.drop_last(), false) * last);
            let x = count_text(v, k[j]);
            assert((rest * x) * last == (rest * last) * x) by (nonlinear_arith);
        }
        others
    }
}

/// The members of two lists of rows.
proof fn lemma_members_add(
    a: Seq<Record>,
    b: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    k: Seq<Text>,
)
    ensures
        members(a + b, cells, k, false).len() == members(a, cells, k, false).len() + members(
            b,
            cells,
            k,
            false,
        ).len(),
    decreases b.len(),
{
    hide(times_in);
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_members_add(a, b.drop_last(), cells, k);
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

/// The same of rows that have the same cells.
proof fn lemma_members_same(
    rows: Seq<Record>,
    a: spec_fn(Record) -> Seq<Value>,
    b: spec_fn(Record) -> Seq<Value>,
    k: Seq<Text>,
)
    requires
        forall|i: int| 0 <= i < rows.len() ==> a(#[trigger] rows[i]) == b(rows[i]),
    ensures
        members(rows, a, k, false) == members(rows, b, k, false),
    decreases rows.len(),
{
    hide(times_in);
    if rows.len() > 0 {
        let front = rows.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies a(#[trigger] front[i]) == b(
            front[i],
        ) by {
            assert(front[i] == rows[i]);
        }
        lemma_members_same(front, a, b, k);
        assert(rows.last() == rows[rows.len() - 1]);
    }
}

/// An element of a value of a plain row is one value.
proof fn lemma_element(row: Record, p: Text, i: int)
    requires
        is_plain_row(row),
        !(at(row, p) is Missing),
        0 <= i < listed(at(row, p)).len(),
    ensures
        ({
            let x = listed(at(row, p))[i];
            &&& !(x is List) && !(x is Map) && !(x is Missing)
            &&& one(x) == x && listed(x) == seq![x] && is_flat(x)
            &&& values_of(x) == seq![x]
        }),
{
    lemma_reads_itself(row, p);
    let x = listed(at(row, p))[i];
    assert(!(x is List) && !(x is Map) && !(x is Missing));
    assert(listed(x) =~= seq![x]);
}

/// The values of what a plain row has are its elements.
proof fn lemma_values_at(row: Record, p: Text)
    requires
        is_plain_row(row),
    ensures
        at(row, p) == one(cell(row, p)),
        one(at(row, p)) == at(row, p),
        !(at(row, p) is Missing) ==> values_of(at(row, p)) == listed(at(row, p)),
{
    lemma_reads_itself(row, p);
    super::cells::lemma_one_twice(cell(row, p));
}

/// A row with one value of a column is a plain row, and has each other field as it had.
#[verifier::spinoff_prover]
proof fn lemma_child(
    s: Searched,
    cols: Layout,
    to: Layout,
    all: Seq<Text>,
    j: int,
    row: Record,
    x: Value,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        same_shape(cols, to),
        all.no_duplicates(),
        0 <= j < all.len(),
        place_of(cols, all[j]) == column_of(all[j]),
        is_plain_row(row),
        !(x is List) && !(x is Missing) && one(x) == x && is_flat(x),
    ensures
        is_plain_row(with(row, column_of(all[j]), x)),
        cells_of(s, to, all)(with(row, column_of(all[j]), x)) == cells_of(s, cols, all)(row).update(
            j,
            x,
        ),
{
    hide(is_plain_row);
    hide(cell);
    hide(place_of);
    hide(super::meaning::field);
    let p = column_of(all[j]);
    let now = with(row, p, x);
    lemma_written(row, p, x);
    let (a, b) = (cells_of(s, to, all)(now), cells_of(s, cols, all)(row).update(j, x));
    assert forall|t: int| 0 <= t < all.len() implies a[t] == b[t] by {
        let name = all[t];
        lemma_field_cell(s, to, now, name);
        lemma_field_cell(s, cols, row, name);
        assert(place_of(to, name) == place_of(cols, name));
        assert(a[t] == field_of(s, to, now, name));
        if t != j {
            assert(name != all[j]);
            super::ranked_share::lemma_plain_place(cols, name, all[j]);
        }
    }
    assert(a =~= b);
}

/// The rows of one row have a key as often as it does.
#[verifier::spinoff_prover]
proof fn lemma_children(
    s: Searched,
    cols: Layout,
    to: Layout,
    all: Seq<Text>,
    j: int,
    row: Record,
    k: Seq<Text>,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        same_shape(cols, to),
        all.no_duplicates(),
        0 <= j < all.len(),
        k.len() == all.len(),
        place_of(cols, all[j]) == column_of(all[j]),
        is_plain_row(row),
    ensures
        members(opened_row(column_of(all[j]))(row), cells_of(s, to, all), k, false).len()
            == times_in(cells_of(s, cols, all)(row), k, false),
{
    hide(is_plain_row);
    hide(times_in);
    hide(values_of);
    hide(text_of);
    hide(cells_of);
    hide(place_of);
    hide(super::meaning::field);
    let p = column_of(all[j]);
    let cells = cells_of(s, cols, all)(row);
    assert(cells.len() == all.len() && cells[j] == at(row, p)) by {
        reveal(cells_of);
        lemma_field_cell_of(s, cols, row, all[j]);
        lemma_values_at(row, p);
    }
    let others = lemma_times_at(cells, k, j);
    assert(cells.update(j, cells[j]) =~= cells);
    assert(times_in(cells, k, false) == others * count_text(cells[j], k[j]));
    let v = at(row, p);
    if v is Missing {
        assert(count_text(v, k[j]) == 0) by {
            reveal(values_of);
            reveal(Seq::filter);
        }
        assert(opened_row(p)(row) =~= Seq::empty());
        assert(others * 0 == 0) by (nonlinear_arith);
    } else {
        let items = listed(v);
        assert(count_text(v, k[j]) == items.filter(|x: Value| text_of(x) == Some(k[j])).len()) by {
            lemma_values_at(row, p);
        }
        lemma_some_children(s, cols, to, all, j, row, k, others, items.len() as int);
        assert(items.take(items.len() as int) =~= items);
        assert(opened_row(p)(row) =~= items.map_values(|x: Value| with(row, p, x)));
    }
}

/// What a field of a plain row holds.
proof fn lemma_field_cell_of(s: Searched, cols: Layout, row: Record, name: Text)
    requires
        is_plain_row(row),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        field_of(s, cols, row, name) == one(cell(row, place_of(cols, name))),
{
    lemma_field_cell(s, cols, row, name);
}

/// The same of the first `n` values.
#[verifier::spinoff_prover]
proof fn lemma_some_children(
    s: Searched,
    cols: Layout,
    to: Layout,
    all: Seq<Text>,
    j: int,
    row: Record,
    k: Seq<Text>,
    others: nat,
    n: int,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        same_shape(cols, to),
        all.no_duplicates(),
        0 <= j < all.len(),
        k.len() == all.len(),
        place_of(cols, all[j]) == column_of(all[j]),
        is_plain_row(row),
        !(at(row, column_of(all[j])) is Missing),
        0 <= n <= listed(at(row, column_of(all[j]))).len(),
        forall|v: Value| #[trigger]
            times_in(cells_of(s, cols, all)(row).update(j, v), k, false) == others * count_text(
                v,
                k[j],
            ),
    ensures
        members(
            listed(at(row, column_of(all[j]))).take(n).map_values(
                |x: Value| with(row, column_of(all[j]), x),
            ),
            cells_of(s, to, all),
            k,
            false,
        ).len() == others * listed(at(row, column_of(all[j]))).take(n).filter(
            |x: Value| text_of(x) == Some(k[j]),
        ).len(),
    decreases n,
{
    hide(is_plain_row);
    hide(times_in);
    hide(text_of);
    hide(cells_of);
    hide(place_of);
    hide(at);
    let p = column_of(all[j]);
    let items = listed(at(row, p));
    let make = |x: Value| with(row, p, x);
    let cells = cells_of(s, to, all);
    let has = |x: Value| text_of(x) == Some(k[j]);
    reveal(Seq::filter);
    if n == 0 {
        assert(items.take(0).map_values(make) =~= Seq::empty());
        assert(items.take(0).filter(has) =~= Seq::empty());
        assert(others * 0 == 0) by (nonlinear_arith);
    } else {
        lemma_some_children(s, cols, to, all, j, row, k, others, n - 1);
        let x = items[n - 1];
        lemma_element(row, p, n - 1);
        let (less, now) = (items.take(n - 1), items.take(n));
        assert(now.drop_last() =~= less);
        assert(now.last() == x);
        assert(now.map_values(make).drop_last() =~= less.map_values(make));
        assert(now.map_values(make).last() == with(row, p, x));
        lemma_child(s, cols, to, all, j, row, x);
        let c = count_text(x, k[j]);
        assert(c == if has(x) {
            1nat
        } else {
            0nat
        }) by {
            reveal_with_fuel(Seq::filter, 2);
            assert(seq![x].drop_last() =~= Seq::<Value>::empty());
        }
        let (a, b) = (less.filter(has).len(), now.filter(has).len());
        assert(b == a + c);
        assert(others * (a + c) == others * a + others * c) by (nonlinear_arith);
    }
}

// ---- One field opened
/// The rows of rows, each a plain one.
proof fn lemma_plain_opened(rows: Seq<Record>, p: Text)
    requires
        forall|i: int| 0 <= i < rows.len() ==> is_plain_row(#[trigger] rows[i]),
    ensures
        forall|i: int|
            0 <= i < flat(rows, opened_row(p)).len() ==> is_plain_row(
                #[trigger] flat(rows, opened_row(p))[i],
            ),
    decreases rows.len(),
{
    hide(is_plain_row);
    if rows.len() > 0 {
        let front = rows.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies is_plain_row(#[trigger] front[i]) by {
            assert(front[i] == rows[i]);
        }
        lemma_plain_opened(front, p);
        let row = rows.last();
        assert(row == rows[rows.len() - 1]);
        let last = opened_row(p)(row);
        assert forall|i: int| 0 <= i < last.len() implies is_plain_row(#[trigger] last[i]) by {
            lemma_element(row, p, i);
            lemma_written(row, p, listed(at(row, p))[i]);
        }
        let (a, all) = (flat(front, opened_row(p)), flat(rows, opened_row(p)));
        assert(all == a + last);
        assert forall|i: int| 0 <= i < all.len() implies is_plain_row(#[trigger] all[i]) by {
            if i < a.len() {
                assert(all[i] == a[i]);
            } else {
                assert(all[i] == last[i - a.len()]);
            }
        }
    }
}

/// The rows of a table have a key as often once a field is opened.
#[verifier::spinoff_prover]
proof fn lemma_opened_members(
    s: Searched,
    cols: Layout,
    to: Layout,
    all: Seq<Text>,
    j: int,
    rows: Seq<Record>,
    k: Seq<Text>,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        same_shape(cols, to),
        all.no_duplicates(),
        0 <= j < all.len(),
        k.len() == all.len(),
        place_of(cols, all[j]) == column_of(all[j]),
        forall|i: int| 0 <= i < rows.len() ==> is_plain_row(#[trigger] rows[i]),
    ensures
        members(flat(rows, opened_row(column_of(all[j]))), cells_of(s, to, all), k, false).len()
            == members(rows, cells_of(s, cols, all), k, false).len(),
    decreases rows.len(),
{
    hide(is_plain_row);
    hide(times_in);
    hide(opened_row);
    hide(cells_of);
    hide(place_of);
    let p = column_of(all[j]);
    if rows.len() > 0 {
        let front = rows.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies is_plain_row(#[trigger] front[i]) by {
            assert(front[i] == rows[i]);
        }
        lemma_opened_members(s, cols, to, all, j, front, k);
        let row = rows.last();
        assert(row == rows[rows.len() - 1]);
        lemma_members_add(flat(front, opened_row(p)), opened_row(p)(row), cells_of(s, to, all), k);
        lemma_children(s, cols, to, all, j, row, k);
    }
}

/// Whether each field of some cells has a value.
spec fn is_valued(cells: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < cells.len() ==> values_of(#[trigger] cells[i]).len() > 0
}

/// Of one row, the rows of it that have every field are those of it where it has every field.
#[verifier::spinoff_prover]
proof fn lemma_valued_children(
    s: Searched,
    cols: Layout,
    to: Layout,
    all: Seq<Text>,
    j: int,
    row: Record,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        same_shape(cols, to),
        all.no_duplicates(),
        0 <= j < all.len(),
        place_of(cols, all[j]) == column_of(all[j]),
        is_plain_row(row),
    ensures
        opened_row(column_of(all[j]))(row).filter(|r: Record| is_valued(cells_of(s, to, all)(r)))
            == if is_valued(cells_of(s, cols, all)(row)) {
            opened_row(column_of(all[j]))(row)
        } else {
            Seq::empty()
        },
{
    hide(is_plain_row);
    hide(cells_of);
    hide(place_of);
    hide(super::meaning::field);
    let p = column_of(all[j]);
    let out = opened_row(p)(row);
    let keep = |r: Record| is_valued(cells_of(s, to, all)(r));
    let cells = cells_of(s, cols, all)(row);
    assert(cells.len() == all.len() && cells[j] == at(row, p)) by {
        reveal(cells_of);
        lemma_field_cell_of(s, cols, row, all[j]);
        lemma_values_at(row, p);
    }
    assert forall|i: int| 0 <= i < out.len() implies keep(#[trigger] out[i]) == is_valued(
        cells,
    ) by {
        let x = listed(at(row, p))[i];
        lemma_element(row, p, i);
        lemma_child(s, cols, to, all, j, row, x);
        assert(out[i] == with(row, p, x));
        let c = cells.update(j, x);
        assert(values_of(c[j]).len() > 0);
        assert(values_of(cells[j]).len() > 0) by {
            lemma_values_at(row, p);
        }
        if is_valued(cells) {
            assert forall|t: int| 0 <= t < c.len() implies values_of(#[trigger] c[t]).len() > 0 by {
                if t != j {
                    assert(c[t] == cells[t]);
                }
            }
        }
        if is_valued(c) {
            assert forall|t: int| 0 <= t < cells.len() implies values_of(#[trigger] cells[t]).len()
                > 0 by {
                if t != j {
                    assert(c[t] == cells[t]);
                }
            }
        }
    }
    lemma_filter_all(out, keep, is_valued(cells));
}

/// A filter that says the same of each keeps all or none.
proof fn lemma_filter_all<A>(items: Seq<A>, keep: spec_fn(A) -> bool, says: bool)
    requires
        forall|i: int| 0 <= i < items.len() ==> keep(#[trigger] items[i]) == says,
    ensures
        items.filter(keep) == if says {
            items
        } else {
            Seq::<A>::empty()
        },
    decreases items.len(),
{
    reveal(Seq::filter);
    if items.len() > 0 {
        let front = items.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies keep(#[trigger] front[i]) == says by {
            assert(front[i] == items[i]);
        }
        lemma_filter_all(front, keep, says);
        assert(items.last() == items[items.len() - 1]);
        if says {
            assert(front.push(items.last()) =~= items);
        }
    } else {
        assert(items =~= Seq::<A>::empty());
    }
}

/// So of a table: what has every field is opened as it was.
#[verifier::spinoff_prover]
proof fn lemma_valued_opened(
    s: Searched,
    cols: Layout,
    to: Layout,
    all: Seq<Text>,
    j: int,
    rows: Seq<Record>,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        same_shape(cols, to),
        all.no_duplicates(),
        0 <= j < all.len(),
        place_of(cols, all[j]) == column_of(all[j]),
        forall|i: int| 0 <= i < rows.len() ==> is_plain_row(#[trigger] rows[i]),
    ensures
        flat(rows, opened_row(column_of(all[j]))).filter(
            |r: Record| is_valued(cells_of(s, to, all)(r)),
        ) == flat(
            rows.filter(|r: Record| is_valued(cells_of(s, cols, all)(r))),
            opened_row(column_of(all[j])),
        ),
    decreases rows.len(),
{
    hide(is_plain_row);
    hide(opened_row);
    hide(cells_of);
    hide(is_valued);
    hide(place_of);
    let p = column_of(all[j]);
    let q = opened_row(p);
    let after = |r: Record| is_valued(cells_of(s, to, all)(r));
    let keep = |r: Record| is_valued(cells_of(s, cols, all)(r));
    reveal(Seq::filter);
    if rows.len() > 0 {
        let front = rows.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies is_plain_row(#[trigger] front[i]) by {
            assert(front[i] == rows[i]);
        }
        lemma_valued_opened(s, cols, to, all, j, front);
        let row = rows.last();
        assert(row == rows[rows.len() - 1]);
        Seq::filter_distributes_over_add(flat(front, q), q(row), after);
        lemma_valued_children(s, cols, to, all, j, row);
        if keep(row) {
            assert(rows.filter(keep) == front.filter(keep).push(row));
            assert(front.filter(keep).push(row).drop_last() =~= front.filter(keep));
        } else {
            assert(rows.filter(keep) == front.filter(keep));
            assert(flat(front, q).filter(after) + Seq::<Record>::empty() =~= flat(front, q).filter(
                after,
            ));
        }
    } else {
        assert(rows.filter(keep) =~= Seq::empty());
        assert(flat(rows, q).filter(after) =~= Seq::empty());
    }
}

// ---- What a table counts
/// Whether two tables have each key of all the fields as often, and each `by` as many rows to
/// take a share of.
pub(in crate::spl) open spec fn same_counts(s: Searched, of: Ranked, a: Flow, b: Flow) -> bool {
    let all = of.by + of.fields;
    &&& forall|k: Seq<Text>|
        k.len() == all.len() ==> #[trigger] members(
            a.rows,
            cells_of(s, a.cols, all),
            k,
            false,
        ).len() == members(b.rows, cells_of(s, b.cols, all), k, false).len()
    &&& forall|g: Seq<Text>|
        g.len() == of.by.len() ==> #[trigger] rows_with(a.rows, cells_of(s, a.cols, all), g)
            == rows_with(b.rows, cells_of(s, b.cols, all), g)
}

/// The rows of a `by` that have every field are counted by the fields of `by` alone.
#[verifier::spinoff_prover]
proof fn lemma_rows_with_by(s: Searched, cols: Layout, of: Ranked, rows: Seq<Record>, g: Seq<Text>)
    requires
        g.len() == of.by.len(),
    ensures
        rows_with(rows, cells_of(s, cols, of.by + of.fields), g) == members(
            rows.filter(|r: Record| is_valued(cells_of(s, cols, of.by + of.fields)(r))),
            cells_of(s, cols, of.by),
            g,
            false,
        ).len(),
{
    hide(members);
    hide(super::meaning::field);
    let all = of.by + of.fields;
    let cells = cells_of(s, cols, all);
    let front = |row: Record| cells(row).take(g.len() as int);
    let keep = |row: Record|
        forall|i: int| 0 <= i < cells(row).len() ==> values_of(#[trigger] cells(row)[i]).len() > 0;
    let there = rows.filter(|r: Record| is_valued(cells_of(s, cols, all)(r)));
    super::cells::lemma_same_filter(rows, keep, |r: Record| is_valued(cells_of(s, cols, all)(r)));
    assert forall|i: int| 0 <= i < there.len() implies front(#[trigger] there[i]) == cells_of(
        s,
        cols,
        of.by,
    )(there[i]) by {
        assert(front(there[i]) =~= cells_of(s, cols, of.by)(there[i]));
    }
    lemma_members_same(there, front, cells_of(s, cols, of.by), g);
}

/// Opening one field of `by` counts the same.
#[verifier::spinoff_prover]
proof fn lemma_opened_counts(
    s: Searched,
    cols: Layout,
    to: Layout,
    of: Ranked,
    j: int,
    rows: Seq<Record>,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        same_shape(cols, to),
        (of.by + of.fields).no_duplicates(),
        0 <= j < of.by.len(),
        place_of(cols, of.by[j]) == column_of(of.by[j]),
        forall|i: int| 0 <= i < rows.len() ==> is_plain_row(#[trigger] rows[i]),
    ensures
        same_counts(
            s,
            of,
            Flow { rows, cols },
            Flow { rows: flat(rows, opened_row(column_of(of.by[j]))), cols: to },
        ),
{
    hide(is_plain_row);
    hide(opened_row);
    hide(cells_of);
    hide(rows_with);
    hide(members);
    hide(is_valued);
    hide(place_of);
    let all = of.by + of.fields;
    let p = column_of(of.by[j]);
    assert(all[j] == of.by[j]);
    let now = flat(rows, opened_row(p));
    assert forall|k: Seq<Text>| k.len() == all.len() implies #[trigger] members(
        rows,
        cells_of(s, cols, all),
        k,
        false,
    ).len() == members(now, cells_of(s, to, all), k, false).len() by {
        lemma_opened_members(s, cols, to, all, j, rows, k);
    }
    assert forall|g: Seq<Text>| g.len() == of.by.len() implies #[trigger] rows_with(
        rows,
        cells_of(s, cols, all),
        g,
    ) == rows_with(now, cells_of(s, to, all), g) by {
        let keep = |r: Record| is_valued(cells_of(s, cols, all)(r));
        let there = rows.filter(keep);
        lemma_rows_with_by(s, cols, of, rows, g);
        lemma_rows_with_by(s, to, of, now, g);
        lemma_valued_opened(s, cols, to, all, j, rows);
        assert forall|i: int| 0 <= i < there.len() implies is_plain_row(#[trigger] there[i]) by {
            super::counted_rows::lemma_filtered_in(rows, keep, i);
            let w = choose|w: int| 0 <= w < rows.len() && rows[w] == there[i];
        }
        assert(of.by.no_duplicates()) by {
            assert forall|x: int, y: int|
                0 <= x < of.by.len() && 0 <= y < of.by.len() && x != y implies of.by[x]
                != of.by[y] by {
                assert(all[x] == of.by[x] && all[y] == of.by[y]);
            }
        }
        lemma_opened_members(s, cols, to, of.by, j, there, g);
    }
}

/// The rows once some are opened are plain ones.
proof fn lemma_plain_all(cols: Layout, by: Seq<Text>, rows: Seq<Record>, n: nat)
    requires
        forall|i: int| 0 <= i < rows.len() ==> is_plain_row(#[trigger] rows[i]),
    ensures
        forall|i: int|
            0 <= i < open_all(cols, by, rows, n).len() ==> is_plain_row(
                #[trigger] open_all(cols, by, rows, n)[i],
            ),
    decreases n,
{
    hide(is_plain_row);
    hide(flat);
    if n > 0 {
        lemma_plain_all(cols, by, rows, (n - 1) as nat);
        let before = open_all(cols, by, rows, (n - 1) as nat);
        if known_of(cols, by[n - 1]).list {
            lemma_plain_opened(before, column_of(by[n - 1]));
        }
    }
}

/// Opening the fields of `by` counts the same.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_counts(
    s: Searched,
    cols: Layout,
    of: Ranked,
    rows: Seq<Record>,
    n: nat,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        (of.by + of.fields).no_duplicates(),
        are_openable(cols, of.by),
        n <= of.by.len(),
        forall|i: int| 0 <= i < rows.len() ==> is_plain_row(#[trigger] rows[i]),
    ensures
        same_counts(
            s,
            of,
            Flow { rows, cols },
            Flow { rows: open_all(cols, of.by, rows, n), cols: open_cols(cols, of.by, n) },
        ),
    decreases n,
{
    hide(is_plain_row);
    hide(opened_row);
    hide(cells_of);
    hide(rows_with);
    hide(members);
    hide(known_of);
    hide(place_of);
    hide(set_layout);
    hide(flat);
    let all = of.by + of.fields;
    assert(of.by.no_duplicates()) by {
        assert forall|x: int, y: int|
            0 <= x < of.by.len() && 0 <= y < of.by.len() && x != y implies of.by[x] != of.by[y] by {
            assert(all[x] == of.by[x] && all[y] == of.by[y]);
        }
    }
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_counts(s, cols, of, rows, m);
        let (before, was) = (open_all(cols, of.by, rows, m), open_cols(cols, of.by, m));
        let name = of.by[n - 1];
        if known_of(cols, name).list {
            lemma_open_cols(cols, of.by, m);
            assert(!of.by.take(m as int).contains(name)) by {
                if of.by.take(m as int).contains(name) {
                    let i = choose|i: int| 0 <= i < m && of.by.take(m as int)[i] == name;
                    assert(of.by[i] == of.by[n - 1]);
                }
            }
            assert(known_of(was, name) == known_of(cols, name));
            assert(was.elements == cols.elements);
            lemma_shape_set(was, name);
            lemma_plain_all(cols, of.by, rows, m);
            let to = open_cols(cols, of.by, n);
            lemma_opened_counts(s, was, to, of, n - 1, before);
        }
    }
}

/// So it does of the same rows in another order.
#[verifier::spinoff_prover]
proof fn lemma_bag_counts(s: Searched, cols: Layout, of: Ranked, a: Seq<Record>, b: Seq<Record>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        same_counts(s, of, Flow { rows: a, cols }, Flow { rows: b, cols }),
{
    hide(members);
    hide(cells_of);
    hide(is_valued);
    hide(rows_with);
    let all = of.by + of.fields;
    assert forall|k: Seq<Text>| k.len() == all.len() implies #[trigger] members(
        a,
        cells_of(s, cols, all),
        k,
        false,
    ).len() == members(b, cells_of(s, cols, all), k, false).len() by {
        lemma_members_bag(a, b, cells_of(s, cols, all), k);
        lemma_same_len(
            members(a, cells_of(s, cols, all), k, false),
            members(b, cells_of(s, cols, all), k, false),
        );
    }
    assert forall|g: Seq<Text>| g.len() == of.by.len() implies #[trigger] rows_with(
        a,
        cells_of(s, cols, all),
        g,
    ) == rows_with(b, cells_of(s, cols, all), g) by {
        let keep = |r: Record| is_valued(cells_of(s, cols, all)(r));
        lemma_rows_with_by(s, cols, of, a, g);
        lemma_rows_with_by(s, cols, of, b, g);
        lemma_filter_bag(a, b, keep);
        let (x, y) = (a.filter(keep), b.filter(keep));
        lemma_members_bag(x, y, cells_of(s, cols, of.by), g);
        lemma_same_len(
            members(x, cells_of(s, cols, of.by), g, false),
            members(y, cells_of(s, cols, of.by), g, false),
        );
    }
}

/// Lists of the same rows are as long.
proof fn lemma_same_len<A>(a: Seq<A>, b: Seq<A>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        a.len() == b.len(),
{
    a.to_multiset_ensures();
    b.to_multiset_ensures();
}

/// What a filter keeps of the same rows are the same.
proof fn lemma_filter_bag<A>(a: Seq<A>, b: Seq<A>, keep: spec_fn(A) -> bool)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        a.filter(keep).to_multiset() == b.filter(keep).to_multiset(),
{
    let q = |x: A|
        if keep(x) {
            seq![x]
        } else {
            Seq::<A>::empty()
        };
    lemma_filter_flat(a, keep, q);
    lemma_filter_flat(b, keep, q);
    lemma_flat_bag(a, b, q);
}

/// A filter as rows one after another.
proof fn lemma_filter_flat<A>(a: Seq<A>, keep: spec_fn(A) -> bool, q: spec_fn(A) -> Seq<A>)
    requires
        forall|x: A| #[trigger]
            q(x) == if keep(x) {
                seq![x]
            } else {
                Seq::<A>::empty()
            },
    ensures
        a.filter(keep) == flat(a, q),
    decreases a.len(),
{
    reveal(Seq::filter);
    if a.len() > 0 {
        lemma_filter_flat(a.drop_last(), keep, q);
        let (f, x) = (a.drop_last().filter(keep), a.last());
        if keep(x) {
            assert(f.push(x) =~= f + seq![x]);
        } else {
            assert(f =~= f + Seq::<A>::empty());
        }
    } else {
        assert(a.filter(keep) =~= Seq::empty());
    }
}

// ---- What is said of the table
/// What `top` gives of a table that counts the same is what it gives of the table.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_ranking_back(
    s: Searched,
    a: Flow,
    b: Flow,
    of: Ranked,
    rare: bool,
    after: Flow,
)
    requires
        same_counts(s, of, a, b),
        same_shape(a.cols, b.cols),
        ranking(s, b, of, rare, after),
    ensures
        ranking(s, a, of, rare, after),
{
    hide(cells_of);
    hide(members);
    hide(rows_with);
    hide(known_of);
    hide(place_of);
    hide(super::meaning::stages::statistics::honest);
    hide(super::meaning::stages::statistics::only_has);
    hide(super::meaning::stages::statistics::has_keys);
    hide(super::meaning::stages::statistics::is_number);
    hide(super::meaning::stages::statistics::share_of);
    hide(super::meaning::stages::statistics::rank_order);
    hide(super::meaning::stages::statistics::groups_order);
    let by = of.by + of.fields;
    let others = super::meaning::stages::statistics::ranked_names(of);
    let (x, y) = (cells_of(s, a.cols, by), cells_of(s, b.cols, by));
    assert(groups_layout(a.cols, by, others, after)) by {
        assert forall|i: int| 0 <= i < by.len() implies known_of(a.cols, #[trigger] by[i]).kind
            == known_of(b.cols, by[i]).kind && known_of(a.cols, by[i]).evaluated == known_of(
            b.cols,
            by[i],
        ).evaluated by {
            assert(known_of(b.cols, by[i]).kind == known_of(a.cols, by[i]).kind);
            assert(known_of(b.cols, by[i]).evaluated == known_of(a.cols, by[i]).evaluated);
        }
        assert(groups_layout(b.cols, by, others, after));
    }
    let ks = choose|ks: Seq<Seq<Text>>| #[trigger]
        ranks(b.rows, y, of, rare, ks) && ks.len() == after.rows.len() && forall|i: int|
            0 <= i < ks.len() ==> {
                let (k, row) = (#[trigger] ks[i], after.rows[i]);
                let count = members(b.rows, y, k, false).len();
                &&& super::meaning::stages::statistics::only_has(after.cols, row, by + others)
                &&& super::meaning::stages::statistics::has_keys(after.cols, by, k, row)
                &&& of.has_count ==> super::meaning::stages::statistics::is_number(
                    at(row, place_of(after.cols, of.count)),
                    (count as int, 1),
                )
                &&& of.has_percent ==> super::meaning::stages::statistics::is_number(
                    at(row, place_of(after.cols, of.percent)),
                    super::meaning::stages::statistics::share_of(
                        count,
                        rows_with(b.rows, y, k.take(of.by.len() as int)),
                    ),
                )
            };
    assert forall|i: int| 0 <= i < ks.len() implies (#[trigger] ks[i]).len() == by.len() by {
        assert(ranks(b.rows, y, of, rare, ks));
    }
    assert(ranks(a.rows, x, of, rare, ks)) by {
        lemma_ranks_back(x, y, a.rows, b.rows, of, rare, ks);
    }
    assert forall|i: int| 0 <= i < ks.len() implies {
        let (k, row) = (#[trigger] ks[i], after.rows[i]);
        let count = members(a.rows, x, k, false).len();
        &&& super::meaning::stages::statistics::only_has(after.cols, row, by + others)
        &&& super::meaning::stages::statistics::has_keys(after.cols, by, k, row)
        &&& of.has_count ==> super::meaning::stages::statistics::is_number(
            at(row, place_of(after.cols, of.count)),
            (count as int, 1),
        )
        &&& of.has_percent ==> super::meaning::stages::statistics::is_number(
            at(row, place_of(after.cols, of.percent)),
            super::meaning::stages::statistics::share_of(
                count,
                rows_with(a.rows, x, k.take(of.by.len() as int)),
            ),
        )
    } by {
        let k = ks[i];
        assert(k.len() == by.len());
        assert(members(a.rows, x, k, false).len() == members(b.rows, y, k, false).len());
        let g = k.take(of.by.len() as int);
        assert(g.len() == of.by.len());
        assert(rows_with(a.rows, x, g) == rows_with(b.rows, y, g));
    }
}

/// The same keys are those of both.
#[verifier::spinoff_prover]
proof fn lemma_ranks_back(
    x: spec_fn(Record) -> Seq<Value>,
    y: spec_fn(Record) -> Seq<Value>,
    a: Seq<Record>,
    b: Seq<Record>,
    of: Ranked,
    rare: bool,
    ks: Seq<Seq<Text>>,
)
    requires
        forall|k: Seq<Text>|
            k.len() == of.by.len() + of.fields.len() ==> #[trigger] members(a, x, k, false).len()
                == members(b, y, k, false).len(),
        ranks(b, y, of, rare, ks),
    ensures
        ranks(a, x, of, rare, ks),
{
    hide(members);
    hide(super::meaning::stages::statistics::rank_order);
    hide(super::meaning::stages::statistics::groups_order);
    hide(super::meaning::stages::statistics::with_same);
    let n = of.by.len() as int;
    let len = n + of.fields.len();
    assert forall|i: int| 0 <= i < ks.len() implies (#[trigger] ks[i]).len() == len && members(
        a,
        x,
        ks[i],
        false,
    ).len() == members(b, y, ks[i], false).len() by {}
    assert forall|i: int| 0 <= i < ks.len() implies (#[trigger] ks[i]).len() == len && members(
        a,
        x,
        ks[i],
        false,
    ).len() > 0 by {
        assert(ks[i].len() == len);
    }
    assert forall|i: int, j: int| 0 <= i < j < ks.len() implies opentide_semantics::value::then(
        super::meaning::stages::statistics::groups_order(
            (#[trigger] ks[i]).take(n),
            (#[trigger] ks[j]).take(n),
            false,
        ),
        super::meaning::stages::statistics::rank_order(
            (members(a, x, ks[i], false).len(), ks[i].skip(n)),
            (members(a, x, ks[j], false).len(), ks[j].skip(n)),
            rare,
        ),
    ) is Before by {
        assert(members(a, x, ks[i], false).len() == members(b, y, ks[i], false).len());
        assert(members(a, x, ks[j], false).len() == members(b, y, ks[j], false).len());
    }
    assert forall|k: Seq<Text>|
        k.len() == len && members(a, x, k, false).len() > 0 && !(#[trigger] ks.contains(
            k,
        )) implies {
        &&& of.most > 0 && super::meaning::stages::statistics::with_same(ks, n, k).len() == of.most
        &&& forall|i: int|
            0 <= i < ks.len() && (#[trigger] ks[i]).take(n) == k.take(n)
                ==> super::meaning::stages::statistics::rank_order(
                (members(a, x, ks[i], false).len(), ks[i].skip(n)),
                (members(a, x, k, false).len(), k.skip(n)),
                rare,
            ) is Before
    } by {
        assert(members(a, x, k, false).len() == members(b, y, k, false).len());
        assert forall|i: int|
            0 <= i < ks.len() && (#[trigger] ks[i]).take(n) == k.take(
                n,
            ) implies super::meaning::stages::statistics::rank_order(
            (members(a, x, ks[i], false).len(), ks[i].skip(n)),
            (members(a, x, k, false).len(), k.skip(n)),
            rare,
        ) is Before by {
            assert(members(a, x, ks[i], false).len() == members(b, y, ks[i], false).len());
        }
    }
}

/// The tables with some fields opened, of those that are allowed.
pub(in crate::spl) open spec fn opened_may(
    whole: Whole,
    cols: Layout,
    by: Seq<Text>,
    n: nat,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        exists|was: Flow| #[trigger]
            may(g, was) && was.cols == cols && rows_in(g, whole, was) && f.cols == open_cols(
                cols,
                by,
                n,
            ) && f.rows.to_multiset() == open_all(cols, by, was.rows, n).to_multiset()
}

/// A table that is so has its rows counted as one before it.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_opened_from(
    g: Ground,
    whole: Whole,
    cols: Layout,
    of: Ranked,
    may: spec_fn(Ground, Flow) -> bool,
    f: Flow,
) -> (was: Flow)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        (of.by + of.fields).no_duplicates(),
        are_openable(cols, of.by),
        opened_may(whole, cols, of.by, of.by.len(), may)(g, f),
    ensures
        may(g, was) && was.cols == cols && rows_in(g, whole, was),
        same_counts(asks_of(g, whole), of, was, f),
        same_shape(cols, f.cols),
        f.rows.len() == open_all(cols, of.by, was.rows, of.by.len()).len(),
        forall|i: int| 0 <= i < of.by.len() ==> !(known_of(f.cols, #[trigger] of.by[i])).list,
{
    hide(is_row);
    hide(cells_of);
    hide(rows_with);
    hide(members);
    hide(known_of);
    hide(set_layout);
    hide(place_of);
    hide(open_all);
    hide(open_cols);
    let n = of.by.len();
    let was = choose|was: Flow| #[trigger]
        may(g, was) && was.cols == cols && rows_in(g, whole, was) && f.cols == open_cols(
            cols,
            of.by,
            n,
        ) && f.rows.to_multiset() == open_all(cols, of.by, was.rows, n).to_multiset();
    let s = asks_of(g, whole);
    assert forall|i: int| 0 <= i < was.rows.len() implies is_plain_row(#[trigger] was.rows[i]) by {
        assert(is_row(g, whole, was.cols, was.rows[i]));
        reveal(is_row);
    }
    let all = of.by + of.fields;
    assert(of.by.no_duplicates()) by {
        assert forall|x: int, y: int|
            0 <= x < of.by.len() && 0 <= y < of.by.len() && x != y implies of.by[x] != of.by[y] by {
            assert(all[x] == of.by[x] && all[y] == of.by[y]);
        }
    }
    lemma_open_cols(cols, of.by, n);
    lemma_counts(s, cols, of, was.rows, n);
    let opened = open_all(cols, of.by, was.rows, n);
    lemma_bag_counts(s, f.cols, of, opened, f.rows);
    lemma_same_len(opened, f.rows);
    was
}

// ---- The node
/// The members of the node that opens a field.
spec fn opener(input: formal::Json, p: (String, String)) -> Seq<(Text, formal::Json)> {
    seq![
        ("input"@, input),
        ("columns"@, each_two(seq![p])),
        ("missing"@, DropKeep::Drop.formal()),
        ("empty"@, DropKeep::Drop.formal()),
        ("maps"@, Maps::One.formal()),
    ]
}

/// What such a node is read as.
#[verifier::spinoff_prover]
proof fn lemma_reads_opener(
    j: formal::Json,
    input: formal::Json,
    of: (String, String),
    p: means::Plan,
)
    requires
        is_node(j, "expand"@, opener(input, of)),
        says_plan(j, p),
    ensures
        p matches means::Plan::Expand { input: q, columns, index, missing, empty, maps } && {
            &&& says_plan(input, *q)
            &&& columns == seq![(of.0@, of.1@)]
            &&& index is None
            &&& missing == means::Choice::Set(DropKeep::Drop)
            &&& empty == means::Choice::Set(DropKeep::Drop)
            &&& maps == means::Choice::Set(Maps::One)
        },
{
    letters!["node" "input" "columns" "index" "missing" "empty" "maps" "expand"];
    let members = opener(input, of);
    let all = seq![("node"@, formal::Json::Str("expand"@))] + members;
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_there(all, 4);
    lemma_there(all, 5);
    lemma_absent(all);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "input"@) == member(all, "input"@));
    assert(get(j, "columns"@) == member(all, "columns"@));
    assert(get(j, "index"@) == member(all, "index"@));
    assert(get(j, "missing"@) == member(all, "missing"@));
    assert(get(j, "empty"@) == member(all, "empty"@));
    assert(get(j, "maps"@) == member(all, "maps"@));
    lemma_expand_says(j, p);
    lemma_set(DropKeep::Drop, p->Expand_missing);
    lemma_set(DropKeep::Drop, p->Expand_empty);
    lemma_set(Maps::One, p->Expand_maps);
    crate::made::nodes::lemma_two_names(seq![of]);
    assert(seq![of].map_values(|n: (String, String)| (n.0@, n.1@)) =~= seq![(of.0@, of.1@)]);
}

/// What the node is told.
spec fn opening(p: Text) -> Opening {
    Opening {
        columns: seq![(p, p)],
        index: None,
        missing: DropKeep::Drop,
        empty: DropKeep::Drop,
        maps: Maps::One,
        most: None,
    }
}

/// The node makes of one row the rows that are said.
#[verifier::spinoff_prover]
proof fn lemma_node_row(t: opentide_semantics::env::Tuple, p: Text)
    requires
        is_plain_row(t.row),
        opens_at(t.row, p),
    ensures
        rows_of(t, opening(p)).map_values(|u: opentide_semantics::env::Tuple| u.row) == opened_row(
            p,
        )(t.row),
{
    let o = opening(p);
    let v = cell(t.row, p);
    lemma_values_at(t.row, p);
    lemma_reads_itself(t.row, p);
    assert(o.columns[0] == (p, p));
    assert(crate::told::expanded::cell(t, p) == v);
    let list = crate::told::expanded::elements(v, Maps::One);
    let lists = lists_of(t, o);
    assert(lists =~= seq![list]);
    lemma_longest(lists);
    lemma_count(t, o);
    let w = at(t.row, p);
    let want = opened_row(p)(t.row);
    assert(!(v is Map)) by {
        if v is Map {
            assert(listed(w)[0] == w);
        }
    }
    if w is Missing {
        assert(list.len() == 0);
        assert(count(t, o) == 0);
    } else {
        assert(list == listed(w));
    }
    let got = rows_of(t, o).map_values(|u: opentide_semantics::env::Tuple| u.row);
    assert(got.len() == want.len());
    assert forall|i: int| 0 <= i < got.len() implies got[i] == want[i] by {
        let x = listed(w)[i];
        lemma_element(t.row, p, i);
        let placed = crate::told::expanded::set_at(t, o, i);
        assert(placed =~= seq![(p, x)]);
        assert(placed.drop_last() =~= Seq::<(Text, Value)>::empty());
        reveal_with_fuel(opentide_semantics::value::over, 3);
        assert(opentide_semantics::value::over(t.row, placed) == with(t.row, p, x));
        assert(row_at(t, o, i).row == with(t.row, p, x));
    }
    assert(got =~= want);
}

/// The nodes make of the rows those that are said.
#[verifier::spinoff_prover]
proof fn lemma_node_rows(rows: Tuples, p: Text)
    requires
        forall|i: int|
            0 <= i < rows.len() ==> is_plain_row((#[trigger] rows[i]).row) && opens_at(
                rows[i].row,
                p,
            ),
    ensures
        rows_in_turn(spread(rows, opening(p))) == flat(rows_in_turn(rows), opened_row(p)),
    decreases rows.len(),
{
    hide(is_plain_row);
    hide(opens_at);
    hide(rows_of);
    hide(opened_row);
    hide(opening);
    let o = opening(p);
    let make = |t: opentide_semantics::env::Tuple| rows_of(t, o);
    let q = opened_row(p);
    if rows.len() == 0 {
        assert(rows.map_values(make) =~= Seq::empty());
        assert(rows.map_values(make).flatten() =~= Seq::empty());
        assert(rows_in_turn(rows) =~= Seq::empty());
        assert(rows_in_turn(spread(rows, o)) =~= flat(rows_in_turn(rows), q));
    } else {
        let front = rows.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies is_plain_row((#[trigger] front[i]).row)
            && opens_at(front[i].row, p) by {
            assert(front[i] == rows[i]);
        }
        lemma_node_rows(front, p);
        let t = rows.last();
        assert(t == rows[rows.len() - 1]);
        assert(rows.map_values(make) =~= front.map_values(make).push(rows_of(t, o)));
        front.map_values(make).lemma_flatten_push(rows_of(t, o));
        assert(spread(rows, o) == spread(front, o) + rows_of(t, o));
        lemma_node_row(t, p);
        let turn = rows_in_turn(rows);
        assert(turn.drop_last() =~= rows_in_turn(front));
        assert(turn.last() == t.row);
        assert(rows_in_turn(spread(front, o) + rows_of(t, o)) =~= rows_in_turn(spread(front, o))
            + rows_of(t, o).map_values(|u: opentide_semantics::env::Tuple| u.row));
    }
}

/// The opened rows of a row are rows of the table's columns once the field is opened.
#[verifier::spinoff_prover]
proof fn lemma_row_opened(g: Ground, whole: Whole, cols: Layout, name: Text, row: Record)
    requires
        is_row(g, whole, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        known_of(cols, name).list,
        name != "_time"@ && name != "_indextime"@,
    ensures
        forall|i: int|
            0 <= i < opened_row(column_of(name))(row).len() ==> is_row(
                g,
                whole,
                set_layout(cols, name, one_value(known_of(cols, name))),
                #[trigger] opened_row(column_of(name))(row)[i],
            ),
{
    hide(is_row);
    hide(known_of);
    hide(set_layout);
    hide(place_of);
    let p = column_of(name);
    let c = one_value(known_of(cols, name));
    let out = opened_row(p)(row);
    assert(is_plain_row(row)) by {
        reveal(is_row);
    }
    assert(place_of(cols, name) == p) by {
        lemma_shape_set(cols, name);
    }
    assert forall|i: int| 0 <= i < out.len() implies is_row(
        g,
        whole,
        set_layout(cols, name, c),
        #[trigger] out[i],
    ) by {
        lemma_known_held(g, whole, cols, row, name);
        lemma_values_at(row, p);
        let x = listed(at(row, p))[i];
        lemma_element(row, p, i);
        lemma_element_held(known_of(cols, name), at(row, p), i);
        lemma_set_row(g, whole, cols, row, name, c, x);
        assert(out[i] == with(row, p, x));
    }
}

/// A column of one value holds each value that the column of lists holds.
#[verifier::spinoff_prover]
proof fn lemma_element_held(was: Column, v: Value, i: int)
    requires
        super::pins::is_held(was, v),
        !(v is Missing),
        0 <= i < listed(v).len(),
        !(listed(v)[i] is List) && !(listed(v)[i] is Missing),
        is_flat(listed(v)[i]),
    ensures
        super::pins::is_held(one_value(was), one(listed(v)[i])),
{
    let x = listed(v)[i];
    assert(listed(x) =~= seq![x]);
    assert(one(x) == x);
    assert(super::meaning::can_hold(one_value(was), x)) by {
        assert(super::meaning::can_hold(was, v));
    }
    assert(super::expression::as_splunk_holds(x)) by {
        assert(super::expression::as_splunk_holds(v));
    }
}

/// The same of each row of a table.
proof fn lemma_rows_opened(g: Ground, whole: Whole, cols: Layout, name: Text, rows: Seq<Record>)
    requires
        forall|i: int| 0 <= i < rows.len() ==> is_row(g, whole, cols, #[trigger] rows[i]),
        cols.elements == Map::<Text, Text>::empty(),
        known_of(cols, name).list,
        name != "_time"@ && name != "_indextime"@,
    ensures
        forall|i: int|
            0 <= i < flat(rows, opened_row(column_of(name))).len() ==> is_row(
                g,
                whole,
                set_layout(cols, name, one_value(known_of(cols, name))),
                #[trigger] flat(rows, opened_row(column_of(name)))[i],
            ),
    decreases rows.len(),
{
    hide(is_row);
    hide(known_of);
    hide(set_layout);
    hide(opened_row);
    if rows.len() > 0 {
        let front = rows.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies is_row(
            g,
            whole,
            cols,
            #[trigger] front[i],
        ) by {
            assert(front[i] == rows[i]);
        }
        lemma_rows_opened(g, whole, cols, name, front);
        let row = rows.last();
        assert(row == rows[rows.len() - 1]);
        lemma_row_opened(g, whole, cols, name, row);
        let q = opened_row(column_of(name));
        let (a, b, all) = (flat(front, q), q(row), flat(rows, q));
        assert(all == a + b);
        assert forall|i: int| 0 <= i < all.len() implies is_row(
            g,
            whole,
            set_layout(cols, name, one_value(known_of(cols, name))),
            #[trigger] all[i],
        ) by {
            if i < a.len() {
                assert(all[i] == a[i]);
            } else {
                assert(all[i] == b[i - a.len()]);
            }
        }
    }
}

/// The tables with one field opened, of those that are allowed.
spec fn step_may(
    whole: Whole,
    cols: Layout,
    name: Text,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        exists|was: Flow| #[trigger]
            may(g, was) && was.cols == cols && rows_in(g, whole, was) && f.cols == set_layout(
                cols,
                name,
                one_value(known_of(cols, name)),
            ) && f.rows.to_multiset() == flat(was.rows, opened_row(column_of(name))).to_multiset()
}

/// What the node gives of a table that is allowed.
#[verifier::spinoff_prover]
proof fn lemma_step_rows(
    g: Ground,
    whole: Whole,
    cols: Layout,
    name: Text,
    may: spec_fn(Ground, Flow) -> bool,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    rows: Tuples,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        known_of(cols, name).list,
        name != "_time"@ && name != "_indextime"@,
        flowing(g, whole, cols, Running::Unknown, values, may, rows),
        forall|g: Ground, f: Flow, i: int|
            #![trigger may(g, f), f.rows[i]]
            may(g, f) && f.cols == cols && 0 <= i < f.rows.len() ==> opens_at(
                f.rows[i],
                column_of(name),
            ),
    ensures
        flowing(
            g,
            whole,
            set_layout(cols, name, one_value(known_of(cols, name))),
            Running::Unknown,
            values,
            step_may(whole, cols, name, may),
            spread(rows, opening(column_of(name))),
        ),
{
    hide(is_row);
    hide(known_of);
    hide(set_layout);
    hide(opened_row);
    hide(opens_at);
    hide(opening);
    hide(spread);
    let p = column_of(name);
    let to = set_layout(cols, name, one_value(known_of(cols, name)));
    let found = lemma_a_flow(g, whole, cols, Running::Unknown, values, may, rows);
    let was = flow_in(cols, rows, found);
    let turn = rows_in_turn(rows);
    assert(rows_in(g, whole, was)) by {
        assert forall|i: int| 0 <= i < was.rows.len() implies is_row(
            g,
            whole,
            cols,
            #[trigger] was.rows[i],
        ) by {
            assert(was.rows[i] == rows[found[i]].row);
            assert(0 <= found[i] < rows.len());
        }
    }
    assert forall|i: int| 0 <= i < rows.len() implies is_plain_row((#[trigger] rows[i]).row)
        && opens_at(rows[i].row, p) by {
        assert(is_row(g, whole, cols, rows[i].row));
        assert(is_plain_row(rows[i].row)) by {
            reveal(is_row);
        }
        lemma_arranged_bag(rows, found);
        assert(turn[i] == rows[i].row);
        lemma_in_bag(turn, was.rows, i);
        let w = choose|w: int| 0 <= w < was.rows.len() && was.rows[w] == turn[i];
        assert(may(g, was) && was.rows[w] == rows[i].row);
    }
    let out = spread(rows, opening(p));
    lemma_node_rows(rows, p);
    assert(rows_in_turn(out) == flat(turn, opened_row(p)));
    assert forall|i: int| 0 <= i < turn.len() implies is_row(
        g,
        whole,
        cols,
        #[trigger] turn[i],
    ) by {
        assert(turn[i] == rows[i].row);
    }
    lemma_rows_opened(g, whole, cols, name, turn);
    assert forall|i: int| 0 <= i < out.len() implies is_row(
        g,
        whole,
        to,
        (#[trigger] out[i]).row,
    ) by {
        assert(rows_in_turn(out)[i] == out[i].row);
    }
    let same = Seq::new(out.len(), |i: int| i);
    assert(is_order(same, out.len()));
    assert(may_run(g, Running::Unknown, values, out, same));
    let now = flow_in(to, out, same);
    assert(now.rows =~= rows_in_turn(out));
    lemma_arranged_bag(rows, found);
    lemma_flat_bag(was.rows, turn, opened_row(p));
    assert(step_may(whole, cols, name, may)(g, now)) by {
        assert(may(g, was));
    }
}

/// What is among some rows is among them in another order.
proof fn lemma_in_bag<A>(a: Seq<A>, b: Seq<A>, i: int)
    requires
        a.to_multiset() == b.to_multiset(),
        0 <= i < a.len(),
    ensures
        b.contains(a[i]),
{
    a.to_multiset_ensures();
    b.to_multiset_ensures();
    assert(a.contains(a[i]));
    assert(a.to_multiset().count(a[i]) > 0);
    assert(b.to_multiset().count(a[i]) > 0);
}

/// The table of the node is that of a table that is allowed with the field opened.
#[verifier::spinoff_prover]
proof fn lemma_step_flow(
    me: Lowering,
    from: Table,
    to: Table,
    name: Text,
    pair: (String, String),
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        from.order is Unknown,
        to.order is Unknown,
        known_of(cols_of(from), name).list,
        name != "_time"@ && name != "_indextime"@,
        cols_of(to) == set_layout(cols_of(from), name, one_value(known_of(cols_of(from), name))),
        pair.0@ == column_of(name) && pair.1@ == column_of(name),
        is_node(to.plan.formal(), "expand"@, opener(from.plan.formal(), pair)),
        forall|g: Ground, f: Flow, i: int|
            #![trigger may(g, f), f.rows[i]]
            may(g, f) && f.cols == cols_of(from) && 0 <= i < f.rows.len() ==> opens_at(
                f.rows[i],
                column_of(name),
            ),
    ensures
        flows(me, to, step_may(me.whole(), cols_of(from), name, may)),
{
    hide(is_row);
    hide(cols_of);
    hide(known_of);
    hide(set_layout);
    hide(opening);
    hide(spread);
    hide(step_may);
    reveal(flows);
    let (whole, cols, p) = (me.whole(), cols_of(from), column_of(name));
    assert(cols.elements == Map::<Text, Text>::empty()) by {
        reveal(cols_of);
    }
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(names(me), from.order, values) && table_of(
            from.plan.formal(),
            names(me),
            as_told(whole, cols, from.order, values, may),
        );
    let told = as_told(whole, cols, from.order, values, may);
    let next = as_told(whole, cols_of(to), to.order, values, step_may(whole, cols, name, may));
    assert(table_of(to.plan.formal(), names(me), next)) by {
        reveal(table_of);
        assert forall|w: World, plan: means::Plan, here: Scope|
            has_plans(w, names(me)) && #[trigger] says_plan(to.plan.formal(), plan) implies (
        #[trigger] table(w, plan, here) matches Ok(rows) && next(ground(w), rows)) by {
            lemma_reads_opener(to.plan.formal(), from.plan.formal(), pair, plan);
            let under = *plan->Expand_input;
            lemma_table_of(w, from.plan.formal(), under, here.part(0), names(me), told);
            let rows = table(w, under, here.part(0))->Ok_0;
            lemma_expand_tells(w, plan, here, rows);
            reveal(opening);
            assert(table(w, plan, here) == Ok::<Tuples, opentide_semantics::env::Stop>(
                spread(rows, opening(p)),
            ));
            lemma_step_rows(ground(w), whole, cols, name, may, values, rows);
        }
    }
    assert(order_known(names(me), to.order, values));
}

// ---- The fields opened, one after another
/// Opened rows open as the rows did.
#[verifier::spinoff_prover]
proof fn lemma_all_open(cols: Layout, by: Seq<Text>, rows: Seq<Record>, n: nat)
    requires
        n <= by.len(),
        all_open(cols, by, rows),
        forall|i: int| 0 <= i < rows.len() ==> is_plain_row(#[trigger] rows[i]),
    ensures
        all_open(cols, by, open_all(cols, by, rows, n)),
    decreases n,
{
    hide(is_plain_row);
    hide(opens_row);
    hide(known_of);
    hide(flat);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_all_open(cols, by, rows, m);
        lemma_plain_all(cols, by, rows, m);
        if known_of(cols, by[n - 1]).list {
            lemma_open_once(cols, by, open_all(cols, by, rows, m), column_of(by[n - 1]));
        }
    }
}

/// One field opened.
#[verifier::spinoff_prover]
proof fn lemma_open_once(cols: Layout, by: Seq<Text>, rows: Seq<Record>, p: Text)
    requires
        all_open(cols, by, rows),
        forall|i: int| 0 <= i < rows.len() ==> is_plain_row(#[trigger] rows[i]),
    ensures
        all_open(cols, by, flat(rows, opened_row(p))),
    decreases rows.len(),
{
    hide(is_plain_row);
    hide(opens_row);
    hide(opened_row);
    if rows.len() > 0 {
        let front = rows.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies is_plain_row(#[trigger] front[i]) by {
            assert(front[i] == rows[i]);
        }
        assert forall|i: int| 0 <= i < front.len() implies opens_row(
            cols,
            by,
            #[trigger] front[i],
        ) by {
            assert(front[i] == rows[i]);
        }
        lemma_open_once(cols, by, front, p);
        let row = rows.last();
        assert(row == rows[rows.len() - 1]);
        lemma_children_open(cols, by, row, p);
        let (a, b, all) = (
            flat(front, opened_row(p)),
            opened_row(p)(row),
            flat(rows, opened_row(p)),
        );
        assert(all == a + b);
        assert forall|i: int| 0 <= i < all.len() implies opens_row(cols, by, #[trigger] all[i]) by {
            if i < a.len() {
                assert(all[i] == a[i]);
            } else {
                assert(all[i] == b[i - a.len()]);
            }
        }
    }
}

/// The rows of one row open as it did.
#[verifier::spinoff_prover]
proof fn lemma_children_open(cols: Layout, by: Seq<Text>, row: Record, p: Text)
    requires
        is_plain_row(row),
        opens_row(cols, by, row),
    ensures
        forall|i: int|
            0 <= i < opened_row(p)(row).len() ==> opens_row(
                cols,
                by,
                #[trigger] opened_row(p)(row)[i],
            ),
{
    hide(is_plain_row);
    hide(known_of);
    let out = opened_row(p)(row);
    assert forall|i: int| 0 <= i < out.len() implies opens_row(cols, by, #[trigger] out[i]) by {
        let x = listed(at(row, p))[i];
        lemma_element(row, p, i);
        lemma_written(row, p, x);
        let now = with(row, p, x);
        assert(out[i] == now);
        assert forall|t: int|
            0 <= t < by.len() && known_of(cols, #[trigger] by[t]).list implies opens_at(
            now,
            column_of(by[t]),
        ) by {
            let q = column_of(by[t]);
            lemma_reads_itself(now, q);
            lemma_reads_itself(row, q);
            if q == p {
                assert(cell(now, q) == x);
                super::cells::lemma_one_twice(x);
            } else {
                assert(cell(now, q) == cell(row, q));
                assert(opens_at(row, q));
            }
        }
    }
}

/// One step of opening: the tables with the first `i` fields opened, with the next.
#[verifier::spinoff_prover]
proof fn lemma_next(
    me: Lowering,
    from: Table,
    to: Table,
    cols: Layout,
    by: Seq<Text>,
    i: nat,
    pair: (String, String),
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, opened_may(me.whole(), cols, by, i, may)),
        from.order is Unknown,
        to.order is Unknown,
        cols.elements == Map::<Text, Text>::empty(),
        by.no_duplicates(),
        are_openable(cols, by),
        opens_tables(cols, by, may),
        i < by.len(),
        known_of(cols, by[i as int]).list,
        cols_of(from) == open_cols(cols, by, i),
        cols_of(to) == open_cols(cols, by, i + 1),
        pair.0@ == column_of(by[i as int]) && pair.1@ == column_of(by[i as int]),
        is_node(to.plan.formal(), "expand"@, opener(from.plan.formal(), pair)),
    ensures
        flows(me, to, opened_may(me.whole(), cols, by, i + 1, may)),
{
    hide(is_row);
    hide(cols_of);
    hide(known_of);
    hide(set_layout);
    hide(open_all);
    hide(open_cols);
    hide(opened_row);
    hide(opens_at);
    hide(is_plain_row);
    let (whole, name) = (me.whole(), by[i as int]);
    let was = opened_may(whole, cols, by, i, may);
    let mid = cols_of(from);
    assert(!by.take(i as int).contains(name)) by {
        if by.take(i as int).contains(name) {
            let w = choose|w: int| 0 <= w < i && by.take(i as int)[w] == name;
            assert(by[w] == by[i as int]);
        }
    }
    lemma_open_cols(cols, by, i);
    assert(known_of(mid, name) == known_of(cols, name));
    assert(open_cols(cols, by, i + 1) == set_layout(mid, name, one_value(known_of(mid, name)))) by {
        reveal_with_fuel(open_cols, 2);
    }
    assert forall|g: Ground, f: Flow, r: int|
        #![trigger was(g, f), f.rows[r]]
        was(g, f) && f.cols == mid && 0 <= r < f.rows.len() implies opens_at(
        f.rows[r],
        column_of(name),
    ) by {
        lemma_opened_open(g, whole, cols, by, i, may, f, r);
    }
    lemma_step_flow(me, from, to, name, pair, was);
    let some = step_may(whole, mid, name, was);
    let more = opened_may(whole, cols, by, i + 1, may);
    assert forall|g: Ground, f: Flow| #[trigger]
        some(g, f) && f.cols == cols_of(to) && rows_in(g, whole, f) implies more(g, f) by {
        lemma_step_said(g, whole, cols, by, i, may, f);
    }
    lemma_wider_flow(me, to, some, more);
}

/// A row of such a table opens as the rows before did.
#[verifier::spinoff_prover]
proof fn lemma_opened_open(
    g: Ground,
    whole: Whole,
    cols: Layout,
    by: Seq<Text>,
    i: nat,
    may: spec_fn(Ground, Flow) -> bool,
    f: Flow,
    r: int,
)
    requires
        opened_may(whole, cols, by, i, may)(g, f),
        opens_tables(cols, by, may),
        i < by.len(),
        known_of(cols, by[i as int]).list,
        0 <= r < f.rows.len(),
    ensures
        opens_at(f.rows[r], column_of(by[i as int])),
{
    hide(is_row);
    hide(known_of);
    hide(open_all);
    hide(open_cols);
    hide(opens_at);
    hide(is_plain_row);
    let was = choose|was: Flow| #[trigger]
        may(g, was) && was.cols == cols && rows_in(g, whole, was) && f.cols == open_cols(
            cols,
            by,
            i,
        ) && f.rows.to_multiset() == open_all(cols, by, was.rows, i).to_multiset();
    assert forall|w: int| 0 <= w < was.rows.len() implies is_plain_row(#[trigger] was.rows[w]) by {
        assert(is_row(g, whole, was.cols, was.rows[w]));
        reveal(is_row);
    }
    assert(all_open(cols, by, was.rows));
    lemma_all_open(cols, by, was.rows, i);
    let all = open_all(cols, by, was.rows, i);
    lemma_in_bag(f.rows, all, r);
    let w = choose|w: int| 0 <= w < all.len() && all[w] == f.rows[r];
    assert(opens_row(cols, by, all[w]));
}

/// What the step gives is a table with one more field opened.
#[verifier::spinoff_prover]
proof fn lemma_step_said(
    g: Ground,
    whole: Whole,
    cols: Layout,
    by: Seq<Text>,
    i: nat,
    may: spec_fn(Ground, Flow) -> bool,
    f: Flow,
)
    requires
        i < by.len(),
        known_of(cols, by[i as int]).list,
        step_may(whole, open_cols(cols, by, i), by[i as int], opened_may(whole, cols, by, i, may))(
            g,
            f,
        ),
        f.cols == open_cols(cols, by, i + 1),
    ensures
        opened_may(whole, cols, by, i + 1, may)(g, f),
{
    hide(rows_in);
    hide(known_of);
    hide(set_layout);
    hide(opened_row);
    let (name, before) = (by[i as int], opened_may(whole, cols, by, i, may));
    let q = opened_row(column_of(name));
    let mid = choose|mid: Flow| #[trigger]
        before(g, mid) && mid.cols == open_cols(cols, by, i) && rows_in(g, whole, mid) && f.cols
            == set_layout(
            open_cols(cols, by, i),
            name,
            one_value(known_of(open_cols(cols, by, i), name)),
        ) && f.rows.to_multiset() == flat(mid.rows, q).to_multiset();
    let was = choose|was: Flow| #[trigger]
        may(g, was) && was.cols == cols && rows_in(g, whole, was) && mid.cols == open_cols(
            cols,
            by,
            i,
        ) && mid.rows.to_multiset() == open_all(cols, by, was.rows, i).to_multiset();
    let all = open_all(cols, by, was.rows, i);
    lemma_flat_bag(mid.rows, all, q);
    assert(open_all(cols, by, was.rows, i + 1) == flat(all, q)) by {
        reveal_with_fuel(open_all, 2);
    }
    assert(may(g, was));
}

/// Nothing is opened of a field that holds one value.
#[verifier::spinoff_prover]
proof fn lemma_pass(
    me: Lowering,
    from: Table,
    cols: Layout,
    by: Seq<Text>,
    i: nat,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, opened_may(me.whole(), cols, by, i, may)),
        i < by.len(),
        !known_of(cols, by[i as int]).list,
    ensures
        flows(me, from, opened_may(me.whole(), cols, by, i + 1, may)),
        open_cols(cols, by, i + 1) == open_cols(cols, by, i),
{
    hide(known_of);
    let whole = me.whole();
    let (some, more) = (
        opened_may(whole, cols, by, i, may),
        opened_may(whole, cols, by, i + 1, may),
    );
    assert(open_cols(cols, by, i + 1) == open_cols(cols, by, i)) by {
        reveal_with_fuel(open_cols, 2);
    }
    assert forall|g: Ground, f: Flow| #[trigger]
        some(g, f) && f.cols == cols_of(from) && rows_in(g, whole, f) implies more(g, f) by {
        let was = choose|was: Flow| #[trigger]
            may(g, was) && was.cols == cols && rows_in(g, whole, was) && f.cols == open_cols(
                cols,
                by,
                i,
            ) && f.rows.to_multiset() == open_all(cols, by, was.rows, i).to_multiset();
        assert(open_all(cols, by, was.rows, i + 1) == open_all(cols, by, was.rows, i)) by {
            reveal_with_fuel(open_all, 2);
        }
        assert(may(g, was));
    }
    lemma_wider_flow(me, from, some, more);
}

/// With no field opened, in no order, a table is itself.
#[verifier::spinoff_prover]
proof fn lemma_first(
    me: Lowering,
    from: Table,
    to: Table,
    by: Seq<Text>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        cols_of(to) == cols_of(from),
        to.plan == from.plan,
        to.order is Unknown,
    ensures
        flows(me, to, opened_may(me.whole(), cols_of(from), by, 0, may)),
{
    hide(is_row);
    hide(cols_of);
    let (whole, cols) = (me.whole(), cols_of(from));
    let more = opened_may(whole, cols, by, 0, may);
    assert forall|g: Ground, f: Flow| #[trigger]
        may(g, f) && f.cols == cols_of(from) && rows_in(g, whole, f) implies more(g, f) by {
        assert(may(g, f));
    }
    lemma_wider_flow(me, from, may, more);
    super::ranked_share::lemma_let_go(me, from, to, more);
}

/// One node more stops where the rows before it do.
proof fn lemma_carried(me: Lowering, first: Table, from: Table, to: Table, pair: (String, String))
    requires
        carries(me, first, me, from),
        is_node(to.plan.formal(), "expand"@, opener(from.plan.formal(), pair)),
    ensures
        carries(me, first, me, to),
{
    assert(is_over(to.plan.formal(), from.plan.formal())) by {
        assert forall|p: means::Plan| #[trigger] says_plan(to.plan.formal(), p) implies (
        super::stopped::input_of(p) matches Some(input) && says_plan(
            from.plan.formal(),
            input,
        )) by {
            lemma_reads_opener(to.plan.formal(), from.plan.formal(), pair, p);
        }
    }
    lemma_goes_on_itself(me);
    lemma_carries_over(me, from, me, to);
}

} // verus!

/// Whether each field of `by` that may hold a list can be opened: none of the two times can.
#[verus_spec(r =>
    ensures
        r == are_openable(cols_of(*table), texts_of(by@)),
)]
pub(super) fn may_open(by: &[String], table: &Table) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= by@.len(),
            forall|k: int| 0 <= k < i && known_of(cols_of(*table), #[trigger] texts_of(by@)[k]).list ==> texts_of(by@)[k] != "_time"@ && texts_of(by@)[k] != "_indextime"@,
        decreases by@.len() - i,
    ))]
    while i < by.len() {
        proof! {
            assert(texts_of(by@)[i as int] == by@[i as int]@);
        }
        let name = by[i].as_str();
        if table.column(name).list && (name == "_time" || name == "_indextime") {
            return false;
        }
        i += 1;
    }
    true
}

/// The table with a row for each value of each field of `by` that may hold several.
#[verus_spec(r =>
    requires
        are_openable(cols_of(table), texts_of(by@)),
        texts_of(by@).no_duplicates(),
    ensures
        cols_of(r) == open_cols(cols_of(table), texts_of(by@), by@.len()),
        forall|me: Lowering| #[trigger] carries(me, table, me, r),
        forall|me: Lowering, may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(me, table, may) && opens_tables(cols_of(table), texts_of(by@), may) ==> flows(
                me,
                r,
                opened_may(me.whole(), cols_of(table), texts_of(by@), by@.len(), may),
            ),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::too_many_lines, reason = "most of them are its proof")
)]
pub(super) fn opened(by: &[String], table: Table) -> Table {
    proof_decl! {
        let ghost from = table;
        let ghost cols = cols_of(table);
        let ghost names = texts_of(by@);
    }
    proof! { assert(cols.elements == Map::<Text, Text>::empty()); }
    let mut table = Table {
        order: Running::Unknown,
        ..table
    };
    proof! {
        assert forall|me: Lowering| #[trigger] carries(me, from, me, table) by {
            lemma_carries_placed(me, from, table);
        }
        assert forall|me: Lowering, may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(me, from, may) && opens_tables(cols, names, may) implies flows(
            me,
            table,
            opened_may(me.whole(), cols, names, 0, may),
        ) by {
            lemma_first(me, from, table, names, may);
        }
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= by@.len(),
            names == texts_of(by@),
            cols == cols_of(from),
            cols.elements == Map::<Text, Text>::empty(),
            names.no_duplicates(),
            are_openable(cols, names),
            table.order is Unknown,
            cols_of(table) == open_cols(cols, names, i as nat),
            forall|me: Lowering| #[trigger] carries(me, from, me, table),
            forall|me: Lowering, may: spec_fn(Ground, Flow) -> bool| #[trigger]
                flows(me, from, may) && opens_tables(cols, names, may) ==> flows(
                    me,
                    table,
                    opened_may(me.whole(), cols, names, i as nat, may),
                ),
        decreases by@.len() - i,
    ))]
    while i < by.len() {
        let name = by[i].as_str();
        let was = table.column(name);
        proof! {
            assert(names[i as int] == by@[i as int]@);
            assert(!names.take(i as int).contains(names[i as int])) by {
                if names.take(i as int).contains(names[i as int]) {
                    let w = choose|w: int| 0 <= w < i && names.take(i as int)[w] == names[i as int];
                    assert(names[w] == names[i as int]);
                }
            }
            lemma_open_cols(cols, names, i as nat);
            assert(was == known_of(cols, names[i as int]));
        }
        if was.list {
            proof_decl! { let ghost before = table; }
            let pair = (own(name), own(name));
            proof_decl! { let ghost said = pair; }
            let columns = vec![pair];
            proof! { assert(columns@ =~= seq![said]); }
            table = Table {
                plan: table
                    .plan
                    .expand(columns, DropKeep::Drop, DropKeep::Drop, Maps::One),
                ..table
            };
            table.set(name, Column { list: false, ..was });
            proof! {
                assert(cols_of(table) == set_layout(cols_of(before), names[i as int], one_value(was)));
                assert(open_cols(cols, names, (i + 1) as nat) == cols_of(table)) by {
                    reveal_with_fuel(open_cols, 2);
                }
                assert forall|me: Lowering| #[trigger] carries(me, from, me, table) by {
                    assert(carries(me, from, me, before));
                    lemma_carried(me, from, before, table, said);
                }
                assert forall|me: Lowering, may: spec_fn(Ground, Flow) -> bool| #[trigger]
                    flows(me, from, may) && opens_tables(cols, names, may) implies flows(
                    me,
                    table,
                    opened_may(me.whole(), cols, names, (i + 1) as nat, may),
                ) by {
                    assert(flows(me, before, opened_may(me.whole(), cols, names, i as nat, may)));
                    lemma_next(me, before, table, cols, names, i as nat, said, may);
                }
            }
        } else {
            proof! {
                assert(open_cols(cols, names, (i + 1) as nat) == cols_of(table)) by {
                    reveal_with_fuel(open_cols, 2);
                }
                assert forall|me: Lowering, may: spec_fn(Ground, Flow) -> bool| #[trigger]
                    flows(me, from, may) && opens_tables(cols, names, may) implies flows(
                    me,
                    table,
                    opened_may(me.whole(), cols, names, (i + 1) as nat, may),
                ) by {
                    lemma_pass(me, table, cols, names, i as nat, may);
                }
            }
        }
        i += 1;
    }
    table
}
