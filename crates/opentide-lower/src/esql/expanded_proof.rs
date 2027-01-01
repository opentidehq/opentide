//! `MV_EXPAND`: that an `expand` of one column gives the rows that
//! `stages::expand_command` says of the rows of its input, in some order.
//!
//! The engine may give them in any order, so the order of the input counts for nothing:
//! what an `expand` gives of rows in one order is, in another, what it gives of them in
//! any other ([`lemma_spread_moved`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Table, Tuple, is_order};
use opentide_semantics::json::Json;
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, listed, over, with};
use opentide_semantics::value::{Text, Value, one, value_at};
use opentide_semantics::words::{DropKeep, Maps};
use vstd::prelude::*;

use super::chained_proof::{lemma_order_all, lemma_some_order};
use super::columns_proof::{
    apart, cols_stand, flat, known_to, lemma_doubled_one, lemma_flat_reads, lemma_one_one,
    lemma_stored_kinds, lemma_unmarked_names, lemma_unsorted_at, lemma_with_flat,
    lemma_with_unmarked, row_stands, seen, standing, stands_for, tidy, tidy_row,
};
use super::evaluated_proof::lemma_over_one;
use super::fits::{said_single, singles_hold};
use super::meaning::{Column, Columns, read, stored};
use super::renamed_proof::lemma_put_at;
use super::sorted_proof::{Turns, allowed, in_turn, turned, unsorted};
use super::staged::{How, gives, gives_so, is_read, then};
use super::stages::{
    Flow, Told, asked, expand_command, expanded_row, expanded_rows, known_as, of_events, picks,
    rearranged, set_column,
};
use super::value::doubled;
use crate::form::Value as _;
use crate::made::nodes::{each_two, is_node, lemma_expand_says, lemma_two_names};
use crate::made::says_plan;
use crate::told::expanded::{
    Opening, before, cell, comes_from, count, element_at, elements, from_one, lemma_count,
    lemma_expand_tells, lemma_longest_one, lemma_spread_at, lemma_spread_none, lemma_spread_push,
    lemma_spread_whence, lists_of, placed_at, row_at, rows_of, set_at, spread,
};
use crate::told::plans::lemma_node;

macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// `MV_EXPAND`, as [`expand_command`] says it.
pub(super) open spec fn expand_step(name: Text) -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow| expand_command(name, before, after)
}

/// The columns after it: the column is under its own name, of its type, and holds no list.
pub(super) open spec fn expanded_columns(cols: Columns, name: Text) -> Columns {
    Columns {
        known: cols.known.insert(
            name,
            Column { stored: doubled(name), ty: known_as(cols, name).ty, single: true },
        ),
        ..cols
    }
}

/// Whether the column is no empty list: Elasticsearch holds none, a field of `[]` is null.
pub(super) open spec fn expand_row_ok(cols: Columns, name: Text, row: Record) -> bool {
    value_at(row, stored(cols, name)) != Value::List(Seq::empty())
}

/// Whether that is so of each row that a plan gives wherever it is read.
#[verifier::opaque]
pub(super) open spec fn covers_expand(j: Json, h: How, cols: Columns, name: Text) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(j, p) && is_read(h, w) ==> (table(w, p, at) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> expand_row_ok(cols, name, (#[trigger] rows[i]).row))
}

/// Whether a plan gives the rows of the command in every order, whatever they are put by.
pub(super) open spec fn expand_wide(
    j: Json,
    h: How,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
    name: Text,
) -> bool {
    forall|next: Turns| #[trigger]
        gives(j, h, cols, series, turned(next, then(may, standing(expand_step(name)))))
}

/// What the node is told.
pub(super) open spec fn opening(cols: Columns, name: Text) -> Opening {
    Opening {
        columns: seq![(stored(cols, name), doubled(name))],
        index: None,
        missing: DropKeep::Keep,
        empty: DropKeep::Keep,
        maps: Maps::One,
        most: None,
    }
}

/// Whether a plan is an `expand` of what `input` says that is told so.
pub(super) open spec fn expand_read(
    p: means::Plan,
    input: Json,
    cols: Columns,
    name: Text,
) -> bool {
    p matches means::Plan::Expand { input: q, columns, index, missing, empty, maps } && {
        &&& says_plan(input, *q)
        &&& columns == opening(cols, name).columns
        &&& index is None
        &&& missing == means::Choice::Set(DropKeep::Keep)
        &&& empty == means::Choice::Set(DropKeep::Keep)
        &&& maps == means::Choice::Set(Maps::One)
    }
}

/// The node of the lowering is read as one.
pub(super) proof fn lemma_expand_read(
    input: Json,
    pair: (String, String),
    j: Json,
    p: means::Plan,
    cols: Columns,
    name: Text,
)
    requires
        says_plan(j, p),
        pair.0@ == stored(cols, name),
        pair.1@ == doubled(name),
        is_node(
            j,
            "expand"@,
            seq![
                ("input"@, input),
                ("columns"@, each_two(seq![pair])),
                ("missing"@, DropKeep::Keep.formal()),
                ("empty"@, DropKeep::Keep.formal()),
                ("maps"@, Maps::One.formal()),
            ],
        ),
    ensures
        expand_read(p, input, cols, name),
{
    letters!["node" "input" "columns" "index" "missing" "empty" "maps"];
    let of = seq![
        ("input"@, input),
        ("columns"@, each_two(seq![pair])),
        ("missing"@, DropKeep::Keep.formal()),
        ("empty"@, DropKeep::Keep.formal()),
        ("maps"@, Maps::One.formal()),
    ];
    lemma_node(j, "expand"@, of);
    assert(of[0].0 == "input"@ && of[1].0 == "columns"@ && of[2].0 == "missing"@);
    assert(of[3].0 == "empty"@ && of[4].0 == "maps"@);
    lemma_expand_says(j, p);
    crate::made::Reads::lemma_reads(DropKeep::Keep);
    crate::made::Reads::lemma_reads(Maps::One);
    lemma_two_names(seq![pair]);
    assert(p->Expand_columns =~= opening(cols, name).columns);
}

// One row ---------------------------------------------------------------------------
/// The row as the query has it: without the columns of the last `SORT`.
pub(super) open spec fn bare(r: Tuple) -> Tuple {
    of_events(r, unsorted(r.row))
}

/// Whether a row that the node gives stands for one that the command does.
pub(super) open spec fn row_expands(cols: Columns, name: Text, meant: Tuple, made: Tuple) -> bool {
    &&& meant.behind == made.behind
    &&& row_stands(
        set_column(cols, name, known_as(cols, name).ty, true),
        meant.row,
        expanded_columns(cols, name),
        unsorted(made.row),
    )
}

/// What the column holds at a place.
spec fn value_there(cols: Columns, name: Text, r: Tuple, i: int) -> Value {
    element_at(elements(value_at(r.row, stored(cols, name)), Maps::One), i)
}

/// The rows of one row, as many as the command gives, each with one value in the column.
#[verifier::spinoff_prover]
proof fn lemma_row_values(cols: Columns, name: Text, r: Tuple)
    requires
        apart(cols),
        tidy_row(cols, r.row),
        expand_row_ok(cols, name, r.row),
    ensures
        expanded_row(bare(r), stored(cols, name)).len() == count(r, opening(cols, name)),
        forall|i: int|
            0 <= i < count(r, opening(cols, name)) ==> {
                let w = #[trigger] value_there(cols, name, r, i);
                let meant = expanded_row(bare(r), stored(cols, name))[i];
                &&& !(w is List)
                &&& flat(w)
                &&& row_at(r, opening(cols, name), i) == Tuple {
                    row: with(r.row, doubled(name), w),
                    ..r
                }
                &&& meant.behind == r.behind
                &&& one(value_at(meant.row, stored(cols, name))) == w
                &&& forall|s: Text|
                    s != stored(cols, name) ==> #[trigger] value_at(meant.row, s) == value_at(
                        unsorted(r.row),
                        s,
                    )
            },
{
    let (s, o) = (stored(cols, name), opening(cols, name));
    let v = value_at(r.row, s);
    lemma_flat_reads(r.row, s);
    lemma_stored_kinds(cols, name);
    lemma_unsorted_at(r.row, s);
    let list = elements(v, Maps::One);
    assert(o.columns.len() == 1 && o.columns[0] == (s, doubled(name)));
    assert(cell(r, s) == v);
    assert(lists_of(r, o) =~= seq![list]);
    lemma_longest_one(list);
    lemma_count(r, o);
    if v is Missing {
        assert forall|c: int| 0 <= c < o.columns.len() implies (#[trigger] cell(
            r,
            o.columns[c].0,
        )) is Missing by {}
    }
    if let Value::List(items) = v {
        if items.len() == 0 {
            assert(items =~= Seq::empty());
        } else {
            assert(!(items[0] is Map || items[0] is List));
        }
    }
    let meant = expanded_row(bare(r), s);
    assert(value_at(bare(r).row, s) == v);
    if let Value::List(items) = v {
        if items.len() == 1 {
            assert(one(items[0]) == items[0]);
            assert(one(v) == items[0]);
        }
    } else {
        assert(one(v) == v);
    }
    assert(meant.len() == count(r, o));
    assert forall|i: int| 0 <= i < count(r, o) implies {
        let w = #[trigger] value_there(cols, name, r, i);
        &&& !(w is List)
        &&& flat(w)
        &&& row_at(r, o, i) == Tuple { row: with(r.row, doubled(name), w), ..r }
        &&& meant[i].behind == r.behind
        &&& one(value_at(meant[i].row, s)) == w
        &&& forall|x: Text|
            x != s ==> #[trigger] value_at(meant[i].row, x) == value_at(unsorted(r.row), x)
    } by {
        let w = value_there(cols, name, r, i);
        assert(set_at(r, o, i) =~= seq![(doubled(name), w)]);
        lemma_over_one(r.row, doubled(name), w);
        if let Value::List(items) = v {
            assert(!(items[i] is Map || items[i] is List));
            if items.len() > 1 {
                assert(one(v) == v);
                assert forall|x: Text| #[trigger]
                    value_at(meant[i].row, x) == if x == s {
                        w
                    } else {
                        value_at(unsorted(r.row), x)
                    } by {
                    lemma_put_at(unsorted(r.row), s, one(items[i]), x);
                }
            }
        }
    }
}

/// Each stands for the command's, is tidy, and holds no list where none is said to be.
#[verifier::spinoff_prover]
proof fn lemma_row_expands(t: Told, cols: Columns, name: Text, r: Tuple, i: int)
    requires
        apart(cols),
        tidy_row(cols, r.row),
        expand_row_ok(cols, name, r.row),
        0 <= i < count(r, opening(cols, name)),
    ensures
        ({
            let made = row_at(r, opening(cols, name), i);
            let after = expanded_columns(cols, name);
            &&& expanded_row(bare(r), stored(cols, name)).len() == count(r, opening(cols, name))
            &&& row_expands(cols, name, expanded_row(bare(r), stored(cols, name))[i], made)
            &&& tidy_row(after, made.row)
            &&& singles_hold(asked(t, cols, r.row)) ==> singles_hold(asked(t, after, made.row))
        }),
{
    let (s, d) = (stored(cols, name), doubled(name));
    let after = expanded_columns(cols, name);
    let meant = set_column(cols, name, known_as(cols, name).ty, true);
    let said = expanded_row(bare(r), s)[i].row;
    lemma_row_values(cols, name, r);
    let w = value_there(cols, name, r, i);
    let out = with(r.row, d, w);
    assert(row_at(r, opening(cols, name), i).row == out);
    lemma_with_flat(r.row, d, w);
    lemma_unmarked_names();
    lemma_with_unmarked(r.row, d, w);
    assert forall|x: Text| #[trigger]
        value_at(out, x) == if x == d {
            w
        } else {
            value_at(r.row, x)
        } by {
        lemma_with(r.row, d, w, x);
    }
    lemma_stored_kinds(cols, name);
    assert forall|n: Text| #[trigger]
        known_to(after, n) && seen(meant, said, n) == seen(after, unsorted(out), n) || !known_to(
            after,
            n,
        ) && value_at(unsorted(out), doubled(n)) is Missing by {
        lemma_stored_kinds(cols, n);
        lemma_doubled_one(n, name);
        lemma_unsorted_at(out, stored(after, n));
        lemma_unsorted_at(out, doubled(n));
        if n == name {
            lemma_one_one(value_at(said, s));
        } else {
            assert(stored(after, n) == stored(cols, n) && stored(meant, n) == stored(cols, n));
            lemma_unsorted_at(r.row, stored(cols, n));
            assert(value_at(said, stored(cols, n)) == value_at(unsorted(r.row), stored(cols, n)));
        }
    }
    assert forall|n: Text| !known_to(after, n) || stored(after, n) != doubled(n) implies value_at(
        out,
        #[trigger] doubled(n),
    ) is Missing by {
        lemma_doubled_one(n, name);
        assert(n != name);
        assert(value_at(r.row, doubled(n)) is Missing);
    }
    if singles_hold(asked(t, cols, r.row)) {
        assert forall|n: Text| said_single(after, n) implies !(#[trigger] read(
            asked(t, after, out),
            n,
        ) is List) by {
            lemma_stored_kinds(cols, n);
            lemma_doubled_one(n, name);
            lemma_flat_reads(out, stored(after, n));
            if n != name {
                assert(said_single(cols, n));
                assert(!(read(asked(t, cols, r.row), n) is List));
                lemma_flat_reads(r.row, stored(cols, n));
            }
        }
    }
}

// The rows of a table ---------------------------------------------------------------
/// Whether every row is one that the lemmas above take.
pub(super) open spec fn rows_ok(cols: Columns, name: Text, rows: Table) -> bool {
    forall|i: int|
        0 <= i < rows.len() ==> tidy_row(cols, (#[trigger] rows[i]).row) && expand_row_ok(
            cols,
            name,
            rows[i].row,
        )
}

/// The rows of a table, one row after the other, stand for those of the command.
#[verifier::spinoff_prover]
proof fn lemma_table_expands(t: Told, cols: Columns, name: Text, rows: Table)
    requires
        apart(cols),
        rows_ok(cols, name, rows),
    ensures
        ({
            let meant = expanded_rows(rows.map_values(|r: Tuple| bare(r)), stored(cols, name));
            let made = spread(rows, opening(cols, name));
            &&& meant.len() == made.len()
            &&& forall|k: int|
                0 <= k < made.len() ==> row_expands(cols, name, #[trigger] meant[k], made[k])
        }),
    decreases rows.len(),
{
    hide(tidy_row);
    hide(expand_row_ok);
    hide(row_expands);
    hide(row_at);
    hide(count);
    hide(expanded_row);
    let (s, o) = (stored(cols, name), opening(cols, name));
    let all = rows.map_values(|r: Tuple| bare(r));
    if rows.len() == 0 {
        assert(rows =~= Seq::empty());
        lemma_spread_none(o);
    } else {
        let (rest, last) = (rows.drop_last(), rows.last());
        assert(rows[rows.len() - 1] == last);
        assert forall|i: int| 0 <= i < rest.len() implies tidy_row(cols, (#[trigger] rest[i]).row)
            && expand_row_ok(cols, name, rest[i].row) by {
            assert(rest[i] == rows[i]);
        }
        lemma_table_expands(t, cols, name, rest);
        lemma_spread_push(rest, o, last);
        assert(rest.push(last) =~= rows);
        assert(all.drop_last() =~= rest.map_values(|r: Tuple| bare(r)));
        let (mine, own_rows) = (expanded_row(bare(last), s), rows_of(last, o));
        let a = expanded_rows(all.drop_last(), s);
        assert(expanded_rows(all, s) == a + mine);
        assert(mine.len() == own_rows.len()) by {
            lemma_row_values(cols, name, last);
        }
        assert forall|k: int| 0 <= k < (a + mine).len() implies row_expands(
            cols,
            name,
            #[trigger] (a + mine)[k],
            spread(rows, o)[k],
        ) by {
            if k >= a.len() {
                lemma_row_expands(t, cols, name, last, k - a.len());
                assert(own_rows[k - a.len()] == row_at(last, o, k - a.len()));
            } else {
                assert(row_expands(cols, name, a[k], spread(rest, o)[k]));
            }
        }
    }
}

// Rows in another order -------------------------------------------------------------
/// The rows in an order.
pub(super) open spec fn moved(rows: Table, order: Seq<int>) -> Table {
    Seq::new(order.len(), |k: int| rows[order[k]])
}

/// The rows of one row end before those of the next begin.
proof fn lemma_before_grows(rows: Table, o: Opening, a: int, b: int)
    requires
        0 <= a < b <= rows.len(),
    ensures
        before(rows, o, a) + count(rows[a], o) <= before(rows, o, b),
    decreases b - a,
{
    lemma_spread_at(rows, o);
    assert(before(rows, o, a + 1) == before(rows, o, a) + count(rows[a], o));
    if a + 1 < b {
        lemma_before_grows(rows, o, a + 1, b);
    }
}

/// Whether the row at a place comes from this row and this value.
spec fn from_here(rows: Table, o: Opening, k: int, c: (int, int)) -> bool {
    comes_from(rows, o, rows.len() as int, k, c.0, c.1) && spread(rows, o)[k] == row_at(
        rows[c.0],
        o,
        c.1,
    )
}

/// Where the row that comes from this row and this value stands in another order.
spec fn goes_there(rows: Table, o: Opening, order: Seq<int>, c: (int, int)) -> int {
    before(moved(rows, order), o, order.index_of(c.0)) + c.1
}

/// It is that row there.
#[verifier::spinoff_prover]
proof fn lemma_goes_there(rows: Table, o: Opening, order: Seq<int>, k: int, c: (int, int))
    requires
        is_order(order, rows.len()),
        from_here(rows, o, k, c),
    ensures
        0 <= order.index_of(c.0) < order.len(),
        order[order.index_of(c.0)] == c.0,
        0 <= c.1 < count(rows[c.0], o),
        k == before(rows, o, c.0) + c.1,
        0 <= goes_there(rows, o, order, c) < spread(moved(rows, order), o).len(),
        spread(moved(rows, order), o)[goes_there(rows, o, order, c)] == spread(rows, o)[k],
{
    hide(row_at);
    hide(count);
    hide(before);
    hide(spread);
    let other = moved(rows, order);
    lemma_order_all(order, rows.len());
    assert(order.contains(c.0));
    let m = order.index_of(c.0);
    assert(other[m] == rows[c.0]);
    lemma_spread_at(other, o);
    assert(placed_at(other, o, m, c.1));
}

/// No two go to one place.
#[verifier::spinoff_prover]
proof fn lemma_goes_apart(
    rows: Table,
    o: Opening,
    order: Seq<int>,
    a: int,
    b: int,
    x: (int, int),
    y: (int, int),
)
    requires
        is_order(order, rows.len()),
        from_here(rows, o, a, x),
        from_here(rows, o, b, y),
        a != b,
    ensures
        goes_there(rows, o, order, x) != goes_there(rows, o, order, y),
{
    hide(row_at);
    hide(count);
    hide(before);
    hide(spread);
    let other = moved(rows, order);
    lemma_goes_there(rows, o, order, a, x);
    lemma_goes_there(rows, o, order, b, y);
    let (m, n) = (order.index_of(x.0), order.index_of(y.0));
    assert(other[m] == rows[x.0] && other[n] == rows[y.0]);
    if m < n {
        lemma_before_grows(other, o, m, n);
    } else if n < m {
        lemma_before_grows(other, o, n, m);
    } else {
        assert(x.0 == y.0);
    }
}

/// Each row that an `expand` gives of some rows is one that it gives of them in another
/// order, and no two are the same one.
#[verifier::spinoff_prover]
proof fn lemma_spread_into(rows: Table, o: Opening, order: Seq<int>) -> (places: Seq<int>)
    requires
        is_order(order, rows.len()),
    ensures
        places.len() == spread(rows, o).len(),
        places.no_duplicates(),
        forall|k: int|
            0 <= k < places.len() ==> 0 <= #[trigger] places[k] < spread(
                moved(rows, order),
                o,
            ).len() && spread(moved(rows, order), o)[places[k]] == spread(rows, o)[k],
{
    hide(row_at);
    hide(count);
    hide(before);
    hide(spread);
    hide(goes_there);
    let all = spread(rows, o);
    let whence = Seq::new(all.len(), |k: int| choose|c: (int, int)| from_here(rows, o, k, c));
    assert forall|k: int| 0 <= k < all.len() implies from_here(
        rows,
        o,
        k,
        #[trigger] whence[k],
    ) by {
        lemma_spread_whence(rows, o);
        assert(from_one(rows, o, k));
        let (j, i) = choose|j: int, i: int|
            comes_from(rows, o, rows.len() as int, k, j, i) && all[k] == row_at(rows[j], o, i);
        assert(from_here(rows, o, k, (j, i)));
    }
    let places = Seq::new(all.len(), |k: int| goes_there(rows, o, order, whence[k]));
    assert forall|k: int| 0 <= k < places.len() implies 0 <= #[trigger] places[k] < spread(
        moved(rows, order),
        o,
    ).len() && spread(moved(rows, order), o)[places[k]] == spread(rows, o)[k] by {
        lemma_goes_there(rows, o, order, k, whence[k]);
    }
    assert forall|a: int, b: int| 0 <= a < b < places.len() implies places[a] != places[b] by {
        lemma_goes_apart(rows, o, order, a, b, whence[a], whence[b]);
    }
    places
}

/// Places that differ are no more than there are.
proof fn lemma_no_more(places: Seq<int>, n: nat)
    requires
        places.no_duplicates(),
        forall|k: int| 0 <= k < places.len() ==> 0 <= #[trigger] places[k] < n,
    ensures
        places.len() <= n,
{
    places.unique_seq_to_set();
    let range = vstd::set_lib::set_int_range(0, n as int);
    vstd::set_lib::lemma_int_range(0, n as int);
    assert(places.to_set().subset_of(range)) by {
        assert forall|x: int| #[trigger] places.to_set().contains(x) implies range.contains(x) by {
            assert(places[places.index_of(x)] == x);
        }
    }
    vstd::set_lib::lemma_len_subset(places.to_set(), range);
}

/// What an `expand` gives of rows is, in some order, what it gives of them in another.
#[verifier::spinoff_prover]
proof fn lemma_spread_moved(rows: Table, o: Opening, order: Seq<int>) -> (places: Seq<int>)
    requires
        is_order(order, rows.len()),
    ensures
        spread(moved(rows, order), o).len() == spread(rows, o).len(),
        is_order(places, spread(rows, o).len()),
        forall|k: int|
            0 <= k < places.len() ==> spread(moved(rows, order), o)[#[trigger] places[k]] == spread(
                rows,
                o,
            )[k],
{
    hide(spread);
    let other = moved(rows, order);
    let places = lemma_spread_into(rows, o, order);
    lemma_no_more(places, spread(other, o).len());
    lemma_order_all(order, rows.len());
    let back = Seq::new(rows.len(), |j: int| order.index_of(j));
    assert forall|j: int| 0 <= j < rows.len() implies 0 <= #[trigger] back[j] < rows.len()
        && order[back[j]] == j by {
        assert(order.contains(j));
    }
    assert forall|a: int, b: int| 0 <= a < b < rows.len() implies #[trigger] back[a]
        != #[trigger] back[b] by {
        assert(order[back[a]] == a && order[back[b]] == b);
    }
    assert(moved(other, back) =~= rows) by {
        assert forall|j: int| 0 <= j < rows.len() implies moved(other, back)[j] == rows[j] by {
            assert(order[back[j]] == j);
        }
    }
    let more = lemma_spread_into(other, o, back);
    lemma_no_more(more, spread(rows, o).len());
    places
}

// The plan --------------------------------------------------------------------------
/// An `expand` gives what `MV_EXPAND` does, in whatever order it is read.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(super) proof fn lemma_gives_expand(
    input: Json,
    node: Json,
    h: How,
    cols: Columns,
    series: bool,
    by: Turns,
    may: spec_fn(Flow) -> bool,
    name: Text,
)
    requires
        gives(input, h, cols, series, turned(by, may)),
        tidy(input, h, cols),
        covers_expand(input, h, cols, name),
        forall|p: means::Plan| #[trigger] says_plan(node, p) ==> expand_read(p, input, cols, name),
    ensures
        expand_wide(node, h, expanded_columns(cols, name), series, may, name),
        gives(
            node,
            h,
            expanded_columns(cols, name),
            series,
            turned(by, then(may, standing(expand_step(name)))),
        ),
        tidy(node, h, expanded_columns(cols, name)),
{
    hide(tidy_row);
    hide(expand_row_ok);
    hide(row_expands);
    hide(row_at);
    hide(count);
    hide(spread);
    hide(expanded_rows);
    hide(unsorted);
    hide(singles_hold);
    reveal(gives);
    reveal(tidy);
    reveal(covers_expand);
    let o = opening(cols, name);
    let after = expanded_columns(cols, name);
    let meant = set_column(cols, name, known_as(cols, name).ty, true);
    assert(apart(after)) by {
        assert forall|a: Text, b: Text| #[trigger]
            stored(after, a) == #[trigger] stored(after, b) implies a == b by {
            lemma_stored_kinds(cols, a);
            lemma_stored_kinds(cols, b);
            lemma_doubled_one(a, b);
            assert(a == name || stored(after, a) == stored(cols, a));
            assert(b == name || stored(after, b) == stored(cols, b));
        }
    }
    assert(cols_stand(meant, after));
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(node, p) && is_read(h, w) implies {
        &&& table(w, p, at) matches Ok(out)
        &&& forall|k: int|
            0 <= k < out.len() ==> tidy_row(after, (#[trigger] out[k]).row) && singles_hold(
                asked(h.t, after, out[k].row),
            )
        &&& forall|next: Turns| #[trigger]
            turned(next, then(may, standing(expand_step(name))))(
                Flow { cols: after, rows: out, series },
            )
    } by {
        assert(expand_read(p, input, cols, name));
        let q = *p->Expand_input;
        let there = at.part(0);
        assert(gives_so(q, h, w, there, cols, series, turned(by, may)));
        let rows = table(w, q, there)->Ok_0;
        lemma_expand_tells(w, p, at, rows);
        let out = spread(rows, o);
        assert(table(w, p, at) == Ok::<Table, opentide_semantics::env::Stop>(out));
        assert(rows_ok(cols, name, rows));
        lemma_spread_whence(rows, o);
        assert forall|k: int| 0 <= k < out.len() implies tidy_row(after, (#[trigger] out[k]).row)
            && singles_hold(asked(h.t, after, out[k].row)) by {
            assert(from_one(rows, o, k));
            let (j, i) = choose|j: int, i: int|
                comes_from(rows, o, rows.len() as int, k, j, i) && out[k] == row_at(rows[j], o, i);
            assert(singles_hold(asked(h.t, cols, rows[j].row)));
            lemma_row_expands(h.t, cols, name, rows[j], i);
        }
        let first = lemma_some_order(by, rows);
        assert(turned(by, may)(Flow { cols, rows, series }));
        let prior = Flow { cols, rows: in_turn(rows, first), series };
        assert(prior == Flow { rows: in_turn(rows, first), ..Flow { cols, rows, series } });
        assert(may(prior));
        let other = moved(rows, first);
        assert(in_turn(rows, first) =~= other.map_values(|r: Tuple| bare(r)));
        let places = lemma_spread_moved(rows, o, first);
        assert(rows_ok(cols, name, other));
        lemma_table_expands(h.t, cols, name, other);
        let all = expanded_rows(prior.rows, stored(cols, name));
        assert forall|next: Turns| #[trigger]
            turned(next, then(may, standing(expand_step(name))))(
                Flow { cols: after, rows: out, series },
            ) by {
            assert forall|found: Seq<int>| #[trigger] allowed(next, out, found) implies then(
                may,
                standing(expand_step(name)),
            )(Flow { rows: in_turn(out, found), ..Flow { cols: after, rows: out, series } }) by {
                let picked = Seq::new(found.len(), |i: int| places[found[i]]);
                let said = Flow {
                    cols: meant,
                    rows: Seq::new(found.len(), |i: int| all[picked[i]]),
                    series,
                };
                assert(picks(all, said.rows, picked)) by {
                    assert forall|a: int, b: int| 0 <= a < b < picked.len() implies picked[a]
                        != picked[b] by {
                        assert(found[a] != found[b]);
                        assert(0 <= found[a] < out.len() && 0 <= found[b] < out.len());
                    }
                }
                assert(rearranged(all, said.rows));
                assert(expand_step(name)(prior, said));
                let last = Flow { cols: after, rows: in_turn(out, found), series };
                assert(stands_for(said, last)) by {
                    assert forall|i: int| 0 <= i < said.rows.len() implies (
                    #[trigger] said.rows[i]).behind == last.rows[i].behind && row_stands(
                        meant,
                        said.rows[i].row,
                        after,
                        last.rows[i].row,
                    ) by {
                        reveal(row_expands);
                        assert(0 <= found[i] < out.len());
                        assert(row_expands(
                            cols,
                            name,
                            all[picked[i]],
                            spread(other, o)[picked[i]],
                        ));
                    }
                }
                assert(standing(expand_step(name))(prior, last));
            }
        }
    }
    assert forall|next: Turns| #[trigger]
        gives(node, h, after, series, turned(next, then(may, standing(expand_step(name))))) by {
        assert forall|p: means::Plan, w: World, at: Scope|
            says_plan(node, p) && is_read(h, w) implies #[trigger] gives_so(
            p,
            h,
            w,
            at,
            after,
            series,
            turned(next, then(may, standing(expand_step(name)))),
        ) by {
            assert(table(w, p, at) is Ok);
        }
    }
}

} // verus!
