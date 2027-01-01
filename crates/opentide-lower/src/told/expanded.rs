//! What an `expand` node gives: one row for each element of the list columns of each row it reads.
//! The shared part of each language's proof for `mv-expand`, `MV_EXPAND`, `mvexpand` and the
//! other stages that spread a list over rows.
//!
//! What is proved: for every environment, the rows of an `expand` are, input row after input row
//! in the input's order, the rows that one row gives (`spread`, the table's own reading,
//! `opentide_semantics::meaning::table`). One row gives as many as its longest list has elements,
//! where a value that is no list is one element and a missing column none (and a map, with
//! `entries`, one for each of its keys), and one row alone where no element is left and the node
//! keeps such a row (`lemma_count`). Its row number `i` has the `i`-th element of each list in
//! the column that names it, `missing` where a list is shorter, the element's place in the
//! column `index` names, and every other column and the events behind as the row had them
//! (`lemma_row_is`). The rows of the node are those of its input's rows at known places
//! (`lemma_spread_at`), and each is one of them (`lemma_spread_whence`).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::demand::lemma_place;
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::expand_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::{lemma_over, lemma_with};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{expanded, longest};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{holds, in_order, over, place, value_at, with};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{DropKeep, Maps};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::applied::lemma_over_in_order;
#[cfg(verus_keep_ghost)]
use super::applied::lemma_with_in_order;
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// What an `expand` node is told: the list columns with the names of their elements, the column
/// of an element's place, what a row with every column missing and one with an empty list do,
/// and what a map gives.
pub ghost struct Opening {
    /// The list columns, and the names of their elements.
    pub columns: Seq<(Text, Text)>,
    /// The column of an element's place.
    pub index: Option<Text>,
    /// What it does when every column is missing.
    pub missing: DropKeep,
    /// What an empty list does.
    pub empty: DropKeep,
    /// What a map gives.
    pub maps: Maps,
    /// How many rows each row gives at most, where a filter on the place leaves no more
    /// (`lemma_spread_first`). A node itself knows no such limit.
    pub most: Option<nat>,
}

/// What a column of a row holds.
pub open spec fn cell(t: Tuple, name: Text) -> Value {
    column(Value::Map(t.row), name)
}

/// The elements a column's value gives: "a value that is no list is one element"; a column the
/// row lacks none; a map, with `entries`, one for each of its keys, a map of one key.
pub open spec fn elements(v: Value, maps: Maps) -> Seq<Value> {
    match v {
        Value::Missing => Seq::empty(),
        Value::Map(r) => if maps is Entries {
            r.map_values(|x: (Text, Value)| Value::Map(seq![x]))
        } else {
            seq![v]
        },
        _ => listed(v),
    }
}

/// The elements of each list column of a row.
pub open spec fn lists_of(t: Tuple, o: Opening) -> Seq<Seq<Value>> {
    o.columns.map_values(|c: (Text, Text)| elements(cell(t, c.0), o.maps))
}

/// Whether every list column of a row is missing.
pub open spec fn all_missing(t: Tuple, o: Opening) -> bool {
    forall|c: int| 0 <= c < o.columns.len() ==> (#[trigger] cell(t, o.columns[c].0)) is Missing
}

/// Whether a row with no element at all stays, as one row: "what it does when every column is
/// missing", or "what an empty list does".
pub open spec fn stays(t: Tuple, o: Opening) -> bool {
    if all_missing(t, o) {
        o.missing is Keep
    } else {
        o.empty is Keep
    }
}

/// How many rows a row gives: the length of its longest list, and one where there is no element
/// and the row stays.
pub open spec fn count(t: Tuple, o: Opening) -> nat {
    let all = count_all(t, o);
    match o.most {
        Some(n) => if n < all {
            n
        } else {
            all
        },
        None => all,
    }
}

/// The same without the limit.
pub open spec fn count_all(t: Tuple, o: Opening) -> nat {
    let many = longest(lists_of(t, o));
    if many == 0 && stays(t, o) {
        1
    } else {
        many
    }
}

/// The element of a list at a place: a list of one value is that value, and a list too short has
/// `missing`.
pub open spec fn element_at(list: Seq<Value>, i: int) -> Value {
    if i < list.len() {
        one(list[i])
    } else {
        Value::Missing
    }
}

/// The columns that the elements are set in, at a place.
pub open spec fn set_at(t: Tuple, o: Opening, i: int) -> Record {
    let lists = lists_of(t, o);
    Seq::new(o.columns.len(), |c: int| (o.columns[c].1, element_at(lists[c], i)))
}

/// The row that a row gives at a place: the row with the elements at that place set, and the
/// place in the column that names it.
pub open spec fn row_at(t: Tuple, o: Opening, i: int) -> Tuple {
    let row = over(t.row, set_at(t, o, i));
    Tuple {
        row: match o.index {
            Some(name) => with(row, name, Value::Int(i)),
            None => row,
        },
        ..t
    }
}

/// The rows that one row gives, in the order of the places.
pub open spec fn rows_of(t: Tuple, o: Opening) -> Table {
    Seq::new(count(t, o), |i: int| row_at(t, o, i))
}

/// What the node's reading gives of a row (`nodes::expanded`) is these rows.
pub proof fn lemma_expanded_is(t: Tuple, o: Opening)
    requires
        o.most is None,
    ensures
        expanded(t, o.columns, o.index, o.missing, o.empty, o.maps) == rows_of(t, o),
{
    let values = o.columns.map_values(|c: (Text, Text)| column(Value::Map(t.row), c.0));
    assert(values.len() == o.columns.len());
    assert forall|c: int| 0 <= c < o.columns.len() implies #[trigger] values[c] == cell(
        t,
        o.columns[c].0,
    ) by {}
    let all = forall|i: int| 0 <= i < values.len() ==> (#[trigger] values[i]) is Missing;
    assert(all == all_missing(t, o)) by {
        if all_missing(t, o) {
            assert forall|i: int| 0 <= i < values.len() implies (
            #[trigger] values[i]) is Missing by {
                assert(values[i] == cell(t, o.columns[i].0));
            }
        }
        if all {
            assert forall|c: int| 0 <= c < o.columns.len() implies (#[trigger] cell(
                t,
                o.columns[c].0,
            )) is Missing by {
                assert(values[c] is Missing);
            }
        }
    }
    let lists = values.map_values(
        |v: Value|
            match v {
                Value::Missing => Seq::empty(),
                Value::Map(r) => if o.maps is Entries {
                    r.map_values(|x: (Text, Value)| Value::Map(seq![x]))
                } else {
                    seq![v]
                },
                _ => listed(v),
            },
    );
    assert(lists =~= lists_of(t, o)) by {
        assert forall|c: int| 0 <= c < lists.len() implies #[trigger] lists[c] == lists_of(
            t,
            o,
        )[c] by {
            assert(values[c] == cell(t, o.columns[c].0));
        }
    }
    let (a, b) = (expanded(t, o.columns, o.index, o.missing, o.empty, o.maps), rows_of(t, o));
    assert(a.len() == b.len());
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
        assert(Seq::new(
            o.columns.len(),
            |c: int|
                (
                    o.columns[c].1,
                    if i < lists[c].len() {
                        one(lists[c][i])
                    } else {
                        Value::Missing
                    },
                ),
        ) =~= set_at(t, o, i));
    }
    assert(a =~= b);
}

/// The longest of some lists is no shorter than any, and is one of theirs.
pub proof fn lemma_longest(lists: Seq<Seq<Value>>)
    ensures
        forall|c: int| 0 <= c < lists.len() ==> (#[trigger] lists[c]).len() <= longest(lists),
        longest(lists) == 0 || exists|c: int|
            0 <= c < lists.len() && (#[trigger] lists[c]).len() == longest(lists),
    decreases lists.len(),
{
    if lists.len() > 0 {
        let rest = lists.drop_last();
        lemma_longest(rest);
        assert forall|c: int| 0 <= c < lists.len() implies (#[trigger] lists[c]).len() <= longest(
            lists,
        ) by {
            if c < rest.len() {
                assert(rest[c] == lists[c]);
            }
        }
        if longest(lists) > 0 {
            if longest(rest) >= lists.last().len() {
                let c = choose|c: int|
                    0 <= c < rest.len() && (#[trigger] rest[c]).len() == longest(rest);
                assert(lists[c] == rest[c]);
            } else {
                assert(lists[lists.len() - 1] == lists.last());
            }
        }
    }
}

/// How many rows a row gives, as the list of its lists says: no fewer than the longest list has
/// elements, and exactly that many, but where it has none, when it is one if the row stays and
/// none if it does not.
pub proof fn lemma_count(t: Tuple, o: Opening)
    requires
        o.most is None,
    ensures
        forall|c: int|
            0 <= c < o.columns.len() ==> (#[trigger] lists_of(t, o)[c]).len() <= count(t, o),
        longest(lists_of(t, o)) > 0 ==> count(t, o) == longest(lists_of(t, o)),
        longest(lists_of(t, o)) == 0 ==> count(t, o) == (if stays(t, o) {
            1nat
        } else {
            0nat
        }),
        count(t, o) > 0 ==> longest(lists_of(t, o)) > 0 || stays(t, o),
{
    lemma_longest(lists_of(t, o));
}

/// No name of a record that nothing in a list of columns sets is one of its names.
proof fn lemma_unset(set: Record, name: Text)
    requires
        forall|c: int| 0 <= c < set.len() ==> (#[trigger] set[c]).0 != name,
    ensures
        place(set, name) == -1,
        !holds(set, name),
    decreases set.len(),
{
    if set.len() > 0 {
        let rest = set.drop_last();
        assert forall|c: int| 0 <= c < rest.len() implies (#[trigger] rest[c]).0 != name by {
            assert(rest[c] == set[c]);
        }
        lemma_unset(rest, name);
    }
}

/// A name that a record has twice is where its last is, if nothing after that is of that name.
proof fn lemma_last_place(set: Record, k: int)
    requires
        0 <= k < set.len(),
        forall|d: int| k < d < set.len() ==> (#[trigger] set[d]).0 != set[k].0,
    ensures
        place(set, set[k].0) == k,
    decreases set.len(),
{
    assert(set.last() == set[set.len() - 1]);
    if set.len() - 1 > k {
        let rest = set.drop_last();
        assert forall|d: int| k < d < rest.len() implies (#[trigger] rest[d]).0 != rest[k].0 by {
            assert(rest[d] == set[d]);
        }
        assert(rest[k] == set[k]);
        lemma_last_place(rest, k);
    }
}

/// What a row that a row gives holds, at a place `i`:
///  - a column that no list sets and no index names is as the row had it;
///  - the index column holds the place;
///  - a list column that no later one is set in the same name as, and the index does not name,
///    holds the element of its list at the place, or `missing` past its end;
///  - the events behind are the row's, and the columns stay in order where they were.
pub proof fn lemma_row_is(t: Tuple, o: Opening, i: int)
    ensures
        forall|name: Text|
            #![trigger value_at( t.row, name, )]
            (forall|c: int| 0 <= c < o.columns.len() ==> (#[trigger] o.columns[c].1) != name)
                && o.index != Some(name) ==> value_at(row_at(t, o, i).row, name) == value_at(
                t.row,
                name,
            ),
        forall|name: Text|
            o.index == Some(name) ==> #[trigger] value_at(row_at(t, o, i).row, name) == Value::Int(
                i,
            ),
        forall|k: int|
            0 <= k < o.columns.len() && (forall|d: int|
                k < d < o.columns.len() ==> (#[trigger] o.columns[d].1) != o.columns[k].1)
                && o.index != Some(o.columns[k].1) ==> value_at(
                row_at(t, o, i).row,
                #[trigger] o.columns[k].1,
            ) == element_at(lists_of(t, o)[k], i),
        row_at(t, o, i).behind == t.behind,
        in_order(t.row) ==> in_order(row_at(t, o, i).row),
{
    let set = set_at(t, o, i);
    let row = over(t.row, set);
    assert forall|name: Text|
        #![trigger value_at(t.row, name)]
        (forall|c: int| 0 <= c < o.columns.len() ==> (#[trigger] o.columns[c].1) != name) && o.index
            != Some(name) implies value_at(row_at(t, o, i).row, name) == value_at(t.row, name) by {
        assert forall|c: int| 0 <= c < set.len() implies (#[trigger] set[c]).0 != name by {
            assert(set[c].0 == o.columns[c].1);
        }
        lemma_unset(set, name);
        lemma_over(t.row, set, name);
        if let Some(n) = o.index {
            lemma_with(row, n, Value::Int(i), name);
        }
    }
    assert forall|name: Text| o.index == Some(name) implies #[trigger] value_at(
        row_at(t, o, i).row,
        name,
    ) == Value::Int(i) by {
        lemma_with(row, name, Value::Int(i), name);
    }
    assert forall|k: int|
        0 <= k < o.columns.len() && (forall|d: int|
            k < d < o.columns.len() ==> (#[trigger] o.columns[d].1) != o.columns[k].1) && o.index
            != Some(o.columns[k].1) implies value_at(row_at(t, o, i).row, #[trigger] o.columns[k].1)
        == element_at(lists_of(t, o)[k], i) by {
        let name = o.columns[k].1;
        assert(set[k].0 == name);
        assert forall|d: int| k < d < set.len() implies (#[trigger] set[d]).0 != set[k].0 by {
            assert(set[d].0 == o.columns[d].1);
        }
        lemma_last_place(set, k);
        lemma_place(set, name);
        assert(holds(set, name));
        lemma_over(t.row, set, name);
        assert(value_at(set, name) == set[k].1);
        if let Some(n) = o.index {
            assert(n != name);
            lemma_with(row, n, Value::Int(i), name);
        }
    }
    if in_order(t.row) {
        lemma_over_in_order(t.row, set);
        if let Some(n) = o.index {
            lemma_with_in_order(row, n, Value::Int(i));
        }
    }
}

/// The rows that an `expand` gives of the rows it reads: those that each gives, one input row
/// after another.
pub open spec fn spread(rows: Table, o: Opening) -> Table {
    rows.map_values(|t: Tuple| rows_of(t, o)).flatten()
}

/// How many rows the first `n` rows of the input give.
pub open spec fn before(rows: Table, o: Opening, n: int) -> nat {
    spread(rows.take(n), o).len()
}

/// Whether the place `k` of the rows that the first `n` rows give is the place `i` of the rows of
/// the row `j`.
pub open spec fn comes_from(rows: Table, o: Opening, n: int, k: int, j: int, i: int) -> bool {
    0 <= j < n && 0 <= i < count(rows[j], o) && k == before(rows, o, j) + i
}

/// Whether the place `k` of the rows that the first `n` rows give is the place of one of them.
pub open spec fn arises(rows: Table, o: Opening, n: int, k: int) -> bool {
    exists|j: int, i: int| comes_from(rows, o, n, k, j, i)
}

/// Whether the rows that the first `n` rows give hold the row at place `i` of the row `j` where
/// `before(j) + i` says.
pub open spec fn lands(rows: Table, o: Opening, n: int, j: int, i: int) -> bool {
    &&& 0 <= j < n <= rows.len()
    &&& 0 <= i < count(rows[j], o)
    &&& before(rows, o, j) + i < spread(rows.take(n), o).len()
    &&& spread(rows.take(n), o)[before(rows, o, j) + i] == row_at(rows[j], o, i)
}

/// One more input row gives its rows after those of the rows before it.
pub proof fn lemma_spread_push(rows: Table, o: Opening, t: Tuple)
    ensures
        spread(rows.push(t), o) == spread(rows, o) + rows_of(t, o),
{
    let f = |t: Tuple| rows_of(t, o);
    assert(rows.push(t).map_values(f) =~= rows.map_values(f).push(rows_of(t, o)));
    rows.map_values(f).lemma_flatten_push(rows_of(t, o));
}

/// No input row gives no row.
pub proof fn lemma_spread_none(o: Opening)
    ensures
        spread(Seq::<Tuple>::empty(), o) == Seq::<Tuple>::empty(),
{
    assert(Seq::<Tuple>::empty().map_values(|t: Tuple| rows_of(t, o)) =~= Seq::<Table>::empty());
    assert(Seq::<Table>::empty().flatten() =~= Seq::<Tuple>::empty());
}

/// The first rows of the input give what the rows before give, then what the last one does.
proof fn lemma_spread_take(rows: Table, o: Opening, n: int)
    requires
        0 <= n < rows.len(),
    ensures
        spread(rows.take(n + 1), o) == spread(rows.take(n), o) + rows_of(rows[n], o),
{
    assert(rows.take(n + 1) =~= rows.take(n).push(rows[n]));
    lemma_spread_push(rows.take(n), o, rows[n]);
}

/// What the first `n` rows give, at the places of each: the row at place `i` of the row `j` is
/// at `before(j) + i`, and every row is such a one.
proof fn lemma_spread_prefix(rows: Table, o: Opening, n: int)
    requires
        0 <= n <= rows.len(),
    ensures
        forall|j: int, i: int|
            0 <= j < n && 0 <= i < count(rows[j], o) ==> #[trigger] lands(rows, o, n, j, i),
        forall|k: int| 0 <= k < spread(rows.take(n), o).len() ==> #[trigger] arises(rows, o, n, k),
        before(rows, o, n) == spread(rows.take(n), o).len(),
    decreases n,
{
    if n == 0 {
        assert(rows.take(0) =~= Seq::<Tuple>::empty());
        lemma_spread_none(o);
    } else {
        let m = n - 1;
        lemma_spread_prefix(rows, o, m);
        lemma_spread_take(rows, o, m);
        let (a, b) = (spread(rows.take(m), o), rows_of(rows[m], o));
        assert(spread(rows.take(n), o) == a + b);
        assert(before(rows, o, m) == a.len());
        assert forall|j: int, i: int|
            0 <= j < n && 0 <= i < count(rows[j], o) implies #[trigger] lands(rows, o, n, j, i) by {
            if j < m {
                assert(lands(rows, o, m, j, i));
            } else {
                assert(j == m);
                assert((a + b)[a.len() + i] == b[i]);
            }
        }
        assert forall|k: int| 0 <= k < spread(rows.take(n), o).len() implies #[trigger] arises(
            rows,
            o,
            n,
            k,
        ) by {
            if k >= a.len() {
                let (j, i) = (m, k - a.len());
                assert(comes_from(rows, o, n, k, j, i));
            } else {
                assert(arises(rows, o, m, k));
                let (j, i) = choose|j: int, i: int| comes_from(rows, o, m, k, j, i);
                assert(comes_from(rows, o, n, k, j, i));
            }
        }
    }
}

/// Whether the rows of the node hold the row at place `i` of the input's row `j` where
/// `before(j) + i` says.
pub open spec fn placed_at(rows: Table, o: Opening, j: int, i: int) -> bool {
    &&& 0 <= j < rows.len()
    &&& 0 <= i < count(rows[j], o)
    &&& before(rows, o, j) + i < spread(rows, o).len()
    &&& spread(rows, o)[before(rows, o, j) + i] == row_at(rows[j], o, i)
}

/// Whether the row of the node at place `k` is the row at some place of some input row.
pub open spec fn from_one(rows: Table, o: Opening, k: int) -> bool {
    exists|j: int, i: int| #[trigger]
        comes_from(rows, o, rows.len() as int, k, j, i) && spread(rows, o)[k] == row_at(
            rows[j],
            o,
            i,
        )
}

/// The rows of the input give, at the places of each, the rows `row_at` says: the row at place
/// `i` of row `j` of the input is the one at `before(j) + i`, where `before(j)` is how many the
/// rows before it give, and `before(j + 1)` is `before(j)` and how many it gives.
pub proof fn lemma_spread_at(rows: Table, o: Opening)
    ensures
        forall|j: int, i: int|
            0 <= j < rows.len() && 0 <= i < count(rows[j], o) ==> #[trigger] placed_at(
                rows,
                o,
                j,
                i,
            ),
        forall|j: int|
            #![trigger before(rows, o, j + 1)]
            #![trigger before(rows, o, j)]
            0 <= j < rows.len() ==> before(rows, o, j + 1) == before(rows, o, j) + count(
                rows[j],
                o,
            ),
        before(rows, o, 0) == 0,
        before(rows, o, rows.len() as int) == spread(rows, o).len(),
{
    let n = rows.len() as int;
    lemma_spread_prefix(rows, o, n);
    assert(rows.take(n) =~= rows);
    assert(spread(rows.take(n), o) == spread(rows, o));
    assert forall|j: int, i: int|
        0 <= j < rows.len() && 0 <= i < count(rows[j], o) implies #[trigger] placed_at(
        rows,
        o,
        j,
        i,
    ) by {
        assert(lands(rows, o, n, j, i));
    }
    assert forall|j: int| 0 <= j < rows.len() implies #[trigger] before(rows, o, j + 1) == before(
        rows,
        o,
        j,
    ) + count(rows[j], o) by {
        lemma_spread_take(rows, o, j);
        assert(rows_of(rows[j], o).len() == count(rows[j], o));
    }
    lemma_spread_none(o);
    assert(rows.take(0) =~= Seq::<Tuple>::empty());
}

/// Every row of the node is the row at some place of some row of its input.
pub proof fn lemma_spread_whence(rows: Table, o: Opening)
    ensures
        forall|k: int| 0 <= k < spread(rows, o).len() ==> #[trigger] from_one(rows, o, k),
{
    let n = rows.len() as int;
    lemma_spread_prefix(rows, o, n);
    assert(rows.take(n) =~= rows);
    assert(spread(rows.take(n), o) == spread(rows, o));
    assert forall|k: int| 0 <= k < spread(rows, o).len() implies #[trigger] from_one(
        rows,
        o,
        k,
    ) by {
        assert(arises(rows, o, n, k));
        let (j, i) = choose|j: int, i: int| comes_from(rows, o, n, k, j, i);
        assert(lands(rows, o, n, j, i));
        assert(comes_from(rows, o, n, k, j, i) && spread(rows, o)[k] == row_at(rows[j], o, i));
    }
}

/// What an `expand` gives of its input's rows `rows`, in every environment: `spread`, those
/// that each gives, one after another, under what the node says (`Opening`) and the environment
/// takes for what it leaves open.
pub proof fn lemma_expand_tells(w: World, p: means::Plan, at: Scope, rows: Table)
    requires
        p matches means::Plan::Expand { input, .. } && table(w, *input, at.part(0)) == Ok::<
            Table,
            Stop,
        >(rows),
    ensures
        p matches means::Plan::Expand { columns, index, missing, empty, maps, .. } && table(
            w,
            p,
            at,
        ) == Ok::<Table, Stop>(
            spread(
                rows,
                Opening {
                    columns,
                    index,
                    missing: taken(w.env, missing),
                    empty: taken(w.env, empty),
                    maps: taken(w.env, maps),
                    most: None,
                },
            ),
        ),
{
    expand_is(w, p, at);
    if let means::Plan::Expand { input, columns, index, missing, empty, maps } = p {
        let o = Opening {
            columns,
            index,
            missing: taken(w.env, missing),
            empty: taken(w.env, empty),
            maps: taken(w.env, maps),
            most: None,
        };
        let f = |t: Tuple| expanded(t, columns, index, o.missing, o.empty, o.maps);
        let g = |t: Tuple| rows_of(t, o);
        assert forall|j: int| 0 <= j < rows.len() implies #[trigger] rows.map_values(f)[j]
            == rows.map_values(g)[j] by {
            lemma_expanded_is(rows[j], o);
        }
        assert(rows.map_values(f) =~= rows.map_values(g));
        assert(table(w, p, at)->Ok_0 == rows.map_values(f).flatten());
    }
}

/// An `expand` stops where its input does, with the same stop.
pub proof fn lemma_expand_stops(w: World, p: means::Plan, at: Scope, stop: Stop)
    requires
        p matches means::Plan::Expand { input, .. } && table(w, *input, at.part(0)) == Err::<
            Table,
            Stop,
        >(stop),
    ensures
        table(w, p, at) == Err::<Table, Stop>(stop),
{
    expand_is(w, p, at);
}

/// What the example below is told: the column `list` spread as `elem`, the place in `place`; a row
/// with every column missing goes, a row with an empty list stays, a map is one element.
pub open spec fn example_opening(list: Text, elem: Text, place: Text) -> Opening {
    Opening {
        columns: seq![(list, elem)],
        index: Some(place),
        missing: DropKeep::Drop,
        empty: DropKeep::Keep,
        maps: Maps::One,
        most: None,
    }
}

/// Three input rows.
pub open spec fn example_rows(a: Tuple, b: Tuple, c: Tuple) -> Table {
    seq![a, b, c]
}

/// Whether the place `k` of the rows that the first `n` rows give is a place of an input row
/// other than `x`.
pub open spec fn arises_but(rows: Table, o: Opening, n: int, k: int, x: int) -> bool {
    exists|j: int, i: int| comes_from(rows, o, n, k, j, i) && j != x
}

/// The longest of one list is its length.
pub proof fn lemma_longest_one(x: Seq<Value>)
    ensures
        longest(seq![x]) == x.len(),
{
    reveal_with_fuel(longest, 2);
    assert(seq![x].drop_last() =~= Seq::<Seq<Value>>::empty());
}

/// An example that uses every statement above, so that none can be weakened unnoticed: three
/// input rows, the first with the list `[1, 2]`, the second with no such column, the third with
/// an empty list, give the two elements with their places, no row for the second and one row
/// with no element for the third, each row of the node comes from the first or the third, and the
/// events behind stay.
proof fn lemma_example_expand(
    w: World,
    p: means::Plan,
    at: Scope,
    a: Tuple,
    b: Tuple,
    c: Tuple,
    list: Text,
    elem: Text,
    place: Text,
)
    requires
        elem != place,
        p matches means::Plan::Expand { input, columns, index, missing, empty, maps } && table(
            w,
            *input,
            at.part(0),
        ) == Ok::<Table, Stop>(seq![a, b, c]) && columns == seq![(list, elem)] && index == Some(
            place,
        ) && (taken(w.env, missing) is Drop) && (taken(w.env, empty) is Keep) && (taken(
            w.env,
            maps,
        ) is One),
        cell(a, list) == Value::List(seq![Value::Int(1), Value::Int(2)]),
        cell(b, list) is Missing,
        cell(c, list) == Value::List(Seq::<Value>::empty()),
    ensures
        table(w, p, at) matches Ok(out) && {
            &&& out.len() == 3
            &&& value_at(out[0].row, elem) == Value::Int(1)
            &&& value_at(out[0].row, place) == Value::Int(0)
            &&& value_at(out[1].row, elem) == Value::Int(2)
            &&& value_at(out[1].row, place) == Value::Int(1)
            &&& value_at(out[2].row, elem) is Missing
            &&& value_at(out[2].row, place) == Value::Int(0)
            &&& out[0].behind == a.behind
            &&& out[1].behind == a.behind
            &&& out[2].behind == c.behind
            &&& (in_order(a.row) ==> in_order(out[0].row) && in_order(out[1].row))
            &&& forall|k: int|
                0 <= k < 3 ==> #[trigger] arises_but(
                    example_rows(a, b, c),
                    example_opening(list, elem, place),
                    3,
                    k,
                    1,
                )
        },
{
    let rows = example_rows(a, b, c);
    let o = example_opening(list, elem, place);
    lemma_expand_tells(w, p, at, rows);
    if let means::Plan::Expand { input, columns, index, missing, empty, maps } = p {
        assert(Opening {
            columns,
            index,
            missing: taken(w.env, missing),
            empty: taken(w.env, empty),
            maps: taken(w.env, maps),
            most: None,
        } == o);
    }
    let one_list = seq![Value::Int(1), Value::Int(2)];
    assert(o.columns[0].0 == list && o.columns[0].1 == elem);
    assert(lists_of(a, o) =~= seq![one_list]);
    assert(lists_of(b, o) =~= seq![Seq::<Value>::empty()]);
    assert(lists_of(c, o) =~= seq![Seq::<Value>::empty()]);
    lemma_longest_one(one_list);
    lemma_longest_one(Seq::<Value>::empty());
    lemma_count(a, o);
    lemma_count(b, o);
    lemma_count(c, o);
    assert(all_missing(b, o));
    assert(!all_missing(c, o));
    assert(count(a, o) == 2 && count(b, o) == 0 && count(c, o) == 1);
    lemma_spread_at(rows, o);
    assert(before(rows, o, 0) == 0);
    assert(before(rows, o, 1) == 2);
    assert(before(rows, o, 2) == 2);
    assert(before(rows, o, 3) == 3);
    assert(rows[0] == a && rows[1] == b && rows[2] == c);
    assert(placed_at(rows, o, 0, 0));
    assert(placed_at(rows, o, 0, 1));
    assert(placed_at(rows, o, 2, 0));
    let out = spread(rows, o);
    assert(out.len() == 3);
    lemma_row_is(a, o, 0);
    lemma_row_is(a, o, 1);
    lemma_row_is(c, o, 0);
    assert(o.columns[0].1 == elem);
    assert(o.index != Some(o.columns[0].1));
    assert(value_at(row_at(a, o, 0).row, elem) == element_at(lists_of(a, o)[0], 0));
    assert(value_at(row_at(a, o, 1).row, elem) == element_at(lists_of(a, o)[0], 1));
    assert(value_at(row_at(c, o, 0).row, elem) == element_at(lists_of(c, o)[0], 0));
    assert(value_at(row_at(a, o, 0).row, place) == Value::Int(0));
    assert(value_at(row_at(a, o, 1).row, place) == Value::Int(1));
    assert(value_at(row_at(c, o, 0).row, place) == Value::Int(0));
    lemma_spread_whence(rows, o);
    assert forall|k: int| 0 <= k < 3 implies #[trigger] arises_but(rows, o, 3, k, 1) by {
        assert(from_one(rows, o, k));
        let (j, i) = choose|j: int, i: int| #[trigger]
            comes_from(rows, o, rows.len() as int, k, j, i) && out[k] == row_at(rows[j], o, i);
        assert(comes_from(rows, o, 3, k, j, i) && j != 1);
    }
}

/// An `expand` of no rows gives none.
proof fn lemma_example_none(w: World, p: means::Plan, at: Scope)
    requires
        p matches means::Plan::Expand { input, .. } && table(w, *input, at.part(0)) == Ok::<
            Table,
            Stop,
        >(Seq::<Tuple>::empty()),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(Seq::<Tuple>::empty()),
{
    lemma_expand_tells(w, p, at, Seq::<Tuple>::empty());
    if let means::Plan::Expand { input, columns, index, missing, empty, maps } = p {
        lemma_spread_none(
            Opening {
                columns,
                index,
                missing: taken(w.env, missing),
                empty: taken(w.env, empty),
                maps: taken(w.env, maps),
                most: None,
            },
        );
    }
}

/// An `expand` of an input that stops stops with it.
proof fn lemma_example_stops(w: World, p: means::Plan, at: Scope, stop: Stop)
    requires
        p matches means::Plan::Expand { input, .. } && table(w, *input, at.part(0)) == Err::<
            Table,
            Stop,
        >(stop),
    ensures
        table(w, p, at) == Err::<Table, Stop>(stop),
{
    lemma_expand_stops(w, p, at, stop);
}

// ------------------------------------------------------------------ the first rows of each
/// The same opening where each row gives no more than so many.
pub open spec fn limited(o: Opening, n: nat) -> Opening {
    Opening { most: Some(n), ..o }
}

/// Whether a test keeps what stands at a place before this one, and nothing else.
pub open spec fn keeps_before(keeps: spec_fn(Tuple) -> bool, o: Opening, n: nat) -> bool {
    forall|t: Tuple, i: int| 0 <= i < count(t, o) ==> keeps(#[trigger] row_at(t, o, i)) == (i < n)
}

/// What stands at a place does not go by the limit, which only says how many there are.
pub proof fn lemma_limited_row(t: Tuple, o: Opening, n: nat)
    ensures
        lists_of(t, limited(o, n)) == lists_of(t, o),
        count_all(t, limited(o, n)) == count_all(t, o),
        forall|i: int| #[trigger] row_at(t, limited(o, n), i) == row_at(t, o, i),
{
    let b = limited(o, n);
    assert(lists_of(t, b) =~= lists_of(t, o));
    assert(all_missing(t, b) == all_missing(t, o)) by {
        if all_missing(t, b) {
            assert forall|c: int| 0 <= c < o.columns.len() implies (#[trigger] cell(
                t,
                o.columns[c].0,
            )) is Missing by {
                assert(cell(t, b.columns[c].0) is Missing);
            }
        }
        if all_missing(t, o) {
            assert forall|c: int| 0 <= c < b.columns.len() implies (#[trigger] cell(
                t,
                b.columns[c].0,
            )) is Missing by {
                assert(cell(t, o.columns[c].0) is Missing);
            }
        }
    }
    assert forall|i: int| #[trigger] row_at(t, b, i) == row_at(t, o, i) by {
        assert(set_at(t, b, i) =~= set_at(t, o, i));
    }
}

/// Such a test keeps the first rows of a row.
proof fn lemma_first_kept(t: Tuple, o: Opening, n: nat, keeps: spec_fn(Tuple) -> bool, k: nat)
    requires
        keeps_before(keeps, o, n),
        k <= count(t, o),
    ensures
        rows_of(t, o).take(k as int).filter(keeps) == rows_of(t, o).take(
            if k < n {
                k as int
            } else {
                n as int
            },
        ),
    decreases k,
{
    reveal(Seq::filter);
    let all = rows_of(t, o);
    if k == 0 {
        assert(all.take(0).filter(keeps) =~= Seq::empty());
        assert(all.take(0) =~= Seq::empty());
    } else {
        let m = (k - 1) as nat;
        lemma_first_kept(t, o, n, keeps, m);
        let now = all.take(k as int);
        assert(now.drop_last() =~= all.take(m as int));
        assert(now.last() == row_at(t, o, m as int));
        if m < n {
            assert(all.take(m as int).push(now.last()) =~= now);
        }
    }
}

/// What such a test keeps of an `expand` is the first rows of each row: a limit on the elements.
pub proof fn lemma_spread_first(rows: Table, o: Opening, n: nat, keeps: spec_fn(Tuple) -> bool)
    requires
        o.most is None,
        keeps_before(keeps, o, n),
    ensures
        spread(rows, o).filter(keeps) == spread(rows, limited(o, n)),
    decreases rows.len(),
{
    reveal(Seq::filter);
    let b = limited(o, n);
    if rows.len() == 0 {
        assert(rows =~= Seq::empty());
        lemma_spread_none(o);
        lemma_spread_none(b);
        assert(spread(rows, o).filter(keeps) =~= Seq::empty());
    } else {
        let (rest, t) = (rows.drop_last(), rows.last());
        assert(rows =~= rest.push(t));
        lemma_spread_first(rest, o, n, keeps);
        lemma_spread_push(rest, o, t);
        lemma_spread_push(rest, b, t);
        Seq::filter_distributes_over_add(spread(rest, o), rows_of(t, o), keeps);
        lemma_first_kept(t, o, n, keeps, count(t, o));
        lemma_limited_row(t, o, n);
        assert(rows_of(t, o).take(count(t, o) as int) =~= rows_of(t, o));
        assert(rows_of(t, o).filter(keeps) =~= rows_of(t, b));
    }
}

} // verus!
