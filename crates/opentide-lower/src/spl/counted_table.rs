//! The table of groups that `stats` gives.
//!
//! What is proved: of a table whose rows are in some order, the rows that the module's `group`
//! gives, in the order of their keys, are what the meaning's [`grouped`] allows
//! ([`lemma_grouped`]), and each is a row that an expression may be asked of.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Table as Tuples, as_map, is_order};
use opentide_semantics::keys::{Group, as_keys};
use opentide_semantics::module as means;
use opentide_semantics::value::{Key, Order, Record, Text, Value, key, keys, one, own, texts};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

use super::cells::{cell, is_plain_row, lemma_column_of, lemma_reads_itself, lemma_shown};
use super::counted_gives::{lemma_gives_bag, lemma_ready_bag};
use super::counted_lists::list_told;
use super::counted_rows::{
    all_textual, is_texts, lemma_arranged_bag, lemma_members_bag, lemma_no_key_members,
    lemma_same_members, rows_in_turn,
};
use super::counted_said::{
    asks_told, columns_of, grouped_cols, is_out, is_said, is_told, key_column, key_texts,
    keyed_groups, lemma_after_place, lemma_group_cells, lemma_key_texts, lemma_known_cell,
    lemma_out_row, lemma_same_texts, lemma_texts_add, most_values, rows_at, texts_found,
    told_groups, well,
};
use super::counted_sums::is_ready;
use super::counted_turns::{by_order, by_turn, end_told, lemma_end_of_group};
use super::flows::is_row;
use super::held::Whole;
use super::meaning::stages::rows::{at as at_name, shown};
use super::meaning::stages::statistics::{
    Asked, How, Of, all_groups, asks_honest, at_end, cells_of, copies_made_text, gives as gives_of,
    grouped, groups_layout, groups_order, has_all, has_keys, held_in, is_list, members, names_of,
    only_has, read_of, texts_in, values_of,
};
use super::meaning::stages::{Flow, Searched};
use super::meaning::{Layout, column_of, known_of, place_of};
use super::table::{Clock, Kind};
use crate::told::arranged::{arranged, lemma_order_has};
use crate::told::plans::Ground;
use crate::told::repeated::{
    Told, are_groups, is_group_row, is_group_table, is_there, lemma_a_row, rows_of, ways_of,
};
use crate::told::rows::{is_sorted, stands};

verus! {

/// Some texts as a key.
pub(in crate::spl) open spec fn as_text_keys(k: Seq<Text>) -> Seq<Key> {
    k.map_values(|t: Text| Key::Str(t))
}

// ---- The groups
/// The groups that the node has.
pub(in crate::spl) open spec fn groups_so(
    table: Tuples,
    n: nat,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
) -> bool {
    if table.len() == 0 && n == 0 {
        groups == seq![Group { values: Seq::empty(), rows: Seq::empty() }]
    } else {
        are_groups(
            groups,
            |k: Seq<Key>| rows_of(ways_of(table, values), table.len(), k),
            is_texts(n),
        )
    }
}

/// The rows of a table, as its fields and the key terms have them.
pub(in crate::spl) open spec fn rows_textual(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    table: Tuples,
    values: spec_fn(Record) -> Seq<Value>,
) -> bool {
    forall|i: int|
        0 <= i < table.len() ==> all_textual(
            cells_of(s, cols, by)((#[trigger] table[i]).row),
            values(table[i].row),
        )
}

/// The rows of a group are Splunk's.
pub(in crate::spl) proof fn lemma_group_members(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    table: Tuples,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    g: int,
)
    requires
        rows_textual(s, cols, by, table, values),
        groups_so(table, by.len(), values, groups),
        0 <= g < groups.len(),
    ensures
        is_texts(by.len())(groups[g].values),
        rows_at(table, groups[g].rows) == members(
            rows_in_turn(table),
            cells_of(s, cols, by),
            key_texts(groups[g].values),
            false,
        ),
{
    if table.len() == 0 && by.len() == 0 {
        assert(rows_at(table, groups[g].rows) =~= Seq::empty());
        assert(rows_in_turn(table) =~= Seq::empty());
    } else {
        let of = |k: Seq<Key>| rows_of(ways_of(table, values), table.len(), k);
        assert(groups[g].rows == of(as_keys(groups[g].values)));
        lemma_key_texts(groups[g].values, by.len());
        lemma_rows_at(s, cols, by, table, values, key_texts(groups[g].values));
    }
}

/// The rows of a key are Splunk's.
proof fn lemma_rows_at(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    table: Tuples,
    values: spec_fn(Record) -> Seq<Value>,
    k: Seq<Text>,
)
    requires
        rows_textual(s, cols, by, table, values),
        k.len() == by.len(),
    ensures
        rows_at(table, rows_of(ways_of(table, values), table.len(), as_text_keys(k))) == members(
            rows_in_turn(table),
            cells_of(s, cols, by),
            k,
            false,
        ),
{
    lemma_same_members(table, values, cells_of(s, cols, by), k, table.len());
    assert(rows_in_turn(table).take(table.len() as int) =~= rows_in_turn(table));
}

/// The texts of the groups' keys, in the order of the rows.
spec fn keys_in(groups: Seq<Group>, found: Seq<int>) -> Seq<Seq<Text>> {
    Seq::new(found.len(), |i: int| key_texts(groups[found[i]].values))
}

/// The keys of all groups that have a row, each once.
#[verifier::spinoff_prover]
proof fn lemma_all_groups(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    table: Tuples,
    rows: Seq<Record>,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    found: Seq<int>,
)
    requires
        by.len() > 0,
        rows_textual(s, cols, by, table, values),
        groups_so(table, by.len(), values, groups),
        rows.to_multiset() == rows_in_turn(table).to_multiset(),
        is_order(found, groups.len()),
    ensures
        all_groups(rows, cells_of(s, cols, by), by.len(), false, keys_in(groups, found)),
{
    hide(members);
    hide(rows_of);
    hide(rows_textual);
    let cells = cells_of(s, cols, by);
    let ks = keys_in(groups, found);
    let of = |k: Seq<Key>| rows_of(ways_of(table, values), table.len(), k);
    assert forall|i: int, j: int| 0 <= i < ks.len() && 0 <= j < ks.len() && i != j implies ks[i]
        != ks[j] by {
        let (g, h) = (found[i], found[j]);
        lemma_key_texts(groups[g].values, by.len());
        lemma_key_texts(groups[h].values, by.len());
        assert(g != h);
        if g < h {
            assert(as_keys(groups[g].values) != as_keys(groups[h].values));
        } else {
            assert(as_keys(groups[h].values) != as_keys(groups[g].values));
        }
    }
    assert forall|k: Seq<Text>| #[trigger]
        ks.contains(k) <==> k.len() == by.len() && members(rows, cells, k, false).len() > 0 by {
        lemma_members_len(rows, rows_in_turn(table), cells, k);
        if ks.contains(k) {
            let i = choose|i: int| 0 <= i < ks.len() && ks[i] == k;
            let g = found[i];
            lemma_key_texts(groups[g].values, by.len());
            lemma_group_members(s, cols, by, table, values, groups, g);
            assert(groups[g].rows.len() > 0);
            assert(rows_at(table, groups[g].rows).len() == groups[g].rows.len());
        }
        if k.len() == by.len() && members(rows, cells, k, false).len() > 0 {
            lemma_rows_at(s, cols, by, table, values, k);
            let key = as_text_keys(k);
            assert(of(key).len() > 0);
            assert(is_there(groups, key));
            let g = choose|g: int|
                0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == key;
            lemma_key_texts(groups[g].values, by.len());
            lemma_same_texts(key_texts(groups[g].values), k);
            lemma_order_has(found, groups.len(), g);
            let i = choose|i: int| 0 <= i < found.len() && found[i] == g;
            assert(ks[i] == k);
        }
    }
}

/// As many rows, in whatever order.
proof fn lemma_members_len(
    a: Seq<Record>,
    b: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    k: Seq<Text>,
)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        members(a, cells, k, false).len() == members(b, cells, k, false).len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    lemma_members_bag(a, b, cells, k);
    let (x, y) = (members(a, cells, k, false), members(b, cells, k, false));
    assert(x.len() == x.to_multiset().len());
    assert(y.len() == y.to_multiset().len());
}

// ---- Their order
/// Upwards, what is missing last, so many times.
pub(in crate::spl) open spec fn upwards(n: nat) -> Seq<(Dir, Place)> {
    Seq::new(n, |i: int| (Dir::Asc, Place::Last))
}

/// By their texts, groups stand as the module's keys do.
proof fn lemma_stands(a: Seq<Text>, b: Seq<Text>, by: Seq<(Dir, Place)>, n: nat)
    requires
        a.len() == b.len(),
        n <= a.len(),
        by == upwards(a.len()),
    ensures
        stands(by, as_text_keys(a), as_text_keys(b), n) == groups_order(
            a.take(n as int),
            b.take(n as int),
            false,
        ),
    decreases n,
{
    let (x, y) = (a.take(n as int), b.take(n as int));
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_stands(a, b, by, m);
        assert(x.drop_last() =~= a.take(m as int));
        assert(y.drop_last() =~= b.take(m as int));
        assert(x.last() == a[m as int] && y.last() == b[m as int]);
        assert(as_text_keys(a)[m as int] == Key::Str(a[m as int]));
        assert(as_text_keys(b)[m as int] == Key::Str(b[m as int]));
        assert(by[m as int] == (Dir::Asc, Place::Last));
    }
}

/// What a row has of the fields after `by`.
pub(in crate::spl) open spec fn key_values(by: Seq<Text>) -> spec_fn(Record) -> Seq<Value> {
    |row: Record| by.map_values(|name: Text| at_name(row, column_of(name)))
}

/// A row's key is that of its group.
proof fn lemma_key_values(
    row: Record,
    by: Seq<Text>,
    asks: Seq<Asked>,
    k: Seq<Text>,
    said: Seq<Value>,
)
    requires
        is_out(row, by, asks, k, said),
        k.len() == by.len(),
    ensures
        as_keys(key_values(by)(row)) == as_text_keys(k),
{
    let v = key_values(by)(row);
    assert forall|i: int| 0 <= i < by.len() implies #[trigger] v[i] == Value::Str(k[i]) by {
        lemma_reads_itself(row, column_of(by[i]));
        assert(cell(row, column_of(by[i])) == Value::Str(k[i]));
    }
    assert(as_keys(v) =~= as_text_keys(k));
}

// ---- One group and its row
/// Whether a row is that of a group of the table.
pub(in crate::spl) open spec fn is_row_of_group(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    table: Tuples,
    g: Group,
    row: Record,
    said: Seq<Value>,
) -> bool {
    &&& said.len() == asks.len()
    &&& is_out(row, by, asks, key_texts(g.values), said)
    &&& forall|j: int|
        0 <= j < asks.len() ==> asks_told(s, cols, asks)(j, table, g.rows, #[trigger] said[j])
}

/// What is said of each aggregate, and of `first`, `last` and `list` in this order of the table.
pub(in crate::spl) open spec fn turned_told(
    s: Searched,
    cols: Layout,
    asks: Seq<Asked>,
    found: Seq<int>,
) -> Told {
    |k: int, table: Tuples, members: Seq<int>, v: Value|
        asks_told(s, cols, asks)(k, table, members, v) && (by_turn(asks[k].function) ==> end_told(
            s,
            cols,
            asks[k].of,
            table,
            members,
            found,
            asks[k].function is Last,
            v,
        )) && (asks[k].function is List ==> list_told(
            s,
            cols,
            asks[k].of,
            table,
            members,
            found,
            v,
        ))
}

/// Whether the cells of `first`, `last` and `list` are Splunk's of the rows of one table.
#[verifier::opaque]
pub(in crate::spl) open spec fn ends_out(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    before: Seq<Record>,
    groups: Seq<Group>,
    rows: Seq<Record>,
) -> bool {
    forall|g: int, j: int|
        0 <= g < groups.len() && 0 <= j < asks.len() && by_order(asks[j].function) ==> in_its_order(
            s,
            cols,
            members(before, cells_of(s, cols, by), key_texts((#[trigger] groups[g]).values), false),
            asks[j],
            at_name(rows[g], column_of((#[trigger] asks[j]).name)),
        )
}

/// Whether a value is what `first`, `last` or `list` gives of some rows in their order.
pub(in crate::spl) open spec fn in_its_order(
    s: Searched,
    cols: Layout,
    rows: Seq<Record>,
    ask: Asked,
    v: Value,
) -> bool {
    if ask.function is List {
        is_list(held_in(s, cols, rows, ask.of), v)
    } else {
        at_end(s, cols, rows, ask.of, ask.function is Last, v)
    }
}

/// A row of the node is one of its group, and its ends are those of the table in the order.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_turned_row(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    aggs: Seq<means::Aggregate>,
    table: Tuples,
    values: spec_fn(Record) -> Seq<Value>,
    found: Seq<int>,
    g: Group,
    row: Record,
)
    requires
        keyed_groups(cols, by, asks),
        is_texts(by.len())(g.values),
        aggs.len() == asks.len(),
        forall|j: int| 0 <= j < asks.len() ==> (#[trigger] aggs[j]).name == column_of(asks[j].name),
        is_group_row(table, columns_of(by), aggs, turned_told(s, cols, asks, found), g, row),
        is_order(found, table.len()),
        rows_textual(s, cols, by, table, values),
        g.rows == rows_of(ways_of(table, values), table.len(), as_keys(g.values)),
    ensures
        is_group_row(table, columns_of(by), aggs, asks_told(s, cols, asks), g, row),
        forall|j: int|
            0 <= j < asks.len() && by_order(asks[j].function) ==> in_its_order(
                s,
                cols,
                members(arranged(table, found), cells_of(s, cols, by), key_texts(g.values), false),
                asks[j],
                at_name(row, column_of((#[trigger] asks[j]).name)),
            ),
{
    hide(at_end);
    hide(members);
    hide(well);
    hide(gives_of);
    hide(held_in);
    hide(crate::told::repeated::rows_of);
    let told = turned_told(s, cols, asks, found);
    let less = asks_told(s, cols, asks);
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> told(k, table, g.rows, #[trigger] said[k])) && row
            == opentide_semantics::value::over(
            opentide_semantics::value::over(
                Seq::empty(),
                crate::told::groups::key_columns(columns_of(by), g.values),
            ),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        );
    assert forall|k: int| 0 <= k < aggs.len() implies less(
        k,
        table,
        g.rows,
        #[trigger] said[k],
    ) by {
        assert(told(k, table, g.rows, said[k]));
    }
    let most = |j: int| texts_found(s, cols, rows_at(table, g.rows), asks[j].of).len();
    assert forall|j: int| 0 <= j < asks.len() implies well(
        cols,
        asks[j],
        #[trigger] said[j],
        most(j),
    ) by {
        assert(less(j, table, g.rows, said[j]));
    }
    lemma_group_cells(cols, by, asks, g.values, said, most);
    assert(Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])) =~= Seq::new(
        asks.len(),
        |j: int| (column_of(asks[j].name), said[j]),
    ));
    let k = key_texts(g.values);
    lemma_key_texts(g.values, by.len());
    assert forall|j: int| 0 <= j < asks.len() && by_order(asks[j].function) implies in_its_order(
        s,
        cols,
        members(arranged(table, found), cells_of(s, cols, by), k, false),
        asks[j],
        at_name(row, column_of((#[trigger] asks[j]).name)),
    ) by {
        assert(told(j, table, g.rows, said[j]));
        lemma_reads_itself(row, column_of(asks[j].name));
        if asks[j].function is List {
            let cells = cells_of(s, cols, by);
            lemma_same_members(table, values, cells, k, table.len());
            assert(rows_in_turn(table).take(table.len() as int) =~= rows_in_turn(table));
            lemma_arranged_bag(table, found);
            lemma_members_bag(arranged(table, found), rows_in_turn(table), cells, k);
            reveal(list_told);
        } else {
            lemma_end_of_group(
                s,
                cols,
                asks[j].of,
                table,
                values,
                cells_of(s, cols, by),
                k,
                found,
                asks[j].function is Last,
                said[j],
            );
        }
    }
}

/// What it holds is what the node gives.
pub(in crate::spl) proof fn lemma_row_of_group(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    aggs: Seq<means::Aggregate>,
    table: Tuples,
    g: Group,
    row: Record,
) -> (said: Seq<Value>)
    requires
        keyed_groups(cols, by, asks),
        is_texts(by.len())(g.values),
        aggs.len() == asks.len(),
        forall|j: int| 0 <= j < asks.len() ==> (#[trigger] aggs[j]).name == column_of(asks[j].name),
        is_group_row(table, columns_of(by), aggs, asks_told(s, cols, asks), g, row),
    ensures
        is_row_of_group(s, cols, by, asks, table, g, row, said),
{
    let told = asks_told(s, cols, asks);
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> told(k, table, g.rows, #[trigger] said[k])) && row
            == opentide_semantics::value::over(
            opentide_semantics::value::over(
                Seq::empty(),
                crate::told::groups::key_columns(columns_of(by), g.values),
            ),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        );
    let most = |j: int| texts_found(s, cols, rows_at(table, g.rows), asks[j].of).len();
    assert forall|j: int| 0 <= j < asks.len() implies well(
        cols,
        asks[j],
        #[trigger] said[j],
        most(j),
    ) by {
        assert(told(j, table, g.rows, said[j]));
    }
    lemma_group_cells(cols, by, asks, g.values, said, most);
    assert(Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])) =~= Seq::new(
        asks.len(),
        |j: int| (column_of(asks[j].name), said[j]),
    ));
    said
}

/// Whether the texts that each aggregate finds are few enough to count.
pub(in crate::spl) open spec fn few_texts(
    s: Searched,
    cols: Layout,
    asks: Seq<Asked>,
    rows: Seq<Record>,
) -> bool {
    forall|j: int|
        0 <= j < asks.len() ==> texts_found(s, cols, rows, (#[trigger] asks[j]).of).len()
            <= most_values()
}

/// Whether what an aggregate reads of the rows of a key is such that it is proved of it.
pub(in crate::spl) open spec fn key_ready(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    ask: Asked,
    rows: Seq<Record>,
    k: Seq<Text>,
) -> bool {
    is_ready(ask, held_in(s, cols, members(rows, cells_of(s, cols, by), k, false), ask.of))
}

/// Whether it is so of every key: each sum has a value in a module.
pub(in crate::spl) open spec fn all_ready(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    rows: Seq<Record>,
) -> bool {
    forall|k: Seq<Text>, j: int|
        0 <= j < asks.len() ==> #[trigger] key_ready(s, cols, by, asks[j], rows, k)
}

/// Some of the rows have no more texts than all.
pub(in crate::spl) proof fn lemma_fewer_texts(
    s: Searched,
    cols: Layout,
    asks: Seq<Asked>,
    table: Tuples,
    rows: Seq<Record>,
    some: Seq<int>,
    j: int,
)
    requires
        few_texts(s, cols, asks, rows),
        rows.to_multiset() == rows_in_turn(table).to_multiset(),
        forall|k: int| 0 <= k < some.len() ==> 0 <= #[trigger] some[k] < table.len(),
        0 <= j < asks.len(),
    ensures
        texts_found(s, cols, rows_at(table, some), asks[j].of).len() <= most_values(),
{
    let of = asks[j].of;
    let (few, all) = (rows_at(table, some), rows);
    let (a, b) = (texts_found(s, cols, few, of), texts_found(s, cols, all, of));
    assert forall|t: Text| a.contains(t) implies b.contains(t) by {
        let ts = texts_in(held_in(s, cols, few, of));
        assert(ts.contains(t));
        lemma_found_in(s, cols, few, of, t);
        let k = choose|k: int| 0 <= k < few.len() && has_text(s, cols, #[trigger] few[k], of, t);
        let row = few[k];
        assert(row == table[some[k]].row);
        assert(rows_in_turn(table)[some[k]] == row);
        vstd::seq_lib::to_multiset_contains(rows, row);
        vstd::seq_lib::to_multiset_contains(rows_in_turn(table), row);
        assert(rows_in_turn(table).contains(row));
        assert(all.contains(row));
        let i = choose|i: int| 0 <= i < all.len() && all[i] == row;
        lemma_found_there(s, cols, all, of, t, i);
    }
    vstd::set_lib::lemma_len_subset(a, b);
}

/// Whether a row has a text of what an aggregate reads.
spec fn has_text(s: Searched, cols: Layout, row: Record, of: Of, t: Text) -> bool {
    texts_in(values_of(read_of(s, cols, row, of))).contains(t)
}

/// A text is of one of the rows.
proof fn lemma_found_in(s: Searched, cols: Layout, rows: Seq<Record>, of: Of, t: Text)
    requires
        texts_in(held_in(s, cols, rows, of)).contains(t),
    ensures
        exists|k: int| 0 <= k < rows.len() && has_text(s, cols, #[trigger] rows[k], of, t),
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        let front = rows.drop_last();
        let more = values_of(read_of(s, cols, rows.last(), of));
        lemma_texts_add(held_in(s, cols, front, of), more);
        let (a, b) = (texts_in(held_in(s, cols, front, of)), texts_in(more));
        let i = choose|i: int| 0 <= i < (a + b).len() && (a + b)[i] == t;
        if i < a.len() {
            assert(a[i] == t);
            lemma_found_in(s, cols, front, of, t);
            let k = choose|k: int|
                0 <= k < front.len() && has_text(s, cols, #[trigger] front[k], of, t);
            assert(rows[k] == front[k]);
        } else {
            assert(b[i - a.len()] == t);
            assert(has_text(s, cols, rows[rows.len() - 1], of, t));
        }
    }
}

/// The texts of the rows, and of one more.
proof fn lemma_texts_last(s: Searched, cols: Layout, rows: Seq<Record>, of: Of)
    requires
        rows.len() > 0,
    ensures
        texts_in(held_in(s, cols, rows, of)) == texts_in(held_in(s, cols, rows.drop_last(), of))
            + texts_in(values_of(read_of(s, cols, rows.last(), of))),
{
    lemma_texts_add(
        held_in(s, cols, rows.drop_last(), of),
        values_of(read_of(s, cols, rows.last(), of)),
    );
}

/// The text of a row is among those of the rows.
#[verifier::spinoff_prover]
proof fn lemma_found_there(s: Searched, cols: Layout, rows: Seq<Record>, of: Of, t: Text, i: int)
    requires
        0 <= i < rows.len(),
        has_text(s, cols, rows[i], of, t),
    ensures
        texts_in(held_in(s, cols, rows, of)).contains(t),
    decreases rows.len(),
{
    hide(held_in);
    hide(texts_in);
    hide(values_of);
    hide(read_of);
    let front = rows.drop_last();
    lemma_texts_last(s, cols, rows, of);
    let a = texts_in(held_in(s, cols, front, of));
    let b = texts_in(values_of(read_of(s, cols, rows.last(), of)));
    if i < front.len() {
        assert(front[i] == rows[i]);
        lemma_found_there(s, cols, front, of, t, i);
        let k = choose|k: int| 0 <= k < a.len() && a[k] == t;
        assert((a + b)[k] == t);
    } else {
        assert(b.contains(t));
        let k = choose|k: int| 0 <= k < b.len() && b[k] == t;
        assert((a + b)[a.len() + k] == t);
    }
}

// ---- The table
/// What the rows of the node are: each is of its group.
pub(in crate::spl) open spec fn are_out(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    table: Tuples,
    groups: Seq<Group>,
    rows: Seq<Record>,
) -> bool {
    &&& rows.len() == groups.len()
    &&& forall|g: int|
        0 <= g < groups.len() ==> has_said(s, cols, by, asks, table, #[trigger] groups[g], rows[g])
}

/// Whether a row is that of a group, whatever the aggregates say.
pub(in crate::spl) open spec fn has_said(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    table: Tuples,
    g: Group,
    row: Record,
) -> bool {
    exists|said: Seq<Value>| is_row_of_group(s, cols, by, asks, table, g, row, said)
}

/// What a row has is what the aggregates of its rows give, and its keys are the group's.
#[verifier::spinoff_prover]
proof fn lemma_has_all(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    after: Layout,
    table: Tuples,
    g: Group,
    row: Record,
    said: Seq<Value>,
    of: Seq<Record>,
)
    requires
        keyed_groups(cols, by, asks),
        grouped_cols(cols, by, asks, after),
        is_row_of_group(s, cols, by, asks, table, g, row, said),
        is_texts(by.len())(g.values),
        of.to_multiset() == rows_at(table, g.rows).to_multiset(),
        forall|j: int|
            0 <= j < asks.len() ==> is_ready(#[trigger] asks[j], held_in(s, cols, of, asks[j].of)),
        forall|j: int|
            0 <= j < asks.len() && by_order(asks[j].function) ==> in_its_order(
                s,
                cols,
                of,
                asks[j],
                at_name(row, column_of((#[trigger] asks[j]).name)),
            ),
    ensures
        has_all(s, cols, of, false, asks, after, row),
        has_keys(after, by, key_texts(g.values), row),
        only_has(after, row, by + names_of(asks)),
{
    hide(gives_of);
    let k = key_texts(g.values);
    assert forall|j: int| 0 <= j < asks.len() implies gives_of(
        s,
        cols,
        of,
        false,
        #[trigger] asks[j],
        at_name(row, place_of(after, asks[j].name)),
    ) by {
        lemma_after_place(cols, by, asks, after, asks[j].name);
        lemma_reads_itself(row, column_of(asks[j].name));
        assert(asks_told(s, cols, asks)(j, table, g.rows, said[j]));
        assert(is_ready(asks[j], held_in(s, cols, of, asks[j].of)));
        lemma_ready_bag(s, cols, of, rows_at(table, g.rows), asks[j]);
        if by_order(asks[j].function) {
            reveal(gives_of);
        } else {
            assert(is_said(cols, asks[j]));
            assert(super::counted_gives::is_unordered(asks[j].function));
            lemma_gives_bag(s, cols, rows_at(table, g.rows), of, asks[j], one(said[j]));
        }
    }
    assert forall|i: int| 0 <= i < by.len() implies super::meaning::terms::text_of(
        at_name(row, place_of(after, #[trigger] by[i])),
    ) == Some(k[i]) by {
        lemma_after_place(cols, by, asks, after, by[i]);
        lemma_reads_itself(row, column_of(by[i]));
        assert(cell(row, column_of(by[i])) == Value::Str(k[i]));
    }
    lemma_only(cols, by, asks, after, row, k, said);
}

/// The name of a field is one of the record.
pub(in crate::spl) proof fn lemma_there(r: Record, i: int)
    requires
        0 <= i < r.len(),
    ensures
        as_map(r).contains_key(r[i].0),
    decreases r.len(),
{
    if i < r.len() - 1 {
        assert(r.drop_last()[i] == r[i]);
        lemma_there(r.drop_last(), i);
    }
}

/// A row has no other field.
#[verifier::spinoff_prover]
proof fn lemma_only(
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    after: Layout,
    row: Record,
    k: Seq<Text>,
    said: Seq<Value>,
)
    requires
        grouped_cols(cols, by, asks, after),
        is_out(row, by, asks, k, said),
    ensures
        only_has(after, row, by + names_of(asks)),
{
    let names = by + names_of(asks);
    lemma_shown(row);
    let seen = shown(row);
    assert forall|i: int| 0 <= i < seen.len() implies exists|j: int|
        0 <= j < names.len() && (#[trigger] seen[i]).0 == place_of(after, #[trigger] names[j]) by {
        let n = seen[i].0;
        lemma_there(seen, i);
        assert(as_map(seen).contains_key(n));
        if exists|j: int| 0 <= j < by.len() && column_of(#[trigger] by[j]) == n {
            let j = choose|j: int| 0 <= j < by.len() && column_of(#[trigger] by[j]) == n;
            lemma_after_place(cols, by, asks, after, by[j]);
            assert(names[j] == by[j]);
        } else {
            assert(exists|j: int| 0 <= j < asks.len() && column_of((#[trigger] asks[j]).name) == n);
            let j = choose|j: int| 0 <= j < asks.len() && column_of((#[trigger] asks[j]).name) == n;
            lemma_after_place(cols, by, asks, after, asks[j].name);
            assert(names[by.len() + j] == asks[j].name);
        }
    }
}

/// The names of the columns.
proof fn lemma_out_names(cols: Layout, by: Seq<Text>, asks: Seq<Asked>, to: Layout)
    requires
        grouped_cols(cols, by, asks, to),
    ensures
        forall|name: Text| #[trigger]
            (by + names_of(asks)).contains(name) <==> to.known.contains_key(name),
        forall|i: int| 0 <= i < by.len() ==> to.known.contains_key(#[trigger] by[i]),
        forall|j: int| 0 <= j < asks.len() ==> to.known.contains_key((#[trigger] asks[j]).name),
{
    let others = names_of(asks);
    let names = by + others;
    assert forall|name: Text| #[trigger] names.contains(name) <==> to.known.contains_key(name) by {
        if by.contains(name) {
            let i = choose|i: int| 0 <= i < by.len() && by[i] == name;
            assert(names[i] == name);
        }
        if others.contains(name) {
            let i = choose|i: int| 0 <= i < others.len() && others[i] == name;
            assert(names[by.len() + i] == name);
        }
        if names.contains(name) {
            let i = choose|i: int| 0 <= i < names.len() && names[i] == name;
            if i < by.len() {
                assert(by[i] == name);
            } else {
                assert(others[i - by.len()] == name);
            }
        }
        assert(to.known.dom().contains(name) <==> by.contains(name) || others.contains(name));
    }
    assert forall|i: int| 0 <= i < by.len() implies to.known.contains_key(#[trigger] by[i]) by {
        assert(names[i] == by[i]);
        assert(names.contains(by[i]));
    }
    assert forall|j: int| 0 <= j < asks.len() implies to.known.contains_key(
        (#[trigger] asks[j]).name,
    ) by {
        assert(names[by.len() + j] == asks[j].name);
        assert(names.contains(asks[j].name));
    }
}

/// Whether each row holds what is known of its columns.
#[verifier::opaque]
spec fn holds_known(to: Layout, rows: Seq<Record>) -> bool {
    forall|i: int, name: Text|
        0 <= i < rows.len() && to.known.contains_key(name) ==> super::meaning::can_hold(
            to.known[name],
            #[trigger] at_name(rows[i], column_of(name)),
        )
}

/// The rows of groups do.
#[verifier::spinoff_prover]
proof fn lemma_holds_known(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    to: Layout,
    table: Tuples,
    groups: Seq<Group>,
    rows: Seq<Record>,
    of: Seq<Record>,
)
    requires
        keyed_groups(cols, by, asks),
        grouped_cols(cols, by, asks, to),
        are_out(s, cols, by, asks, table, groups, rows),
        forall|g: int, j: int|
            0 <= g < groups.len() && 0 <= j < asks.len() ==> texts_found(
                s,
                cols,
                rows_at(table, (#[trigger] groups[g]).rows),
                (#[trigger] asks[j]).of,
            ).len() <= most_values(),
        forall|i: int| 0 <= i < of.len() ==> rows.contains(#[trigger] of[i]),
    ensures
        holds_known(to, of),
{
    hide(texts_found);
    hide(keyed_groups);
    hide(grouped_cols);
    reveal(holds_known);
    assert forall|i: int, name: Text|
        0 <= i < of.len() && to.known.contains_key(name) implies super::meaning::can_hold(
        to.known[name],
        #[trigger] at_name(of[i], column_of(name)),
    ) by {
        let row = of[i];
        let g = choose|g: int| 0 <= g < rows.len() && rows[g] == row;
        assert(has_said(s, cols, by, asks, table, groups[g], rows[g]));
        let said = choose|said: Seq<Value>|
            is_row_of_group(s, cols, by, asks, table, groups[g], rows[g], said);
        let most = |j: int| texts_found(s, cols, rows_at(table, groups[g].rows), asks[j].of).len();
        assert forall|j: int| 0 <= j < asks.len() implies well(
            cols,
            asks[j],
            #[trigger] said[j],
            most(j),
        ) && most(j) <= most_values() by {
            assert(asks_told(s, cols, asks)(j, table, groups[g].rows, said[j]));
            assert(asks[j] == asks[j]);
        }
        lemma_known_cell(cols, by, asks, to, row, key_texts(groups[g].values), said, name, most);
        lemma_reads_itself(row, column_of(name));
    }
}

/// What is known of a column after is what the table says, and its rows hold it.
proof fn lemma_honest_of(cols: Layout, by: Seq<Text>, asks: Seq<Asked>, after: Flow, name: Text)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        grouped_cols(cols, by, asks, after.cols),
        holds_known(after.cols, after.rows),
        after.cols.known.contains_key(name),
    ensures
        known_of(after.cols, name) == after.cols.known[name],
        forall|i: int|
            0 <= i < after.rows.len() ==> super::meaning::can_hold(
                known_of(after.cols, name),
                at_name(#[trigger] after.rows[i], place_of(after.cols, name)),
            ),
{
    hide(super::meaning::can_hold);
    let to = after.cols;
    lemma_after_place(cols, by, asks, to, name);
    assert(to.clock is Column || to.clock is Gone);
    assert(!(name == "_time"@ && to.clock is Gone));
    assert(known_of(to, name) == to.known[name]);
    assert forall|i: int| 0 <= i < after.rows.len() implies super::meaning::can_hold(
        known_of(to, name),
        at_name(#[trigger] after.rows[i], place_of(to, name)),
    ) by {
        reveal(holds_known);
    }
}

/// The columns are known as the meaning allows.
#[verifier::spinoff_prover]
proof fn lemma_layout(cols: Layout, by: Seq<Text>, asks: Seq<Asked>, after: Flow)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        keyed_groups(cols, by, asks),
        grouped_cols(cols, by, asks, after.cols),
        holds_known(after.cols, after.rows),
    ensures
        groups_layout(cols, by, names_of(asks), after),
        asks_honest(cols, asks, after),
{
    hide(super::meaning::can_hold);
    let to = after.cols;
    let names = by + names_of(asks);
    lemma_out_names(cols, by, asks, to);
    assert(to.known.dom() =~= names.to_set().filter(
        |name: Text| !(name == "_time"@ && to.clock is Own),
    )) by {
        assert forall|name: Text|
            to.known.dom().contains(name) <==> #[trigger] names.to_set().contains(name) by {
            assert(names.contains(name) <==> to.known.contains_key(name));
        }
    }
    assert(names.contains("_time"@) <==> to.known.contains_key("_time"@));
    assert forall|i: int| 0 <= i < by.len() implies super::meaning::stages::statistics::honest(
        known_of(to, #[trigger] by[i]),
        known_of(cols, by[i]).kind is Str,
        known_of(cols, by[i]).evaluated,
        after.rows,
        place_of(to, by[i]),
    ) && !known_of(to, by[i]).list by {
        lemma_honest_of(cols, by, asks, after, by[i]);
        assert(known_of(to, by[i]) == key_column(known_of(cols, by[i])));
    }
    assert forall|j: int| 0 <= j < asks.len() implies super::meaning::stages::statistics::honest(
        known_of(to, (#[trigger] asks[j]).name),
        super::meaning::stages::statistics::copies_made_text(cols, asks[j]),
        false,
        after.rows,
        place_of(to, asks[j].name),
    ) by {
        lemma_honest_of(cols, by, asks, after, asks[j].name);
        assert(known_of(to, asks[j].name) == super::counted_said::ask_column(cols, asks[j]));
    }
}

/// Whether a row is Splunk's of a key.
#[verifier::opaque]
spec fn is_of_key(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    after: Layout,
    before: Seq<Record>,
    k: Seq<Text>,
    row: Record,
) -> bool {
    &&& has_all(s, cols, members(before, cells_of(s, cols, by), k, false), false, asks, after, row)
    &&& has_keys(after, by, k, row)
    &&& only_has(after, row, by + names_of(asks))
    &&& as_keys(key_values(by)(row)) == as_text_keys(k)
    &&& k.len() == by.len()
}

/// The row of a group is.
#[verifier::spinoff_prover]
proof fn lemma_of_key(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    after: Layout,
    before: Seq<Record>,
    table: Tuples,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    rows: Seq<Record>,
    g: int,
)
    requires
        keyed_groups(cols, by, asks),
        grouped_cols(cols, by, asks, after),
        before.to_multiset() == rows_in_turn(table).to_multiset(),
        rows_textual(s, cols, by, table, values),
        groups_so(table, by.len(), values, groups),
        are_out(s, cols, by, asks, table, groups, rows),
        all_ready(s, cols, by, asks, before),
        ends_out(s, cols, by, asks, before, groups, rows),
        0 <= g < groups.len(),
    ensures
        is_of_key(s, cols, by, asks, after, before, key_texts(groups[g].values), rows[g]),
{
    hide(members);
    hide(grouped_cols);
    hide(keyed_groups);
    hide(rows_textual);
    hide(groups_so);
    hide(has_all);
    hide(only_has);
    hide(has_keys);
    hide(is_out);
    reveal(is_of_key);
    let cells = cells_of(s, cols, by);
    let k = key_texts(groups[g].values);
    assert(has_said(s, cols, by, asks, table, groups[g], rows[g]));
    let said = choose|said: Seq<Value>|
        is_row_of_group(s, cols, by, asks, table, groups[g], rows[g], said);
    lemma_group_members(s, cols, by, table, values, groups, g);
    lemma_members_bag(before, rows_in_turn(table), cells, k);
    lemma_key_texts(groups[g].values, by.len());
    let of = members(before, cells, k, false);
    assert forall|j: int| 0 <= j < asks.len() implies is_ready(
        #[trigger] asks[j],
        held_in(s, cols, of, asks[j].of),
    ) by {
        assert(key_ready(s, cols, by, asks[j], before, k));
    }
    assert forall|j: int| 0 <= j < asks.len() && by_order(asks[j].function) implies in_its_order(
        s,
        cols,
        of,
        asks[j],
        at_name(rows[g], column_of((#[trigger] asks[j]).name)),
    ) by {
        reveal(ends_out);
        assert(groups[g] == groups[g]);
    }
    lemma_has_all(s, cols, by, asks, after, table, groups[g], rows[g], said, of);
    lemma_key_values(rows[g], by, asks, k, said);
}

/// The rows of the node in the order of their keys are the table that Splunk gives.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_grouped(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    before: Seq<Record>,
    after: Flow,
    table: Tuples,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    out: Tuples,
    found: Seq<int>,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        keyed_groups(cols, by, asks),
        grouped_cols(cols, by, asks, after.cols),
        few_texts(s, cols, asks, before),
        all_ready(s, cols, by, asks, before),
        before.to_multiset() == rows_in_turn(table).to_multiset(),
        rows_textual(s, cols, by, table, values),
        forall|row: Record| (#[trigger] values(row)).len() == by.len(),
        groups_so(table, by.len(), values, groups),
        are_out(s, cols, by, asks, table, groups, rows_in_turn(out)),
        ends_out(s, cols, by, asks, before, groups, rows_in_turn(out)),
        is_order(found, out.len()),
        is_sorted(out, found, upwards(by.len()), key_values(by)),
        after.rows == arranged(out, found),
    ensures
        grouped(
            s,
            cols,
            before,
            cells_of(s, cols, by),
            by,
            asks,
            How { all: false, once: false, chart: false },
            after,
        ),
{
    hide(members);
    hide(held_in);
    hide(grouped_cols);
    hide(keyed_groups);
    hide(rows_textual);
    hide(groups_so);
    hide(is_row_of_group);
    hide(has_all);
    hide(all_groups);
    hide(groups_layout);
    hide(asks_honest);
    hide(only_has);
    hide(has_keys);
    hide(texts_found);
    hide(rows_at);
    hide(all_ready);
    let cells = cells_of(s, cols, by);
    let rows = rows_in_turn(out);
    let ks = keys_in(groups, found);
    assert(out.len() == groups.len());
    lemma_layout_of(s, cols, by, asks, before, after, table, values, groups, rows, out, found);
    assert forall|i: int| 0 <= i < found.len() implies #[trigger] is_of_key(
        s,
        cols,
        by,
        asks,
        after.cols,
        before,
        ks[i],
        after.rows[i],
    ) by {
        assert(after.rows[i] == rows[found[i]]);
        lemma_of_key(s, cols, by, asks, after.cols, before, table, values, groups, rows, found[i]);
    }
    assert(after.rows.len() == found.len());
    assert(after.rows.len() == ks.len());
    if by.len() == 0 {
        assert forall|g: int| 0 <= g < groups.len() implies shown(#[trigger] rows[g]).len() > 0 by {
            assert(has_said(s, cols, by, asks, table, groups[g], rows[g]));
            let said = choose|said: Seq<Value>|
                is_row_of_group(s, cols, by, asks, table, groups[g], rows[g], said);
            lemma_some_shown(s, cols, by, asks, table, groups[g], rows[g], said);
        }
        lemma_one_group(s, cols, by, asks, table, values, groups);
        assert(is_of_key(s, cols, by, asks, after.cols, before, ks[0], after.rows[0]));
        assert(after.rows[0] == rows[found[0]]);
        lemma_grouped_alone(s, cols, by, asks, before, after, ks[0]);
    } else {
        lemma_all_groups(s, cols, by, table, before, values, groups, found);
        lemma_keys_stand(s, cols, by, asks, after, before, ks, out, found);
        lemma_grouped_keys(s, cols, by, asks, before, after, ks);
    }
}

/// The table without keys.
#[verifier::spinoff_prover]
proof fn lemma_grouped_alone(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    before: Seq<Record>,
    after: Flow,
    k: Seq<Text>,
)
    requires
        by.len() == 0,
        after.rows.len() == 1,
        shown(after.rows[0]).len() > 0,
        is_of_key(s, cols, by, asks, after.cols, before, k, after.rows[0]),
        groups_layout(cols, by, names_of(asks), after),
        asks_honest(cols, asks, after),
    ensures
        grouped(
            s,
            cols,
            before,
            cells_of(s, cols, by),
            by,
            asks,
            How { all: false, once: false, chart: false },
            after,
        ),
{
    hide(members);
    hide(has_all);
    hide(only_has);
    hide(has_keys);
    hide(groups_layout);
    hide(asks_honest);
    reveal(is_of_key);
    assert(k =~= Seq::empty());
    lemma_no_key_members(before, cells_of(s, cols, by));
}

/// The table by some keys.
#[verifier::spinoff_prover]
proof fn lemma_grouped_keys(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    before: Seq<Record>,
    after: Flow,
    ks: Seq<Seq<Text>>,
)
    requires
        by.len() > 0,
        ks.len() == after.rows.len(),
        all_groups(before, cells_of(s, cols, by), by.len(), false, ks),
        forall|i: int, j: int|
            0 <= i < j < ks.len() ==> !(groups_order(
                #[trigger] ks[i],
                #[trigger] ks[j],
                false,
            ) is After),
        forall|i: int|
            0 <= i < ks.len() ==> #[trigger] is_of_key(
                s,
                cols,
                by,
                asks,
                after.cols,
                before,
                ks[i],
                after.rows[i],
            ),
        groups_layout(cols, by, names_of(asks), after),
        asks_honest(cols, asks, after),
    ensures
        grouped(
            s,
            cols,
            before,
            cells_of(s, cols, by),
            by,
            asks,
            How { all: false, once: false, chart: false },
            after,
        ),
{
    hide(members);
    hide(has_all);
    hide(only_has);
    hide(has_keys);
    hide(groups_layout);
    hide(asks_honest);
    hide(all_groups);
    hide(groups_order);
    let cells = cells_of(s, cols, by);
    assert forall|i: int| 0 <= i < ks.len() implies has_keys(
        after.cols,
        by,
        #[trigger] ks[i],
        after.rows[i],
    ) && has_all(
        s,
        cols,
        members(before, cells, ks[i], false),
        false,
        asks,
        after.cols,
        after.rows[i],
    ) && only_has(after.cols, after.rows[i], by + names_of(asks)) by {
        reveal(is_of_key);
        assert(is_of_key(s, cols, by, asks, after.cols, before, ks[i], after.rows[i]));
    }
    assert forall|i: int| 0 <= i < after.rows.len() implies only_has(
        after.cols,
        #[trigger] after.rows[i],
        by + names_of(asks),
    ) by {
        assert(ks[i] == ks[i]);
    }
    let how = How { all: false, once: false, chart: false };
    assert(all_groups(before, cells, by.len(), how.once, ks));
    assert(ks.len() == after.rows.len());
    assert(forall|i: int, j: int|
        0 <= i < j < ks.len() ==> !(groups_order(
            #[trigger] ks[i],
            #[trigger] ks[j],
            how.chart,
        ) is After));
    assert(forall|i: int|
        0 <= i < ks.len() ==> has_keys(after.cols, by, #[trigger] ks[i], after.rows[i]) && has_all(
            s,
            cols,
            members(before, cells, ks[i], how.once),
            how.all,
            asks,
            after.cols,
            after.rows[i],
        ));
}

/// The columns of the table, whose rows hold no more texts than they may.
#[verifier::spinoff_prover]
proof fn lemma_layout_of(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    before: Seq<Record>,
    after: Flow,
    table: Tuples,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    rows: Seq<Record>,
    out: Tuples,
    found: Seq<int>,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        keyed_groups(cols, by, asks),
        grouped_cols(cols, by, asks, after.cols),
        few_texts(s, cols, asks, before),
        before.to_multiset() == rows_in_turn(table).to_multiset(),
        groups_so(table, by.len(), values, groups),
        are_out(s, cols, by, asks, table, groups, rows),
        rows == rows_in_turn(out),
        is_order(found, out.len()),
        after.rows == arranged(out, found),
    ensures
        groups_layout(cols, by, names_of(asks), after),
        asks_honest(cols, asks, after),
{
    hide(grouped_cols);
    hide(keyed_groups);
    hide(groups_so);
    hide(is_row_of_group);
    hide(groups_layout);
    hide(asks_honest);
    hide(texts_found);
    assert forall|g: int, j: int| 0 <= g < groups.len() && 0 <= j < asks.len() implies texts_found(
        s,
        cols,
        rows_at(table, (#[trigger] groups[g]).rows),
        (#[trigger] asks[j]).of,
    ).len() <= most_values() by {
        lemma_group_places(table, by.len(), values, groups, g);
        lemma_fewer_texts(s, cols, asks, table, before, groups[g].rows, j);
    }
    assert forall|i: int| 0 <= i < after.rows.len() implies rows.contains(
        #[trigger] after.rows[i],
    ) by {
        assert(after.rows[i] == rows[found[i]]);
    }
    lemma_holds_known(s, cols, by, asks, after.cols, table, groups, rows, after.rows);
    lemma_layout(cols, by, asks, after);
}

/// The keys stand in Splunk's order.
#[verifier::spinoff_prover]
proof fn lemma_keys_stand(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    after: Flow,
    before: Seq<Record>,
    ks: Seq<Seq<Text>>,
    out: Tuples,
    found: Seq<int>,
)
    requires
        ks.len() == found.len(),
        after.rows == arranged(out, found),
        is_order(found, out.len()),
        is_sorted(out, found, upwards(by.len()), key_values(by)),
        forall|i: int|
            0 <= i < found.len() ==> #[trigger] is_of_key(
                s,
                cols,
                by,
                asks,
                after.cols,
                before,
                ks[i],
                after.rows[i],
            ),
    ensures
        forall|i: int, j: int|
            0 <= i < j < ks.len() ==> !(groups_order(
                #[trigger] ks[i],
                #[trigger] ks[j],
                false,
            ) is After),
{
    hide(groups_order);
    hide(stands);
    hide(has_all);
    hide(has_keys);
    hide(only_has);
    let n = by.len();
    assert forall|i: int, j: int| 0 <= i < j < ks.len() implies !(groups_order(
        #[trigger] ks[i],
        #[trigger] ks[j],
        false,
    ) is After) by {
        assert(after.rows[i] == out[found[i]].row && after.rows[j] == out[found[j]].row);
        assert(is_of_key(s, cols, by, asks, after.cols, before, ks[i], after.rows[i]));
        assert(is_of_key(s, cols, by, asks, after.cols, before, ks[j], after.rows[j]));
        reveal(is_of_key);
        lemma_stands(ks[i], ks[j], upwards(n), n);
        assert(ks[i].take(n as int) =~= ks[i]);
        assert(ks[j].take(n as int) =~= ks[j]);
    }
}

/// The rows of a group are rows of the table.
proof fn lemma_group_places(
    table: Tuples,
    n: nat,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    g: int,
)
    requires
        groups_so(table, n, values, groups),
        0 <= g < groups.len(),
    ensures
        forall|k: int|
            0 <= k < groups[g].rows.len() ==> 0 <= #[trigger] groups[g].rows[k] < table.len(),
{
    if !(table.len() == 0 && n == 0) {
        let of = |k: Seq<Key>| rows_of(ways_of(table, values), table.len(), k);
        let key = as_keys(groups[g].values);
        assert(groups[g].rows == of(key));
        crate::told::repeated::lemma_rows_within(ways_of(table, values), table.len(), key);
    }
}

/// The key of a group is of texts, and its rows have no more texts than all.
pub(in crate::spl) proof fn lemma_group_fits(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    table: Tuples,
    before: Seq<Record>,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    g: int,
)
    requires
        few_texts(s, cols, asks, before),
        before.to_multiset() == rows_in_turn(table).to_multiset(),
        groups_so(table, by.len(), values, groups),
        0 <= g < groups.len(),
    ensures
        is_texts(by.len())(groups[g].values),
        forall|j: int|
            0 <= j < asks.len() ==> texts_found(
                s,
                cols,
                rows_at(table, groups[g].rows),
                (#[trigger] asks[j]).of,
            ).len() <= most_values(),
{
    lemma_group_places(table, by.len(), values, groups, g);
    assert forall|j: int| 0 <= j < asks.len() implies texts_found(
        s,
        cols,
        rows_at(table, groups[g].rows),
        (#[trigger] asks[j]).of,
    ).len() <= most_values() by {
        lemma_fewer_texts(s, cols, asks, table, before, groups[g].rows, j);
    }
}

/// Without keys there is one group.
proof fn lemma_one_group(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    table: Tuples,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
)
    requires
        by.len() == 0,
        forall|row: Record| (#[trigger] values(row)).len() == by.len(),
        groups_so(table, by.len(), values, groups),
    ensures
        groups.len() == 1,
{
    if table.len() > 0 {
        let of = |k: Seq<Key>| rows_of(ways_of(table, values), table.len(), k);
        lemma_a_row(table, values, groups, is_texts(0));
        if groups.len() > 1 {
            lemma_key_texts(groups[0].values, 0);
            lemma_key_texts(groups[1].values, 0);
            assert(as_keys(groups[0].values) =~= as_keys(groups[1].values));
        }
    }
}

/// Without keys the row has a field: that of the aggregate that counts.
proof fn lemma_some_shown(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    table: Tuples,
    g: Group,
    row: Record,
    said: Seq<Value>,
)
    requires
        keyed_groups(cols, by, asks),
        by.len() == 0,
        is_row_of_group(s, cols, by, asks, table, g, row, said),
    ensures
        shown(row).len() > 0,
{
    let j = choose|j: int|
        0 <= j < asks.len() && super::counted_said::counts_always((#[trigger] asks[j]).function);
    let n = column_of(asks[j].name);
    assert(asks_told(s, cols, asks)(j, table, g.rows, said[j]));
    assert(cell(row, n) == said[j]);
    lemma_shown(row);
    lemma_column_of(asks[j].name, asks[j].name);
    assert(as_map(shown(row)).contains_key(n));
    if shown(row).len() == 0 {
        assert(as_map(shown(row)) =~= Map::empty());
    }
}

} // verus!
