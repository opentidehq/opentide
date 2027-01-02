//! The groups of a key that stays a time.
//!
//! The node groups `by _time` by the times themselves, and its rows have them as times; Splunk's
//! key is the time's seconds as a text. What is proved: where the texts of the times stand as the
//! times do ([`are_steady`]), the groups of the node are those of the texts, a row for a row
//! ([`lemma_spelled_table`]), in the same order ([`lemma_same_turns`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::Table as Tuples;
use opentide_semantics::keys::{Group, as_keys, choices, lacks, product};
use opentide_semantics::module as means;
use opentide_semantics::value::{
    Key, Order, Record, Text, Value, key, keys, numbers, one, over, texts,
};
use opentide_semantics::words::ListKey;
use vstd::prelude::*;

use super::cells::{cell, is_plain_row};
use super::counted_rows::is_texts;
use super::counted_said::lemma_over_cells;
use super::counted_table::upwards;
use super::held::is_flat;
use super::meaning::terms::text_of;
use crate::told::groups::key_columns;
use crate::told::repeated::{
    Told, are_groups, copies, is_group_row, is_group_table, is_there, rows_of, times_of, ways,
    ways_of,
};
use crate::told::rows::stands;

verus! {

/// A key as Splunk has it: a time is the text of its seconds.
pub(in crate::spl) open spec fn spelled(v: Value) -> Value {
    if v is Time {
        Value::Str(text_of(v)->0)
    } else {
        v
    }
}

/// Each of a key's values so.
pub(in crate::spl) open spec fn spelled_all(k: Seq<Value>) -> Seq<Value> {
    k.map_values(|v: Value| spelled(v))
}

/// Whether keys are so many values, a time where `timed` says so and a text elsewhere, and each
/// of these times one of `of`.
pub(in crate::spl) open spec fn is_clocked(
    n: nat,
    timed: spec_fn(int) -> bool,
    of: spec_fn(int, Value) -> bool,
) -> spec_fn(Seq<Value>) -> bool {
    |k: Seq<Value>|
        k.len() == n && forall|i: int|
            0 <= i < k.len() ==> if timed(i) {
                (#[trigger] k[i]) is Time && of(i, k[i])
            } else {
                k[i] is Str
            }
}

/// Whether the texts of some times stand as the times do.
pub(in crate::spl) open spec fn are_steady(of: spec_fn(int, Value) -> bool) -> bool {
    forall|i: int, a: Value, b: Value| #[trigger]
        of(i, a) && #[trigger] of(i, b) && a is Time && b is Time ==> numbers(a->Time_0, b->Time_0)
            == texts(text_of(a)->0, text_of(b)->0)
}

/// A text stands with itself.
pub(in crate::spl) proof fn lemma_same_text(a: Text)
    ensures
        texts(a, a) is Tied,
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_same_text(a.skip(1));
    }
}

/// Two keys stand as their texts do, and are one where these are.
#[verifier::spinoff_prover]
proof fn lemma_as_spelled(
    n: nat,
    timed: spec_fn(int) -> bool,
    of: spec_fn(int, Value) -> bool,
    a: Seq<Value>,
    b: Seq<Value>,
)
    requires
        are_steady(of),
        is_clocked(n, timed, of)(a),
        is_clocked(n, timed, of)(b),
    ensures
        as_keys(a) == as_keys(b) <==> as_keys(spelled_all(a)) == as_keys(spelled_all(b)),
        forall|i: int|
            0 <= i < n ==> keys(#[trigger] as_keys(a)[i], as_keys(b)[i]) == keys(
                as_keys(spelled_all(a))[i],
                as_keys(spelled_all(b))[i],
            ),
        is_texts(n)(spelled_all(a)),
{
    let (x, y) = (spelled_all(a), spelled_all(b));
    assert forall|i: int| 0 <= i < n implies {
        &&& keys(#[trigger] as_keys(a)[i], as_keys(b)[i]) == keys(as_keys(x)[i], as_keys(y)[i])
        &&& as_keys(a)[i] == as_keys(b)[i] <==> as_keys(x)[i] == as_keys(y)[i]
    } by {
        assert(as_keys(a)[i] == key(a[i]) && as_keys(b)[i] == key(b[i]));
        assert(as_keys(x)[i] == key(x[i]) && as_keys(y)[i] == key(y[i]));
        assert(x[i] == spelled(a[i]) && y[i] == spelled(b[i]));
        if timed(i) {
            assert(of(i, a[i]) && of(i, b[i]));
            let (s, t) = (text_of(a[i])->0, text_of(b[i])->0);
            if s == t {
                lemma_same_text(s);
            }
            assert(numbers(a[i]->Time_0, b[i]->Time_0) == texts(s, t));
        }
    }
    if as_keys(a) == as_keys(b) {
        assert(as_keys(x) =~= as_keys(y)) by {
            assert forall|i: int| 0 <= i < n implies as_keys(x)[i] == as_keys(y)[i] by {
                assert(as_keys(a)[i] == as_keys(b)[i]);
            }
        }
    }
    if as_keys(x) == as_keys(y) {
        assert(as_keys(a) =~= as_keys(b));
    }
    assert forall|i: int| 0 <= i < n implies (#[trigger] x[i]) is Str by {
        assert(a[i] == a[i]);
    }
}

// ---- The ways of a row
/// What is made of each member of some lists is made of each of them together.
proof fn lemma_flatten_each<A, B>(of: Seq<Seq<A>>, f: spec_fn(A) -> B)
    ensures
        of.map_values(|s: Seq<A>| s.map_values(f)).flatten() == of.flatten().map_values(f),
    decreases of.len(),
{
    let all = of.map_values(|s: Seq<A>| s.map_values(f));
    if of.len() == 0 {
        assert(all.flatten() =~= of.flatten().map_values(f));
    } else {
        lemma_flatten_each(of.drop_first(), f);
        assert(all.drop_first() =~= of.drop_first().map_values(|s: Seq<A>| s.map_values(f)));
        assert(all.first() == of.first().map_values(f));
        assert(all.flatten() =~= of.flatten().map_values(f));
    }
}

/// Each way to take one value of every column, spelled.
proof fn lemma_product_spelled(columns: Seq<Seq<Value>>)
    ensures
        product(columns.map_values(|c: Seq<Value>| spelled_all(c))) == product(columns).map_values(
            |k: Seq<Value>| spelled_all(k),
        ),
    decreases columns.len(),
{
    let tell = |k: Seq<Value>| spelled_all(k);
    let more = columns.map_values(tell);
    if columns.len() == 0 {
        assert(spelled_all(Seq::empty()) =~= Seq::empty());
        assert(product(more) =~= product(columns).map_values(tell));
    } else {
        let (front, last) = (product(columns.drop_last()), columns.last());
        lemma_product_spelled(columns.drop_last());
        assert(more.drop_last() =~= columns.drop_last().map_values(tell));
        assert(more.last() == spelled_all(last));
        let of = front.map_values(|k: Seq<Value>| last.map_values(|v: Value| k.push(v)));
        let to = front.map_values(tell).map_values(
            |k: Seq<Value>| spelled_all(last).map_values(|v: Value| k.push(v)),
        );
        assert(to =~= of.map_values(|s: Seq<Seq<Value>>| s.map_values(tell))) by {
            assert forall|i: int| 0 <= i < to.len() implies to[i] == of.map_values(
                |s: Seq<Seq<Value>>| s.map_values(tell),
            )[i] by {
                assert forall|j: int| 0 <= j < last.len() implies spelled_all(front[i]).push(
                    spelled(#[trigger] last[j]),
                ) == spelled_all(front[i].push(last[j])) by {
                    assert(spelled_all(front[i]).push(spelled(last[j])) =~= spelled_all(
                        front[i].push(last[j]),
                    ));
                }
                assert(to[i] =~= of[i].map_values(tell));
            }
        }
        lemma_flatten_each(of, tell);
    }
}

/// What is left out of some keys is left out of them spelled.
proof fn lemma_kept_spelled(all: Seq<Seq<Value>>)
    ensures
        all.map_values(|k: Seq<Value>| spelled_all(k)).filter(|k: Seq<Value>| !lacks(k))
            == all.filter(|k: Seq<Value>| !lacks(k)).map_values(|k: Seq<Value>| spelled_all(k)),
    decreases all.len(),
{
    reveal(Seq::filter);
    let tell = |k: Seq<Value>| spelled_all(k);
    let keep = |k: Seq<Value>| !lacks(k);
    let more = all.map_values(tell);
    if all.len() == 0 {
        assert(more.filter(keep) =~= all.filter(keep).map_values(tell));
    } else {
        let k = all.last();
        lemma_kept_spelled(all.drop_last());
        assert(more.drop_last() =~= all.drop_last().map_values(tell));
        assert(more.last() == spelled_all(k));
        assert(lacks(k) <==> lacks(spelled_all(k))) by {
            if lacks(k) {
                let i = choose|i: int| 0 <= i < k.len() && (#[trigger] k[i]) is Missing;
                assert(spelled_all(k)[i] is Missing);
            }
            if lacks(spelled_all(k)) {
                let i = choose|i: int|
                    0 <= i < k.len() && (#[trigger] spelled_all(k)[i]) is Missing;
                assert(k[i] is Missing);
            }
        }
        assert(more.filter(keep) =~= all.filter(keep).map_values(tell));
    }
}

/// Whether the keys of a row, and what is read of them as texts, are of the same values: one
/// time or nothing, or what has no time.
pub(in crate::spl) open spec fn spells(mine: Seq<Value>, theirs: Seq<Value>) -> bool {
    &&& mine.len() == theirs.len()
    &&& forall|i: int|
        0 <= i < mine.len() ==> choices(theirs[i], ListKey::Every) == spelled_all(
            choices(#[trigger] mine[i], ListKey::Every),
        )
}

/// The ways of such a row.
proof fn lemma_ways_spelled(mine: Seq<Value>, theirs: Seq<Value>)
    requires
        spells(mine, theirs),
    ensures
        ways(theirs) == ways(mine).map_values(|k: Seq<Value>| spelled_all(k)),
{
    let a = mine.map_values(|v: Value| choices(v, ListKey::Every));
    let b = theirs.map_values(|v: Value| choices(v, ListKey::Every));
    assert(b =~= a.map_values(|c: Seq<Value>| spelled_all(c))) by {
        assert forall|i: int| 0 <= i < b.len() implies #[trigger] b[i] == spelled_all(a[i]) by {
            assert(mine[i] == mine[i]);
        }
    }
    lemma_product_spelled(a);
    lemma_kept_spelled(product(a));
}

/// A key is there as often as its texts are.
proof fn lemma_times_spelled(
    n: nat,
    timed: spec_fn(int) -> bool,
    of: spec_fn(int, Value) -> bool,
    all: Seq<Seq<Value>>,
    k: Seq<Value>,
)
    requires
        are_steady(of),
        is_clocked(n, timed, of)(k),
        forall|j: int| 0 <= j < all.len() ==> is_clocked(n, timed, of)(#[trigger] all[j]),
    ensures
        times_of(all.map_values(|k: Seq<Value>| spelled_all(k)), as_keys(spelled_all(k)))
            == times_of(all, as_keys(k)),
    decreases all.len(),
{
    let more = all.map_values(|k: Seq<Value>| spelled_all(k));
    if all.len() > 0 {
        let last = all[all.len() - 1];
        assert forall|j: int| 0 <= j < all.len() - 1 implies is_clocked(n, timed, of)(
            #[trigger] all.drop_last()[j],
        ) by {
            assert(all.drop_last()[j] == all[j]);
        }
        lemma_times_spelled(n, timed, of, all.drop_last(), k);
        assert(more.drop_last() =~= all.drop_last().map_values(|k: Seq<Value>| spelled_all(k)));
        assert(more.last() == spelled_all(last));
        lemma_as_spelled(n, timed, of, last, k);
    }
}

// ---- The groups of a table
/// Whether the node's keys of a table and their texts are so, each of its rows' keys `is_clocked`.
pub(in crate::spl) open spec fn table_spelled(
    n: nat,
    timed: spec_fn(int) -> bool,
    of: spec_fn(int, Value) -> bool,
    table: Tuples,
    mine: spec_fn(Record) -> Seq<Value>,
    theirs: spec_fn(Record) -> Seq<Value>,
) -> bool {
    &&& are_steady(of)
    &&& forall|i: int|
        0 <= i < table.len() ==> spells(mine((#[trigger] table[i]).row), theirs(table[i].row))
    &&& forall|i: int, j: int|
        0 <= i < table.len() && 0 <= j < ways(mine(table[i].row)).len() ==> is_clocked(
            n,
            timed,
            of,
        )(#[trigger] ways(mine((#[trigger] table[i]).row))[j])
}

/// The rows of a key are those of its texts.
proof fn lemma_rows_spelled(
    n: nat,
    timed: spec_fn(int) -> bool,
    of: spec_fn(int, Value) -> bool,
    table: Tuples,
    mine: spec_fn(Record) -> Seq<Value>,
    theirs: spec_fn(Record) -> Seq<Value>,
    k: Seq<Value>,
    m: nat,
)
    requires
        table_spelled(n, timed, of, table, mine, theirs),
        is_clocked(n, timed, of)(k),
        m <= table.len(),
    ensures
        rows_of(ways_of(table, theirs), m, as_keys(spelled_all(k))) == rows_of(
            ways_of(table, mine),
            m,
            as_keys(k),
        ),
    decreases m,
{
    if m > 0 {
        let i = m - 1;
        lemma_rows_spelled(n, timed, of, table, mine, theirs, k, i as nat);
        let row = table[i].row;
        lemma_ways_spelled(mine(row), theirs(row));
        lemma_times_spelled(n, timed, of, ways(mine(row)), k);
    }
}

/// A key that has a row is one of its ways.
proof fn lemma_way_there(all: Seq<Seq<Value>>, k: Seq<Key>) -> (j: int)
    requires
        times_of(all, k) > 0,
    ensures
        0 <= j < all.len(),
        as_keys(all[j]) == k,
    decreases all.len(),
{
    if as_keys(all.last()) == k {
        all.len() - 1
    } else {
        let j = lemma_way_there(all.drop_last(), k);
        assert(all.drop_last()[j] == all[j]);
        j
    }
}

/// The row that has a key.
proof fn lemma_row_there(of: spec_fn(int) -> Seq<Seq<Value>>, m: nat, k: Seq<Key>) -> (r: (
    int,
    int,
))
    requires
        rows_of(of, m, k).len() > 0,
    ensures
        0 <= r.0 < m,
        0 <= r.1 < of(r.0).len(),
        as_keys(of(r.0)[r.1]) == k,
    decreases m,
{
    let i = (m - 1) as nat;
    if rows_of(of, i, k).len() > 0 {
        lemma_row_there(of, i, k)
    } else {
        (m - 1, lemma_way_there(of(m - 1), k))
    }
}

/// A group with its key spelled.
pub(in crate::spl) open spec fn spelled_group(g: Group) -> Group {
    Group { values: spelled_all(g.values), rows: g.rows }
}

/// The groups of the times are those of their texts.
#[verifier::spinoff_prover]
proof fn lemma_groups_spelled(
    n: nat,
    timed: spec_fn(int) -> bool,
    of: spec_fn(int, Value) -> bool,
    table: Tuples,
    mine: spec_fn(Record) -> Seq<Value>,
    theirs: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
)
    requires
        table_spelled(n, timed, of, table, mine, theirs),
        are_groups(
            groups,
            |k: Seq<Key>| rows_of(ways_of(table, mine), table.len(), k),
            is_clocked(n, timed, of),
        ),
    ensures
        are_groups(
            groups.map_values(|g: Group| spelled_group(g)),
            |k: Seq<Key>| rows_of(ways_of(table, theirs), table.len(), k),
            is_texts(n),
        ),
{
    hide(is_clocked);
    hide(is_texts);
    let fine = is_clocked(n, timed, of);
    let (a, b) = (
        |k: Seq<Key>| rows_of(ways_of(table, mine), table.len(), k),
        |k: Seq<Key>| rows_of(ways_of(table, theirs), table.len(), k),
    );
    let more = groups.map_values(|g: Group| spelled_group(g));
    assert forall|g: int| 0 <= g < more.len() implies is_texts(n)((#[trigger] more[g]).values)
        && more[g].rows.len() > 0 && more[g].rows == b(as_keys(more[g].values)) by {
        let k = groups[g].values;
        assert(fine(k));
        lemma_as_spelled(n, timed, of, k, k);
        lemma_rows_spelled(n, timed, of, table, mine, theirs, k, table.len());
    }
    assert forall|g: int, h: int| 0 <= g < h < more.len() implies as_keys(
        (#[trigger] more[g]).values,
    ) != as_keys((#[trigger] more[h]).values) by {
        assert(fine(groups[g].values) && fine(groups[h].values));
        lemma_as_spelled(n, timed, of, groups[g].values, groups[h].values);
    }
    assert forall|k: Seq<Key>| (#[trigger] b(k)).len() > 0 implies is_there(more, k) by {
        let (i, j) = lemma_row_there(ways_of(table, theirs), table.len(), k);
        let row = table[i].row;
        lemma_ways_spelled(mine(row), theirs(row));
        let w = ways(mine(row))[j];
        assert(fine(w));
        assert(ways(theirs(row))[j] == spelled_all(w));
        lemma_rows_spelled(n, timed, of, table, mine, theirs, w, table.len());
        assert(a(as_keys(w)).len() > 0);
        assert(is_there(groups, as_keys(w)));
        let g = choose|g: int|
            0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(w);
        lemma_as_spelled(n, timed, of, groups[g].values, w);
        assert(as_keys(more[g].values) == k);
    }
}

// ---- The rows of the groups
/// Whether two rows are of one group: in the columns of the keys one has the text of the
/// other's time, and elsewhere they have the same.
pub(in crate::spl) open spec fn are_twins(names: Seq<Text>, row: Record, other: Record) -> bool {
    &&& is_plain_row(row) && is_plain_row(other)
    &&& forall|i: int|
        0 <= i < names.len() ==> cell(other, #[trigger] names[i]) == spelled(cell(row, names[i]))
    &&& forall|i: int|
        0 <= i < names.len() ==> cell(row, #[trigger] names[i]) is Str || cell(
            row,
            names[i],
        ) is Time
    &&& forall|n: Text| !names.contains(n) ==> #[trigger] cell(row, n) == cell(other, n)
}

/// What each aggregate says of a group in its row.
spec fn said_of(
    table: Tuples,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    told: Told,
    g: Group,
    row: Record,
) -> Seq<Value> {
    choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> told(k, table, g.rows, #[trigger] said[k])) && row == over(
            over(Seq::empty(), key_columns(names, g.values)),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        )
}

/// The same row with its key spelled.
spec fn spelled_row(
    table: Tuples,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    told: Told,
    g: Group,
    row: Record,
) -> Record {
    let said = said_of(table, names, aggs, told, g, row);
    over(
        over(Seq::empty(), key_columns(names, spelled_all(g.values))),
        Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
    )
}

/// The cells of the first columns of a row of a group.
proof fn lemma_first_cells(names: Seq<Text>, k: Seq<Value>)
    requires
        names.no_duplicates(),
        k.len() == names.len(),
        forall|i: int| 0 <= i < k.len() ==> (#[trigger] k[i]) is Str || k[i] is Time,
    ensures
        is_plain_row(over(Seq::empty(), key_columns(names, k))),
        forall|i: int|
            0 <= i < names.len() ==> cell(
                over(Seq::empty(), key_columns(names, k)),
                #[trigger] names[i],
            ) == k[i],
        forall|n: Text|
            !names.contains(n) ==> #[trigger] cell(
                over(Seq::empty(), key_columns(names, k)),
                n,
            ) is Missing,
{
    let first = key_columns(names, k);
    let none = Seq::<(Text, Value)>::empty();
    assert(is_plain_row(none)) by {
        assert(opentide_semantics::env::as_map(none) =~= Map::empty());
    }
    assert forall|i: int| 0 <= i < first.len() implies (#[trigger] first[i]).0 == names[i]
        && first[i].1 == k[i] && is_flat(one(first[i].1)) by {
        assert(k[i] is Str || k[i] is Time);
    }
    lemma_over_cells(none, first);
    assert forall|i: int| 0 <= i < names.len() implies cell(over(none, first), #[trigger] names[i])
        == k[i] by {
        assert(first[i].0 == names[i]);
    }
    assert forall|n: Text| !names.contains(n) implies #[trigger] cell(
        over(none, first),
        n,
    ) is Missing by {
        assert(cell(over(none, first), n) == cell(none, n));
        assert(opentide_semantics::env::as_map(none) =~= Map::empty());
    }
}

/// The two rows of a group are twins.
#[verifier::spinoff_prover]
proof fn lemma_twins(
    table: Tuples,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    told: Told,
    g: Group,
    row: Record,
)
    requires
        is_group_row(table, names, aggs, told, g, row),
        names.no_duplicates(),
        g.values.len() == names.len(),
        forall|i: int|
            0 <= i < names.len() ==> (#[trigger] g.values[i]) is Str || g.values[i] is Time,
        forall|i: int, j: int|
            0 <= i < j < aggs.len() ==> (#[trigger] aggs[i]).name != (#[trigger] aggs[j]).name,
        forall|j: int| 0 <= j < aggs.len() ==> !names.contains((#[trigger] aggs[j]).name),
        forall|j: int, v: Value|
            0 <= j < aggs.len() && #[trigger] told(j, table, g.rows, v) ==> is_flat(one(v)),
    ensures
        ({
            let other = spelled_row(table, names, aggs, told, g, row);
            &&& are_twins(names, row, other)
            &&& is_group_row(table, names, aggs, told, spelled_group(g), other)
            &&& forall|i: int|
                0 <= i < names.len() ==> cell(row, #[trigger] names[i]) == g.values[i]
        }),
{
    let said = said_of(table, names, aggs, told, g, row);
    let more = Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k]));
    let other = spelled_row(table, names, aggs, told, g, row);
    let k = spelled_all(g.values);
    assert(said.len() == aggs.len());
    assert forall|i: int| 0 <= i < k.len() implies (#[trigger] k[i]) is Str || k[i] is Time by {
        assert(g.values[i] is Str || g.values[i] is Time);
    }
    lemma_first_cells(names, g.values);
    lemma_first_cells(names, k);
    assert forall|i: int| 0 <= i < more.len() implies is_flat(one((#[trigger] more[i]).1)) by {
        assert(told(i, table, g.rows, said[i]));
    }
    assert forall|i: int, j: int| 0 <= i < j < more.len() implies (#[trigger] more[i]).0 != (
    #[trigger] more[j]).0 by {
        assert(aggs[i].name != aggs[j].name);
    }
    let (a, b) = (
        over(Seq::empty(), key_columns(names, g.values)),
        over(Seq::empty(), key_columns(names, k)),
    );
    lemma_over_cells(a, more);
    lemma_over_cells(b, more);
    assert forall|i: int| 0 <= i < names.len() implies cell(row, #[trigger] names[i]) == g.values[i]
        && cell(other, names[i]) == k[i] by {
        assert forall|j: int| 0 <= j < more.len() implies (#[trigger] more[j]).0 != names[i] by {
            assert(!names.contains(aggs[j].name));
        }
        assert(cell(over(a, more), names[i]) == cell(a, names[i]));
        assert(cell(over(b, more), names[i]) == cell(b, names[i]));
    }
    assert forall|n: Text| !names.contains(n) implies #[trigger] cell(row, n) == cell(other, n) by {
        if exists|j: int| 0 <= j < more.len() && (#[trigger] more[j]).0 == n {
            let j = choose|j: int| 0 <= j < more.len() && (#[trigger] more[j]).0 == n;
            assert(cell(over(a, more), more[j].0) == more[j].1);
            assert(cell(over(b, more), more[j].0) == more[j].1);
        } else {
            assert(cell(over(a, more), n) == cell(a, n));
            assert(cell(over(b, more), n) == cell(b, n));
        }
    }
    assert(said.len() == said.len());
}

/// What is asked of two tables of groups, one with the times and one with their texts.
pub(in crate::spl) open spec fn are_twin_tables(
    names: Seq<Text>,
    fine: spec_fn(Seq<Value>) -> bool,
    out: Tuples,
    other: Tuples,
) -> bool {
    &&& out.len() == other.len()
    &&& forall|i: int|
        0 <= i < out.len() ==> are_twins(names, (#[trigger] out[i]).row, other[i].row) && fine(
            Seq::new(names.len(), |k: int| cell(out[i].row, names[k])),
        )
}

/// The table of the groups of the times is that of the texts, each time read as its text.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_spelled_table(
    names: Seq<Text>,
    timed: spec_fn(int) -> bool,
    of: spec_fn(int, Value) -> bool,
    table: Tuples,
    aggs: Seq<means::Aggregate>,
    mine: spec_fn(Record) -> Seq<Value>,
    theirs: spec_fn(Record) -> Seq<Value>,
    told: Told,
    one_row: bool,
    out: Tuples,
) -> (other: Tuples)
    requires
        names.len() > 0,
        names.no_duplicates(),
        table_spelled(names.len(), timed, of, table, mine, theirs),
        is_group_table(
            table,
            names,
            aggs,
            mine,
            told,
            one_row,
            is_clocked(names.len(), timed, of),
            out,
        ),
        forall|i: int, j: int|
            0 <= i < j < aggs.len() ==> (#[trigger] aggs[i]).name != (#[trigger] aggs[j]).name,
        forall|j: int| 0 <= j < aggs.len() ==> !names.contains((#[trigger] aggs[j]).name),
        forall|j: int, members: Seq<int>, v: Value|
            0 <= j < aggs.len() && #[trigger] told(j, table, members, v) ==> is_flat(one(v)),
    ensures
        is_group_table(table, names, aggs, theirs, told, one_row, is_texts(names.len()), other),
        are_twin_tables(names, is_clocked(names.len(), timed, of), out, other),
{
    hide(are_twins);
    hide(table_spelled);
    hide(is_group_row);
    let n = names.len();
    let fine = is_clocked(n, timed, of);
    let groups = choose|groups: Seq<Group>|
        #![trigger groups.len()]
        out.len() == groups.len() && are_groups(
            groups,
            |k: Seq<Key>| rows_of(ways_of(table, mine), table.len(), k),
            fine,
        ) && forall|g: int|
            0 <= g < groups.len() ==> is_group_row(
                table,
                names,
                aggs,
                told,
                groups[g],
                (#[trigger] out[g]).row,
            );
    let more = groups.map_values(|g: Group| spelled_group(g));
    let other = Seq::new(
        out.len(),
        |g: int|
            opentide_semantics::env::Tuple {
                row: spelled_row(table, names, aggs, told, groups[g], out[g].row),
                behind: out[g].behind,
            },
    );
    lemma_groups_spelled(n, timed, of, table, mine, theirs, groups);
    assert forall|i: int| 0 <= i < out.len() implies {
        &&& are_twins(names, (#[trigger] out[i]).row, other[i].row)
        &&& is_group_row(table, names, aggs, told, more[i], other[i].row)
        &&& fine(Seq::new(names.len(), |k: int| cell(out[i].row, names[k])))
    } by {
        let k = groups[i].values;
        assert(fine(groups[i].values));
        assert forall|c: int| 0 <= c < names.len() implies (#[trigger] k[c]) is Str
            || k[c] is Time by {}
        lemma_twins(table, names, aggs, told, groups[i], out[i].row);
        assert(Seq::new(names.len(), |k: int| cell(out[i].row, names[k])) =~= k);
    }
    assert forall|g: int| 0 <= g < more.len() implies is_group_row(
        table,
        names,
        aggs,
        told,
        more[g],
        (#[trigger] other[g]).row,
    ) by {
        assert(out[g] == out[g]);
    }
    assert(more.len() == other.len());
    other
}

// ---- Their order
/// Two keys stand as their texts do.
pub(in crate::spl) proof fn lemma_stands_spelled(
    n: nat,
    timed: spec_fn(int) -> bool,
    of: spec_fn(int, Value) -> bool,
    a: Seq<Value>,
    b: Seq<Value>,
    m: nat,
)
    requires
        are_steady(of),
        is_clocked(n, timed, of)(a),
        is_clocked(n, timed, of)(b),
        m <= n,
    ensures
        stands(upwards(n), as_keys(a), as_keys(b), m) == stands(
            upwards(n),
            as_keys(spelled_all(a)),
            as_keys(spelled_all(b)),
            m,
        ),
    decreases m,
{
    if m > 0 {
        let i = m - 1;
        lemma_stands_spelled(n, timed, of, a, b, i as nat);
        lemma_as_spelled(n, timed, of, a, b);
        assert(as_keys(a)[i] == key(a[i]) && as_keys(b)[i] == key(b[i]));
        assert(as_keys(spelled_all(a))[i] == key(spelled(a[i])));
        assert(as_keys(spelled_all(b))[i] == key(spelled(b[i])));
        assert(keys(as_keys(a)[i], as_keys(b)[i]) == keys(
            as_keys(spelled_all(a))[i],
            as_keys(spelled_all(b))[i],
        ));
    }
}

} // verus!
