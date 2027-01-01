//! What a `group` gives whose keys count a row once for each time it has the key, and what an
//! aggregate says that reads each value of a list.
//!
//! What is proved: the rows of a group are those of its key, in the table's order, a row as often
//! as it has the key ([`rows_of`]); every key that a row has is a group's, once
//! ([`lemma_repeated_groups`]); and what an aggregate reads of a group's rows is, in some order,
//! the values that they have ([`read_of`], [`lemma_reads_each`]).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{
    AggregateOf, Item, aggregate, aggregated, by_row, items_of, own_scope, rows_in, values_in_turn,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Env, Fate, Site, Table, Tuple, behind, each, each_row, shuffled, taken, taken_if,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::group_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{present, sorted};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{
    By, Group, Groups, KeyedBy, RowKey, as_keys, choices, different_keys, grouped_by, joined_by,
    lacks, passing, place_of, places, product, read_all, row_keys, with_row,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{keyed, pred, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Record, key, keys, listed, one, over, turned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{ListKey, MissingKey, OnEmpty};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::groups::{group_step, key_columns, lemma_group_steps, lemma_passed};
#[cfg(verus_keep_ghost)]
use super::pending::order::{lemma_map_multiset, lemma_shuffled_multiset};
#[cfg(verus_keep_ghost)]
use super::rows::{lemma_placed_slot, lemma_places_order, slot, within};
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

// ---- The rows of a key
/// How many of some keys are this one.
pub open spec fn times_of(of: Seq<Seq<Value>>, k: Seq<Key>) -> nat
    decreases of.len(),
{
    if of.len() == 0 {
        0
    } else {
        times_of(of.drop_last(), k) + if as_keys(of.last()) == k {
            1nat
        } else {
            0
        }
    }
}

/// A number, so many times.
pub open spec fn copies(n: nat, x: int) -> Seq<int> {
    Seq::new(n, |i: int| x)
}

/// The numbers of the first `n` rows that have a key, each as often as it has it.
pub open spec fn rows_of(keys: spec_fn(int) -> Seq<Seq<Value>>, n: nat, k: Seq<Key>) -> Seq<int>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        rows_of(keys, (n - 1) as nat, k) + copies(times_of(keys(n - 1), k), n - 1)
    }
}

/// Whether one of some groups has this key.
pub open spec fn is_there(groups: Seq<Group>, k: Seq<Key>) -> bool {
    exists|g: int| 0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == k
}

/// Whether these are the groups of the keys that have a row, `of` being the rows of a key: each
/// once, with values of which `good` holds.
pub open spec fn are_groups(
    groups: Seq<Group>,
    of: spec_fn(Seq<Key>) -> Seq<int>,
    good: spec_fn(Seq<Value>) -> bool,
) -> bool {
    &&& forall|g: int|
        0 <= g < groups.len() ==> good((#[trigger] groups[g]).values) && groups[g].rows.len() > 0
            && groups[g].rows == of(as_keys(groups[g].values))
    &&& forall|g: int, h: int|
        0 <= g < h < groups.len() ==> as_keys((#[trigger] groups[g]).values) != as_keys(
            (#[trigger] groups[h]).values,
        )
    &&& forall|k: Seq<Key>| (#[trigger] of(k)).len() > 0 ==> is_there(groups, k)
}

/// One more row of the last group's key.
#[verifier::spinoff_prover]
proof fn lemma_joins_last(
    groups: Seq<Group>,
    of: spec_fn(Seq<Key>) -> Seq<int>,
    more: spec_fn(Seq<Key>) -> Seq<int>,
    good: spec_fn(Seq<Value>) -> bool,
    row: int,
)
    requires
        are_groups(groups, of, good),
        groups.len() > 0,
        forall|k: Seq<Key>| #[trigger]
            more(k) == if k == as_keys(groups.last().values) {
                of(k).push(row)
            } else {
                of(k)
            },
    ensures
        are_groups(
            groups.drop_last().push(Group { rows: groups.last().rows.push(row), ..groups.last() }),
            more,
            good,
        ),
{
    let last = groups.last();
    let n = groups.len() - 1;
    let key = as_keys(last.values);
    let out = groups.drop_last().push(Group { rows: last.rows.push(row), ..last });
    assert(last == groups[n]);
    assert forall|g: int| 0 <= g < out.len() implies (#[trigger] out[g]).values
        == groups[g].values by {}
    assert forall|k: Seq<Key>| (#[trigger] more(k)).len() > 0 implies is_there(out, k) by {
        if k == key {
            assert(as_keys(out[n].values) == k);
        } else {
            assert(of(k).len() > 0);
            let g = choose|g: int|
                0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == k;
            assert(as_keys(out[g].values) == k);
        }
    }
    assert forall|g: int| 0 <= g < out.len() implies good((#[trigger] out[g]).values)
        && out[g].rows.len() > 0 && out[g].rows == more(as_keys(out[g].values)) by {
        if g < n {
            assert(out[g] == groups[g]);
            assert(as_keys(groups[g].values) != as_keys(groups[n].values));
        }
    }
    assert forall|g: int, h: int| 0 <= g < h < out.len() implies as_keys((#[trigger] out[g]).values)
        != as_keys((#[trigger] out[h]).values) by {
        assert(as_keys(groups[g].values) != as_keys(groups[h].values));
    }
}

/// The rows of each key but one.
spec fn but(of: spec_fn(Seq<Key>) -> Seq<int>, own: Seq<Key>) -> spec_fn(Seq<Key>) -> Seq<int> {
    |k: Seq<Key>|
        if k == own {
            Seq::<int>::empty()
        } else {
            of(k)
        }
}

/// The groups without the last one.
proof fn lemma_groups_but(
    groups: Seq<Group>,
    of: spec_fn(Seq<Key>) -> Seq<int>,
    good: spec_fn(Seq<Value>) -> bool,
)
    requires
        are_groups(groups, of, good),
        groups.len() > 0,
    ensures
        are_groups(groups.drop_last(), but(of, as_keys(groups.last().values)), good),
{
    let front = groups.drop_last();
    let own = as_keys(groups.last().values);
    let less = but(of, own);
    let n = groups.len() - 1;
    assert forall|g: int| 0 <= g < front.len() implies good((#[trigger] front[g]).values)
        && front[g].rows.len() > 0 && front[g].rows == less(as_keys(front[g].values)) by {
        assert(front[g] == groups[g]);
        assert(as_keys(groups[g].values) != as_keys(groups[n].values));
    }
    assert forall|k: Seq<Key>| (#[trigger] less(k)).len() > 0 implies is_there(front, k) by {
        assert(of(k).len() > 0);
        let g = choose|g: int| 0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == k;
        assert(front[g] == groups[g]);
    }
}

/// The last one back.
#[verifier::spinoff_prover]
proof fn lemma_groups_and(
    rest: Seq<Group>,
    last: Group,
    more: spec_fn(Seq<Key>) -> Seq<int>,
    good: spec_fn(Seq<Value>) -> bool,
)
    requires
        are_groups(rest, but(more, as_keys(last.values)), good),
        good(last.values),
        last.rows.len() > 0,
        last.rows == more(as_keys(last.values)),
    ensures
        are_groups(rest.push(last), more, good),
{
    let own = as_keys(last.values);
    let less = but(more, own);
    let out = rest.push(last);
    assert forall|g: int| 0 <= g < rest.len() implies as_keys((#[trigger] rest[g]).values)
        != own by {
        assert(less(own).len() == 0);
    }
    assert forall|g: int| 0 <= g < out.len() implies good((#[trigger] out[g]).values)
        && out[g].rows.len() > 0 && out[g].rows == more(as_keys(out[g].values)) by {
        if g < rest.len() {
            assert(out[g] == rest[g]);
        }
    }
    assert forall|k: Seq<Key>| (#[trigger] more(k)).len() > 0 implies is_there(out, k) by {
        if k == own {
            assert(as_keys(out[rest.len() as int].values) == k);
        } else {
            assert(less(k).len() > 0);
            let g = choose|g: int| 0 <= g < rest.len() && as_keys((#[trigger] rest[g]).values) == k;
            assert(as_keys(out[g].values) == k);
        }
    }
    assert forall|g: int, h: int| 0 <= g < h < out.len() implies as_keys((#[trigger] out[g]).values)
        != as_keys((#[trigger] out[h]).values) by {
        assert(out[g] == rest[g]);
        if h < rest.len() {
            assert(out[h] == rest[h]);
        }
    }
}

/// One more row of one key.
proof fn lemma_joins(
    groups: Seq<Group>,
    of: spec_fn(Seq<Key>) -> Seq<int>,
    more: spec_fn(Seq<Key>) -> Seq<int>,
    good: spec_fn(Seq<Value>) -> bool,
    values: Seq<Value>,
    row: int,
)
    requires
        are_groups(groups, of, good),
        good(values),
        forall|k: Seq<Key>| #[trigger]
            more(k) == if k == as_keys(values) {
                of(k).push(row)
            } else {
                of(k)
            },
    ensures
        are_groups(joined_by(groups, values, row), more, good),
    decreases groups.len(),
{
    hide(are_groups);
    let key = as_keys(values);
    let out = joined_by(groups, values, row);
    if groups.len() == 0 {
        lemma_joins_none(of, more, good, values, row, groups);
        assert(out == seq![Group { values, rows: seq![row] }]);
    } else {
        let last = groups.last();
        let own = as_keys(last.values);
        if own == key {
            lemma_joins_last(groups, of, more, good, row);
        } else {
            let front = groups.drop_last();
            lemma_groups_but(groups, of, good);
            lemma_joins(front, but(of, own), but(more, own), good, values, row);
            lemma_last_group(groups, of, good);
            lemma_groups_and(joined_by(front, values, row), last, more, good);
        }
    }
}

/// The last group is of its key.
proof fn lemma_last_group(
    groups: Seq<Group>,
    of: spec_fn(Seq<Key>) -> Seq<int>,
    good: spec_fn(Seq<Value>) -> bool,
)
    requires
        are_groups(groups, of, good),
        groups.len() > 0,
    ensures
        good(groups.last().values),
        groups.last().rows.len() > 0,
        groups.last().rows == of(as_keys(groups.last().values)),
{
    assert(groups[groups.len() - 1] == groups.last());
}

/// The first row there is.
proof fn lemma_joins_none(
    of: spec_fn(Seq<Key>) -> Seq<int>,
    more: spec_fn(Seq<Key>) -> Seq<int>,
    good: spec_fn(Seq<Value>) -> bool,
    values: Seq<Value>,
    row: int,
    none: Seq<Group>,
)
    requires
        none.len() == 0,
        are_groups(none, of, good),
        good(values),
        forall|k: Seq<Key>| #[trigger]
            more(k) == if k == as_keys(values) {
                of(k).push(row)
            } else {
                of(k)
            },
    ensures
        are_groups(seq![Group { values, rows: seq![row] }], more, good),
{
    let out = seq![Group { values, rows: seq![row] }];
    let key = as_keys(values);
    assert(out[0].values == values);
    assert(of(key).len() == 0);
    assert(of(key).push(row) =~= seq![row]);
    assert forall|k: Seq<Key>| (#[trigger] more(k)).len() > 0 implies is_there(out, k) by {
        assert(of(k).len() == 0);
        assert(as_keys(out[0].values) == k);
    }
}

/// One more row, of each of its keys.
pub(super) proof fn lemma_joins_all(
    before: Groups,
    of: spec_fn(Seq<Key>) -> Seq<int>,
    good: spec_fn(Seq<Value>) -> bool,
    keys: Seq<Seq<Value>>,
    row: int,
)
    requires
        are_groups(before.groups, of, good),
        forall|i: int| 0 <= i < keys.len() ==> good(#[trigger] keys[i]),
    ensures
        ({
            let after = with_row(before, keys.map_values(|k: Seq<Value>| Some(k)), row);
            &&& after.alone == before.alone
            &&& are_groups(after.groups, |k: Seq<Key>| of(k) + copies(times_of(keys, k), row), good)
        }),
    decreases keys.len(),
{
    let some = keys.map_values(|k: Seq<Value>| Some(k));
    let more = |k: Seq<Key>| of(k) + copies(times_of(keys, k), row);
    if keys.len() == 0 {
        assert forall|k: Seq<Key>| #[trigger] more(k) == of(k) by {
            assert(more(k) =~= of(k));
        }
        assert(with_row(before, some, row) == before);
        assert(are_groups(before.groups, more, good)) by {
            assert forall|k: Seq<Key>| (#[trigger] more(k)).len() > 0 implies is_there(
                before.groups,
                k,
            ) by {
                assert(of(k).len() > 0);
            }
        }
    } else {
        let front = keys.drop_last();
        let last = keys.last();
        assert(some.drop_last() =~= front.map_values(|k: Seq<Value>| Some(k)));
        assert(some.last() == Some(last));
        assert forall|i: int| 0 <= i < front.len() implies good(#[trigger] front[i]) by {
            assert(front[i] == keys[i]);
        }
        lemma_joins_all(before, of, good, front, row);
        let mid = with_row(before, some.drop_last(), row);
        let less = |k: Seq<Key>| of(k) + copies(times_of(front, k), row);
        assert forall|k: Seq<Key>| #[trigger]
            more(k) == if k == as_keys(last) {
                less(k).push(row)
            } else {
                less(k)
            } by {
            if k == as_keys(last) {
                assert(more(k) =~= less(k).push(row));
            } else {
                assert(more(k) =~= less(k));
            }
        }
        assert(good(last)) by {
            assert(last == keys[keys.len() - 1]);
        }
        lemma_joins(mid.groups, less, more, good, last, row);
    }
}

/// The groups of the first `n` rows.
pub proof fn lemma_repeated_groups(
    by: KeyedBy,
    rows: Table,
    at: Scope,
    keys: spec_fn(int) -> Seq<Seq<Value>>,
    good: spec_fn(Seq<Value>) -> bool,
    n: nat,
)
    requires
        n <= rows.len(),
        forall|i: int|
            0 <= i < rows.len() ==> row_keys(by, at.on(i as nat, (#[trigger] rows[i]).row)) == Ok::<
                Seq<RowKey>,
                Stop,
            >(keys(i).map_values(|k: Seq<Value>| Some(k))),
        forall|i: int, j: int|
            0 <= i < rows.len() && 0 <= j < keys(i).len() ==> good(#[trigger] keys(i)[j]),
    ensures
        grouped_by(by, rows, at, n) matches Ok(found) && found.alone == Seq::<int>::empty()
            && are_groups(found.groups, |k: Seq<Key>| rows_of(keys, n, k), good),
    decreases n,
{
    let of = |k: Seq<Key>| rows_of(keys, n, k);
    if n > 0 {
        let i = (n - 1) as nat;
        lemma_repeated_groups(by, rows, at, keys, good, i);
        let before = grouped_by(by, rows, at, i)->Ok_0;
        let less = |k: Seq<Key>| rows_of(keys, i, k);
        assert(rows[i as int] == rows[i as int]);
        lemma_joins_all(before, less, good, keys(i as int), i as int);
        let more = |k: Seq<Key>| less(k) + copies(times_of(keys(i as int), k), i as int);
        assert(more =~= of);
    }
}

/// The rows of a key are rows of the table.
pub proof fn lemma_rows_within(keys: spec_fn(int) -> Seq<Seq<Value>>, n: nat, k: Seq<Key>)
    ensures
        forall|i: int|
            0 <= i < rows_of(keys, n, k).len() ==> 0 <= #[trigger] rows_of(keys, n, k)[i] < n,
    decreases n,
{
    if n > 0 {
        lemma_rows_within(keys, (n - 1) as nat, k);
        let before = rows_of(keys, (n - 1) as nat, k);
        assert forall|i: int| 0 <= i < rows_of(keys, n, k).len() implies 0 <= #[trigger] rows_of(
            keys,
            n,
            k,
        )[i] < n by {
            if i < before.len() {
                assert(rows_of(keys, n, k)[i] == before[i]);
            }
        }
    }
}

// ---- The keys of a row
/// The keys of a row whose key terms have these values: each way to take one value of each, as
/// often as there is one, where none is missing.
pub open spec fn ways(values: Seq<Value>) -> Seq<Seq<Value>> {
    product(values.map_values(|v: Value| choices(v, ListKey::Every))).filter(
        |k: Seq<Value>| !lacks(k),
    )
}

/// Whether no value is a list of several.
pub open spec fn all_single(values: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < values.len() ==> !(one(#[trigger] values[i]) is List)
}

/// Of single values there is one way.
proof fn lemma_single_way(values: Seq<Value>, list: ListKey)
    requires
        all_single(values),
    ensures
        product(values.map_values(|v: Value| choices(v, list))) == seq![
            values.map_values(|v: Value| one(v)),
        ],
    decreases values.len(),
{
    let of = values.map_values(|v: Value| choices(v, list));
    let ones = values.map_values(|v: Value| one(v));
    if values.len() == 0 {
        assert(ones =~= Seq::empty());
    } else {
        let front = values.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies !(one(#[trigger] front[i]) is List) by {
            assert(front[i] == values[i]);
        }
        lemma_single_way(front, list);
        assert(of.drop_last() =~= front.map_values(|v: Value| choices(v, list)));
        assert(!(one(values[values.len() - 1]) is List));
        assert(of.last() =~= seq![one(values.last())]);
        let fronts = product(of.drop_last());
        let each_front = fronts.map_values(
            |front: Seq<Value>| of.last().map_values(|v: Value| front.push(v)),
        );
        let only = front.map_values(|v: Value| one(v)).push(one(values.last()));
        assert(only =~= ones);
        assert(each_front =~= seq![seq![only]]) by {
            assert(each_front.len() == 1);
            assert(each_front[0] =~= seq![only]);
        }
        assert(seq![seq![only]].flatten() =~= seq![only]) by {
            seq![seq![only]].lemma_flatten_one_element();
        }
    }
}

/// The keys of a row by its terms' values.
pub proof fn lemma_ways(by: KeyedBy, values: Seq<Value>)
    requires
        by.missing is Drop,
        by.list is Every || all_single(values),
    ensures
        opentide_semantics::keys::keys_of(by, values) == ways(values).map_values(
            |k: Seq<Value>| Some(k),
        ),
{
    if !(by.list is Every) {
        lemma_single_way(values, by.list);
        lemma_single_way(values, ListKey::Every);
        let way = values.map_values(|v: Value| one(v));
        assert(different_keys(seq![way]) =~= seq![way]) by {
            reveal_with_fuel(different_keys, 2);
            assert(seq![way].drop_last() =~= Seq::empty());
            assert(seq![way].last() == way);
        }
    }
}

// ---- The values an aggregate reads
/// The values an aggregate reads of one: itself, or each of a list.
pub open spec fn pieces(each: bool, v: Value) -> Seq<Value> {
    if each {
        listed(v).map_values(|v: Value| one(v))
    } else {
        seq![one(v)]
    }
}

/// The values an aggregate reads of some rows, row by row.
pub open spec fn read_of(
    table: Table,
    members: Seq<int>,
    each: bool,
    value: spec_fn(Record) -> Value,
) -> Seq<Value>
    decreases members.len(),
{
    if members.len() == 0 {
        Seq::empty()
    } else {
        read_of(table, members.drop_last(), each, value) + pieces(
            each,
            value(table[members.last()].row),
        )
    }
}

/// Whether some numbers are of rows of a table, each of which is good.
pub open spec fn all_in(table: Table, members: Seq<int>, good: spec_fn(Record) -> bool) -> bool {
    &&& forall|k: int| 0 <= k < members.len() ==> 0 <= #[trigger] members[k] < table.len()
    &&& forall|i: int| 0 <= i < table.len() ==> good(#[trigger] table[i].row)
}

/// Whether an order is by the value itself, upwards, what is missing last.
pub open spec fn by_value(w: World, a: means::Aggregate) -> bool {
    a.order matches Some(order) && {
        let by = opentide_semantics::meaning::ordering(w, order);
        &&& by.len() == 1 && by[0].dir is Asc && by[0].missing is Last
        &&& forall|at: Scope| #[trigger]
            (by[0].term)(at) == Ok::<Value, Stop>(
                if at.elements.contains_key("value"@) {
                    at.elements["value"@]
                } else {
                    Value::Missing
                },
            )
    }
}

/// The items of one row.
spec fn items_at(order: Option<Seq<By>>, values: Seq<Value>, row: int) -> Seq<Item> {
    Seq::new(
        values.len(),
        |j: int|
            Item {
                value: values[j],
                row,
                place: if order is Some {
                    seq![key(values[j])]
                } else {
                    Seq::empty()
                },
            },
    )
}

/// The items of some rows.
spec fn items_all(
    order: Option<Seq<By>>,
    table: Table,
    members: Seq<int>,
    each: bool,
    value: spec_fn(Record) -> Value,
) -> Seq<Item>
    decreases members.len(),
{
    if members.len() == 0 {
        Seq::empty()
    } else {
        items_all(order, table, members.drop_last(), each, value) + items_at(
            order,
            pieces(each, value(table[members.last()].row)),
            members.last(),
        )
    }
}

/// Their values are those that are read, and each stands where its value does.
proof fn lemma_items_all(
    order: Option<Seq<By>>,
    table: Table,
    members: Seq<int>,
    each: bool,
    value: spec_fn(Record) -> Value,
)
    ensures
        items_all(order, table, members, each, value).map_values(|i: Item| i.value) == read_of(
            table,
            members,
            each,
            value,
        ),
        order is Some ==> forall|k: int|
            0 <= k < items_all(order, table, members, each, value).len() ==> (#[trigger] items_all(
                order,
                table,
                members,
                each,
                value,
            )[k]).place == seq![key(items_all(order, table, members, each, value)[k].value)],
    decreases members.len(),
{
    if members.len() > 0 {
        let front = members.drop_last();
        lemma_items_all(order, table, front, each, value);
        let before = items_all(order, table, front, each, value);
        let values = pieces(each, value(table[members.last()].row));
        let more = items_at(order, values, members.last());
        assert(more.map_values(|i: Item| i.value) =~= values);
        assert((before + more).map_values(|i: Item| i.value) =~= before.map_values(
            |i: Item| i.value,
        ) + more.map_values(|i: Item| i.value));
        if order is Some {
            assert forall|k: int| 0 <= k < (before + more).len() implies (#[trigger] (before
                + more)[k]).place == seq![key((before + more)[k].value)] by {
                if k < before.len() {
                    assert((before + more)[k] == before[k]);
                } else {
                    assert((before + more)[k] == more[k - before.len()]);
                }
            }
        }
    }
}

/// What each value of a row gives, where each gives one.
pub(super) proof fn lemma_each_item(f: spec_fn(int) -> Fate<Seq<Item>>, all: Seq<Item>, n: nat)
    requires
        n <= all.len(),
        forall|j: int|
            0 <= j < all.len() ==> #[trigger] f(j) == Ok::<Seq<Item>, Stop>(seq![all[j]]),
    ensures
        each_row(n, f) == Ok::<Seq<Item>, Stop>(all.take(n as int)),
    decreases n,
{
    if n > 0 {
        lemma_each_item(f, all, (n - 1) as nat);
        assert(f(n - 1) == Ok::<Seq<Item>, Stop>(seq![all[n - 1]]));
        assert(all.take(n - 1) + seq![all[n - 1]] =~= all.take(n as int));
    } else {
        assert(all.take(0) =~= Seq::<Item>::empty());
    }
}

/// What the rows give one after another.
proof fn lemma_each_rows(
    f: spec_fn(int) -> Fate<Seq<Item>>,
    order: Option<Seq<By>>,
    table: Table,
    members: Seq<int>,
    each: bool,
    value: spec_fn(Record) -> Value,
    n: nat,
)
    requires
        n <= members.len(),
        forall|k: int|
            0 <= k < members.len() ==> #[trigger] f(k) == Ok::<Seq<Item>, Stop>(
                items_at(order, pieces(each, value(table[members[k]].row)), members[k]),
            ),
    ensures
        each_row(n, f) == Ok::<Seq<Item>, Stop>(
            items_all(order, table, members.take(n as int), each, value),
        ),
    decreases n,
{
    if n > 0 {
        lemma_each_rows(f, order, table, members, each, value, (n - 1) as nat);
        assert(members.take(n as int).drop_last() =~= members.take(n - 1));
        assert(members.take(n as int).last() == members[n - 1]);
        assert(f(n - 1) is Ok);
    }
}

/// What an aggregate reads of a row, as `items_of` has it.
pub(super) open spec fn items_step(
    a: AggregateOf,
    table: Table,
    rows: Seq<int>,
    at: Scope,
) -> spec_fn(int) -> Fate<Seq<Item>> {
    |k: int|
        {
            let here = at.on(rows[k] as nat, table[rows[k]].row);
            match a.of {
                None => Ok(Seq::empty()),
                Some(of) => match of(here.part(0)) {
                    Err(stop) => Err(stop),
                    Ok(v) => {
                        let values = if a.agg.each {
                            listed(v).map_values(|v: Value| one(v))
                        } else {
                            seq![one(v)]
                        };
                        each_row(values.len(), item_step(a.order, here, values, rows[k]))
                    },
                },
            }
        }
}

/// The item of one value.
pub(super) open spec fn item_step(
    order: Option<Seq<By>>,
    here: Scope,
    values: Seq<Value>,
    row: int,
) -> spec_fn(int) -> Fate<Seq<Item>> {
    |j: int|
        match order {
            None => Ok(seq![Item { value: values[j], row, place: Seq::empty() }]),
            Some(order) => match place_of(order, here.element(j as nat, "value"@, values[j])) {
                Err(stop) => Err(stop),
                Ok(place) => Ok(seq![Item { value: values[j], row, place }]),
            },
        }
}

/// `items_of`, by its steps.
pub(super) proof fn lemma_items_steps(a: AggregateOf, table: Table, rows: Seq<int>, at: Scope)
    ensures
        items_of(a, table, rows, at) == each_row(rows.len(), items_step(a, table, rows, at)),
{
    let f = |k: int|
        {
            let here = at.on(rows[k] as nat, table[rows[k]].row);
            match a.of {
                None => Ok(Seq::empty()),
                Some(of) => match of(here.part(0)) {
                    Err(stop) => Err(stop),
                    Ok(v) => {
                        let values = if a.agg.each {
                            listed(v).map_values(|v: Value| one(v))
                        } else {
                            seq![one(v)]
                        };
                        each_row(
                            values.len(),
                            |j: int|
                                match a.order {
                                    None => Ok(
                                        seq![
                                            Item {
                                                value: values[j],
                                                row: rows[k],
                                                place: Seq::empty(),
                                            },
                                        ],
                                    ),
                                    Some(order) => match place_of(
                                        order,
                                        here.element(j as nat, "value"@, values[j]),
                                    ) {
                                        Err(stop) => Err(stop),
                                        Ok(place) => Ok(
                                            seq![Item { value: values[j], row: rows[k], place }],
                                        ),
                                    },
                                },
                        )
                    },
                },
            }
        };
    assert(items_of(a, table, rows, at) =~= each_row(rows.len(), f));
    assert(f =~= items_step(a, table, rows, at)) by {
        assert forall|k: int| #[trigger] f(k) == items_step(a, table, rows, at)(k) by {
            let here = at.on(rows[k] as nat, table[rows[k]].row);
            if let Some(of) = a.of {
                if let Ok(v) = of(here.part(0)) {
                    let values = if a.agg.each {
                        listed(v).map_values(|v: Value| one(v))
                    } else {
                        seq![one(v)]
                    };
                    let g = |j: int|
                        match a.order {
                            None => Ok(
                                seq![Item { value: values[j], row: rows[k], place: Seq::empty() }],
                            ),
                            Some(order) => match place_of(
                                order,
                                here.element(j as nat, "value"@, values[j]),
                            ) {
                                Err(stop) => Err(stop),
                                Ok(place) => Ok(
                                    seq![Item { value: values[j], row: rows[k], place }],
                                ),
                            },
                        };
                    assert(g =~= item_step(a.order, here, values, rows[k]));
                }
            }
        }
    }
}

/// A value stands where it is: its place in an order by itself.
proof fn lemma_own_place(w: World, a: means::Aggregate, here: Scope, j: nat, v: Value)
    requires
        by_value(w, a),
    ensures
        place_of(
            opentide_semantics::meaning::ordering(w, a.order->Some_0),
            here.element(j, "value"@, v),
        ) == Ok::<Seq<Key>, Stop>(seq![key(v)]),
{
    let by = opentide_semantics::meaning::ordering(w, a.order->Some_0);
    let at = here.element(j, "value"@, v);
    let terms = by.map_values(|b: By| b.term);
    let f = |i: int| (terms[i])(at.part(i as nat));
    let there = at.part(0);
    assert(there.elements.contains_key("value"@) && there.elements["value"@] == v);
    assert(terms[0] == by[0].term);
    assert(f(0) == (by[0].term)(there));
    assert(f(0) == Ok::<Value, Stop>(v));
    lemma_each(1, f);
    assert(read_all(terms, at) == each(1, f));
    let got = each(1, f)->Ok_0;
    assert(got =~= seq![v]);
    assert(as_keys(got) =~= seq![key(v)]);
}

/// The items that an aggregate reads.
#[verifier::spinoff_prover]
proof fn lemma_items_read(
    w: World,
    a: means::Aggregate,
    table: Table,
    members: Seq<int>,
    here: Scope,
    value: spec_fn(Record) -> Value,
    good: spec_fn(Record) -> bool,
)
    requires
        a.order is None || by_value(w, a),
        a.of matches Some(x) && forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> gives(w, x, there, value(there.row)),
        all_in(table, members, good),
    ensures
        items_of(opentide_semantics::meaning::agg(w, a), table, members, here) == Ok::<
            Seq<Item>,
            Stop,
        >(items_all(opentide_semantics::meaning::agg(w, a).order, table, members, a.each, value)),
{
    let made = opentide_semantics::meaning::agg(w, a);
    let f = items_step(made, table, members, here);
    lemma_items_steps(made, table, members, here);
    assert forall|k: int| 0 <= k < members.len() implies #[trigger] f(k) == Ok::<Seq<Item>, Stop>(
        items_at(made.order, pieces(a.each, value(table[members[k]].row)), members[k]),
    ) by {
        reveal(opentide_semantics::meaning::agg);
        reveal(gives);
        let there = here.on(members[k] as nat, table[members[k]].row);
        let x = a.of->Some_0;
        assert(0 <= members[k] < table.len());
        assert(good(table[members[k]].row));
        assert(within(there, here));
        assert(gives(w, x, there, value(there.row)));
        assert(alike(there.part(0), there));
        let values = pieces(a.each, value(there.row));
        let g = item_step(made.order, there, values, members[k]);
        let all = items_at(made.order, values, members[k]);
        assert forall|j: int| 0 <= j < all.len() implies #[trigger] g(j) == Ok::<Seq<Item>, Stop>(
            seq![all[j]],
        ) by {
            if a.order is Some {
                lemma_own_place(w, a, there, j as nat, values[j]);
            }
        }
        lemma_each_item(g, all, all.len());
        assert(all.take(all.len() as int) =~= all);
    }
    lemma_each_rows(f, made.order, table, members, a.each, value, members.len());
    assert(members.take(members.len() as int) =~= members);
}

/// Sorting gives the same items, none after a later one.
pub(crate) proof fn lemma_sorted_bag<T>(items: Seq<T>, by: spec_fn(T, T) -> Order)
    requires
        forall|a: T, b: T| #[trigger] by(b, a) == turned(by(a, b)),
        forall|a: T, b: T, c: T|
            !(#[trigger] by(a, b) is After) && !(#[trigger] by(b, c) is After) ==> !(by(
                a,
                c,
            ) is After),
    ensures
        sorted(items, by).to_multiset() == items.to_multiset(),
        forall|i: int, j: int|
            0 <= i < j < sorted(items, by).len() ==> !(by(
                #[trigger] sorted(items, by)[i],
                #[trigger] sorted(items, by)[j],
            ) is After),
    decreases items.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    if items.len() > 0 {
        let (front, x) = (items.drop_last(), items.last());
        lemma_sorted_bag(front, by);
        let mid = sorted(front, by);
        lemma_placed_slot(mid, x, by);
        let k = slot(mid, x, by);
        let out = mid.insert(k, x);
        assert(sorted(items, by) == out);
        assert(items =~= front.push(x));
        assert(out.to_multiset() =~= mid.to_multiset().insert(x));
        assert forall|i: int, j: int| 0 <= i < j < out.len() implies !(by(
            #[trigger] out[i],
            #[trigger] out[j],
        ) is After) by {
            if j < k {
                assert(out[i] == mid[i] && out[j] == mid[j]);
            } else if j == k {
                assert(out[i] == mid[i] && out[j] == x);
                if i < k - 1 {
                    assert(!(by(mid[i], mid[k - 1]) is After));
                }
            } else if i < k {
                assert(out[i] == mid[i] && out[j] == mid[j - 1]);
            } else if i == k {
                assert(out[i] == x && out[j] == mid[j - 1]);
                assert(by(mid[j - 1], x) is After);
                assert(by(x, mid[j - 1]) == turned(by(mid[j - 1], x)));
            } else {
                assert(out[i] == mid[i - 1] && out[j] == mid[j - 1]);
            }
        }
    }
}

/// Whether a value stands before another one or is tied with it, or one of them is missing.
#[verifier::opaque]
pub open spec fn up(a: Value, b: Value) -> bool {
    key(a) is Missing || key(b) is Missing || !(keys(key(a), key(b)) is After)
}

/// Whether some values go up, those that are missing left out.
pub open spec fn goes_up(items: Seq<Value>) -> bool {
    forall|i: int, j: int| 0 <= i < j < items.len() ==> up(#[trigger] items[i], #[trigger] items[j])
}

/// Items in an order by their values, upwards.
#[verifier::spinoff_prover]
proof fn lemma_sorted_items(order: Seq<By>, items: Seq<Item>, mixed: Seq<Item>)
    requires
        order.len() == 1,
        order[0].dir is Asc,
        order[0].missing is Last,
        mixed.to_multiset() == items.to_multiset(),
        forall|k: int|
            0 <= k < items.len() ==> (#[trigger] items[k]).place == seq![key(items[k].value)],
    ensures
        ({
            let out = sorted(
                mixed,
                |x: Item, y: Item| places(order, x.place, y.place, order.len()),
            );
            out.to_multiset() == items.to_multiset() && goes_up(out.map_values(|i: Item| i.value))
        }),
{
    let by = |x: Item, y: Item| places(order, x.place, y.place, order.len());
    assert forall|x: Item, y: Item| #[trigger] by(y, x) == turned(by(x, y)) by {
        lemma_places_order(order, x.place, y.place, x.place, order.len());
    }
    assert forall|x: Item, y: Item, z: Item|
        !(#[trigger] by(x, y) is After) && !(#[trigger] by(y, z) is After) implies !(by(
        x,
        z,
    ) is After) by {
        lemma_places_order(order, x.place, y.place, z.place, order.len());
    }
    lemma_sorted_bag(mixed, by);
    let out = sorted(mixed, by);
    let every = out.map_values(|i: Item| i.value);
    assert forall|i: int, j: int| 0 <= i < j < every.len() implies up(
        #[trigger] every[i],
        #[trigger] every[j],
    ) by {
        reveal(up);
        lemma_has_place(items, out, i);
        lemma_has_place(items, out, j);
        assert(!(by(out[i], out[j]) is After));
        if !(key(every[i]) is Missing) && !(key(every[j]) is Missing) {
            lemma_by_one(order, key(every[i]), key(every[j]));
        }
    }
}

/// By one key, two places stand as its values do.
proof fn lemma_by_one(order: Seq<By>, a: Key, b: Key)
    requires
        order.len() == 1,
        order[0].dir is Asc,
        !(a is Missing),
        !(b is Missing),
    ensures
        places(order, seq![a], seq![b], 1) == keys(a, b),
{
    reveal_with_fuel(places, 2);
}

/// The values in the order they are read: the same ones, and in order where that is by them.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_values_read(
    w: World,
    a: means::Aggregate,
    table: Table,
    members: Seq<int>,
    turn: Site,
    here: Scope,
    value: spec_fn(Record) -> Value,
    good: spec_fn(Record) -> bool,
)
    requires
        !by_row(a),
        a.order is None || by_value(w, a),
        a.of matches Some(x) && forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> gives(w, x, there, value(there.row)),
        all_in(table, members, good),
    ensures
        values_in_turn(
            w.env,
            opentide_semantics::meaning::agg(w, a),
            table,
            members,
            turn,
            here,
        ) matches Ok(every) && every.to_multiset() == read_of(
            table,
            members,
            a.each,
            value,
        ).to_multiset() && (a.order is Some ==> goes_up(every)),
{
    reveal(opentide_semantics::meaning::agg);
    let made = opentide_semantics::meaning::agg(w, a);
    lemma_items_read(w, a, table, members, here, value, good);
    lemma_items_all(made.order, table, members, a.each, value);
    let items = items_all(made.order, table, members, a.each, value);
    let mixed = shuffled(w.env, here.site, items);
    lemma_shuffled_multiset(w.env, here.site, items);
    let of = |i: Item| i.value;
    if a.order is Some {
        let order = made.order->Some_0;
        lemma_sorted_items(order, items, mixed);
        let out = sorted(mixed, |x: Item, y: Item| places(order, x.place, y.place, order.len()));
        lemma_map_multiset(out, items, of);
    } else {
        lemma_map_multiset(mixed, items, of);
    }
}

/// An item of the same ones stands where its value does.
proof fn lemma_has_place(items: Seq<Item>, out: Seq<Item>, i: int)
    requires
        out.to_multiset() == items.to_multiset(),
        0 <= i < out.len(),
        forall|k: int|
            0 <= k < items.len() ==> (#[trigger] items[k]).place == seq![key(items[k].value)],
    ensures
        out[i].place == seq![key(out[i].value)],
{
    vstd::seq_lib::to_multiset_contains(out, out[i]);
    vstd::seq_lib::to_multiset_contains(items, out[i]);
    assert(out.contains(out[i]));
    let k = choose|k: int| 0 <= k < items.len() && items[k] == out[i];
}

/// The rows that a condition holds for; all where there is none.
pub open spec fn those_of(
    table: Table,
    members: Seq<int>,
    only: Option<spec_fn(Record) -> bool>,
) -> Seq<int> {
    match only {
        Some(holds) => members.filter(|i: int| holds(table[i].row)),
        None => members,
    }
}

/// What an aggregate says that reads values: that of the values of its rows, in some order, or
/// in their own.
pub open spec fn is_of(e: Env, a: means::Aggregate, items: Seq<Value>, v: Value) -> bool {
    exists|every: Seq<Value>|
        #![trigger present(every)]
        every.to_multiset() == items.to_multiset() && (a.order is Some ==> goes_up(every)) && v
            == aggregated(e, a, every, present(every))
}

/// Whether an aggregate is one that [`lemma_aggregate_of`] is about.
pub open spec fn is_bag(w: World, a: means::Aggregate) -> bool {
    &&& !by_row(a)
    &&& a.estimate is None
    &&& a.order is None || by_value(w, a)
}

/// The rows that a condition holds for.
proof fn lemma_those(
    w: World,
    c: means::Predicate,
    table: Table,
    members: Seq<int>,
    here: Scope,
    holds: spec_fn(Record) -> bool,
    good: spec_fn(Record) -> bool,
)
    requires
        all_in(table, members, good),
        forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> tells(w, c, there, holds(there.row)),
    ensures
        passing(|at: Scope| pred(w, c, at), table, members, here) == Ok::<Seq<int>, Stop>(
            those_of(table, members, Some(holds)),
        ),
        all_in(table, those_of(table, members, Some(holds)), good),
{
    let stays = |i: int| holds(table[i].row);
    let f = |k: int|
        match pred(w, c, here.on(members[k] as nat, table[members[k]].row)) {
            Ok(Truth::True) => Ok(seq![members[k]]),
            Ok(_) => Ok(Seq::empty()),
            Err(stop) => Err(stop),
        };
    assert forall|k: int| 0 <= k < members.len() implies #[trigger] f(k) == Ok::<Seq<int>, Stop>(
        if stays(members[k]) {
            seq![members[k]]
        } else {
            Seq::empty()
        },
    ) by {
        let there = here.on(members[k] as nat, table[members[k]].row);
        assert(good(table[members[k]].row));
        assert(within(there, here));
        assert(tells(w, c, there, holds(there.row)));
        reveal(tells);
        assert(alike(there, there));
    }
    lemma_passed(f, members, stays, members.len());
    assert(members.take(members.len() as int) =~= members);
    let says = |at: Scope| pred(w, c, at);
    let g = |k: int|
        match says(here.on(members[k] as nat, table[members[k]].row)) {
            Ok(Truth::True) => Ok(seq![members[k]]),
            Ok(_) => Ok(Seq::empty()),
            Err(stop) => Err(stop),
        };
    assert(g =~= f);
    assert(passing(says, table, members, here) =~= each_row(members.len(), g));
    let left = members.filter(stays);
    assert forall|k: int| 0 <= k < left.len() implies 0 <= #[trigger] left[k] < table.len() by {
        lemma_kept_is_in(members, stays, k);
        let j = choose|j: int| 0 <= j < members.len() && members[j] == left[k];
        assert(0 <= members[j] < table.len());
    }
}

/// What a filter keeps was there.
proof fn lemma_kept_is_in(items: Seq<int>, stays: spec_fn(int) -> bool, k: int)
    requires
        0 <= k < items.filter(stays).len(),
    ensures
        items.contains(items.filter(stays)[k]),
    decreases items.len(),
{
    reveal(Seq::filter);
    if items.len() > 0 {
        let (front, x) = (items.drop_last(), items.last());
        assert(items[items.len() - 1] == x);
        if k < front.filter(stays).len() {
            lemma_kept_is_in(front, stays, k);
            let j = choose|j: int| 0 <= j < front.len() && front[j] == front.filter(stays)[k];
            assert(items[j] == front[j]);
        }
    }
}

/// The rows that an aggregate reads.
proof fn lemma_rows_read(
    w: World,
    a: means::Aggregate,
    table: Table,
    members: Seq<int>,
    own: Scope,
    only: Option<spec_fn(Record) -> bool>,
    good: spec_fn(Record) -> bool,
)
    requires
        all_in(table, members, good),
        a.condition is None <==> only is None,
        a.condition matches Some(c) ==> forall|there: Scope|
            #![trigger within(there, own)]
            within(there, own) && good(there.row) ==> tells(w, c, there, (only->Some_0)(there.row)),
    ensures
        rows_in(opentide_semantics::meaning::agg(w, a), table, members, own) == Ok::<
            Seq<int>,
            Stop,
        >(those_of(table, members, only)),
        all_in(table, those_of(table, members, only), good),
{
    reveal(opentide_semantics::meaning::agg);
    reveal(opentide_semantics::meaning::says);
    if let Some(c) = a.condition {
        let holds = only->Some_0;
        let here = own.part(1);
        assert forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) implies tells(w, c, there, holds(there.row)) by {
            assert(within(there, own));
        }
        lemma_those(w, c, table, members, here, holds, good);
        let says = opentide_semantics::meaning::agg(w, a).condition->Some_0;
        assert(says =~= |at: Scope| pred(w, c, at));
    }
}

/// What one aggregate of a `group` gives of some rows: how many there are, or what it is of
/// their values.
#[verifier::spinoff_prover]
pub proof fn lemma_aggregate_of(
    w: World,
    a: means::Aggregate,
    table: Table,
    members: Seq<int>,
    turn: Site,
    here: Scope,
    value: Option<spec_fn(Record) -> Value>,
    only: Option<spec_fn(Record) -> bool>,
    good: spec_fn(Record) -> bool,
)
    requires
        is_bag(w, a),
        all_in(table, members, good),
        a.of is None <==> value is None,
        a.condition is None <==> only is None,
        a.of is None ==> a.agg is Count,
        a.of matches Some(x) ==> forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> gives(
                w,
                x,
                there,
                (value->Some_0)(there.row),
            ),
        a.condition matches Some(c) ==> forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> tells(
                w,
                c,
                there,
                (only->Some_0)(there.row),
            ),
    ensures
        aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, a),
            table,
            members,
            turn,
            here,
        ) matches Ok(v) && match value {
            None => v == Value::Int(those_of(table, members, only).len() as int),
            Some(value) => is_of(
                w.env,
                a,
                read_of(table, those_of(table, members, only), a.each, value),
                v,
            ),
        },
{
    hide(all_in);
    hide(read_of);
    hide(goes_up);
    hide(aggregated);
    hide(values_in_turn);
    hide(rows_in);
    let made = opentide_semantics::meaning::agg(w, a);
    let own = own_scope(a, here);
    let rows = those_of(table, members, only);
    assert(made.agg == a && (made.of is None <==> a.of is None)) by {
        reveal(opentide_semantics::meaning::agg);
    }
    assert forall|there: Scope| #[trigger] within(there, own) implies within(there, here) by {}
    lemma_rows_read(w, a, table, members, own, only, good);
    if a.of is Some {
        lemma_values_read(w, a, table, rows, turn, own, value->Some_0, good);
        let every = values_in_turn(w.env, made, table, rows, turn, own)->Ok_0;
        assert(aggregate(w.env, made, table, members, turn, here) == Ok::<Value, Stop>(
            aggregated(w.env, a, every, present(every)),
        ));
        assert(is_of(
            w.env,
            a,
            read_of(table, rows, a.each, value->Some_0),
            aggregated(w.env, a, every, present(every)),
        ));
    }
}

// ---- The whole node
/// What is said of each aggregate of a node, over some rows of its table.
pub type Told = spec_fn(int, Table, Seq<int>, Value) -> bool;

/// An order by the element that is compared, upwards.
pub proof fn lemma_element_order(w: World, a: means::Aggregate, keys: Seq<means::OrderKey>)
    requires
        a.order == Some(means::Choice::Set(keys)),
        keys.len() == 1,
        keys[0].by == means::Term::Element("value"@),
        keys[0].dir == means::Choice::Set(opentide_semantics::words::Dir::Asc),
        keys[0].missing == means::Choice::Set(opentide_semantics::words::Place::Last),
    ensures
        by_value(w, a),
{
    reveal(opentide_semantics::meaning::ordering);
    reveal(opentide_semantics::meaning::by);
    reveal(opentide_semantics::meaning::term);
}

/// Whether each aggregate gives what is said of it, of any rows that are good.
#[verifier::opaque]
pub open spec fn each_told(
    w: World,
    aggs: Seq<means::Aggregate>,
    at: Scope,
    good: spec_fn(Record) -> bool,
    told: Told,
) -> bool {
    forall|k: int, table: Table, members: Seq<int>, turn: Site, here: Scope|
        0 <= k < aggs.len() && within(here, at) && all_in(table, members, good) ==> (
        #[trigger] aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, aggs[k]),
            table,
            members,
            turn,
            here,
        ) matches Ok(v) && told(k, table, members, v))
}

/// The same of the rows of one table, where the node picks their order at one place.
#[verifier::opaque]
pub open spec fn each_told_at(
    w: World,
    aggs: Seq<means::Aggregate>,
    at: Scope,
    good: spec_fn(Record) -> bool,
    table: Table,
    turn: Site,
    told: Told,
) -> bool {
    forall|k: int, members: Seq<int>, here: Scope|
        0 <= k < aggs.len() && within(here, at) && all_in(table, members, good) ==> (
        #[trigger] aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, aggs[k]),
            table,
            members,
            turn,
            here,
        ) matches Ok(v) && told(k, table, members, v))
}

/// Where a `group` picks the order of its rows.
pub open spec fn group_turn(at: Scope) -> Site {
    at.part(9).part(3).site
}

/// Whether a row is that of a group: its keys, and what each aggregate says of its rows.
pub open spec fn is_group_row(
    table: Table,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    told: Told,
    g: Group,
    row: Record,
) -> bool {
    exists|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> told(k, table, g.rows, #[trigger] said[k])) && row == over(
            over(Seq::empty(), key_columns(names, g.values)),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        )
}

/// The row of one group.
#[verifier::spinoff_prover]
proof fn lemma_row_of(
    w: World,
    table: Table,
    aggs: Seq<means::Aggregate>,
    at: Scope,
    good: spec_fn(Record) -> bool,
    told: Told,
    members: Seq<int>,
    turn: Site,
    here: Scope,
) -> (said: Seq<Value>)
    requires
        each_told_at(w, aggs, at, good, table, turn, told),
        within(here, at),
        all_in(table, members, good),
    ensures
        said.len() == aggs.len(),
        forall|k: int| 0 <= k < aggs.len() ==> told(k, table, members, #[trigger] said[k]),
        nodes::aggregates(
            w.env,
            opentide_semantics::meaning::aggs(w, aggs),
            table,
            members,
            turn,
            here,
        ) == Ok::<Record, Stop>(Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k]))),
{
    reveal(opentide_semantics::meaning::aggs);
    reveal(opentide_semantics::meaning::agg);
    reveal(each_told_at);
    let made = opentide_semantics::meaning::aggs(w, aggs);
    let n = aggs.len();
    let f = |i: int| aggregate(w.env, made[i], table, members, turn, here);
    assert forall|k: int| 0 <= k < n implies (#[trigger] f(k)) matches Ok(v) && told(
        k,
        table,
        members,
        v,
    ) by {
        assert(made[k] == opentide_semantics::meaning::agg(w, aggs[k]));
    }
    lemma_each(n, f);
    let said = each(n, f)->Ok_0;
    assert forall|k: int| 0 <= k < n implies told(k, table, members, #[trigger] said[k]) by {
        assert(f(k) == Ok::<Value, Stop>(said[k]));
    }
    assert(Seq::new(made.len(), |i: int| (made[i].agg.name, said[i])) =~= Seq::new(
        n,
        |k: int| (aggs[k].name, said[k]),
    ));
    said
}

/// The keys of each row of a table, one for each way to take them.
#[verifier::spinoff_prover]
proof fn lemma_keys_ways(
    w: World,
    by: means::Keyed,
    at: Scope,
    here: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        within(here, at),
        good(here.row),
        by.missing matches Some(missing) && taken(w.env, missing) is Drop,
        taken(w.env, by.list) is Every || all_single(values(here.row)),
        forall|there: Scope, k: int|
            within(there, at) && good(there.row) && 0 <= k < by.terms.len() ==> #[trigger] gives(
                w,
                by.terms[k],
                there,
                values(there.row)[k],
            ),
        values(here.row).len() == by.terms.len(),
    ensures
        row_keys(keyed(w, by), here) == Ok::<Seq<RowKey>, Stop>(
            ways(values(here.row)).map_values(|k: Seq<Value>| Some(k)),
        ),
{
    reveal(keyed);
    reveal(opentide_semantics::meaning::reads);
    reveal(opentide_semantics::meaning::missing_key);
    reveal(gives);
    let made = keyed(w, by);
    let n = by.terms.len();
    let f = |i: int| (made.terms[i])(here.part(i as nat));
    assert forall|k: int| 0 <= k < n implies #[trigger] f(k) == Ok::<Value, Stop>(
        values(here.row)[k],
    ) by {
        assert(gives(w, by.terms[k], here, values(here.row)[k]));
        assert(alike(here.part(k as nat), here));
    }
    lemma_each(n, f);
    assert(read_all(made.terms, here) == each(n, f));
    let got = each(n, f)->Ok_0;
    assert forall|k: int| 0 <= k < n implies got[k] == values(here.row)[k] by {
        assert(f(k) == Ok::<Value, Stop>(got[k]));
    }
    assert(got =~= values(here.row));
    lemma_ways(made, got);
}

/// The rows of a key are rows of the table, which are good.
proof fn lemma_rows_in(
    table: Table,
    keys: spec_fn(int) -> Seq<Seq<Value>>,
    good: spec_fn(Record) -> bool,
    k: Seq<Key>,
)
    requires
        forall|i: int| 0 <= i < table.len() ==> good(#[trigger] table[i].row),
    ensures
        all_in(table, rows_of(keys, table.len(), k), good),
{
    lemma_rows_within(keys, table.len(), k);
}

/// The keys of the rows of a table, by the values of its key terms.
pub open spec fn ways_of(table: Table, values: spec_fn(Record) -> Seq<Value>) -> spec_fn(
    int,
) -> Seq<Seq<Value>> {
    |i: int| ways(values(table[i].row))
}

/// Whether this is the table of a `group`: a row for each key that some row has, or the one row
/// of no key.
pub open spec fn is_group_table(
    table: Table,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    values: spec_fn(Record) -> Seq<Value>,
    told: Told,
    one_row: bool,
    fine: spec_fn(Seq<Value>) -> bool,
    out: Table,
) -> bool {
    exists|groups: Seq<Group>|
        #![trigger groups.len()]
        {
            &&& out.len() == groups.len()
            &&& if table.len() == 0 && names.len() == 0 && one_row {
                groups == seq![Group { values: Seq::empty(), rows: Seq::empty() }]
            } else {
                are_groups(
                    groups,
                    |k: Seq<Key>| rows_of(ways_of(table, values), table.len(), k),
                    fine,
                )
            }
            &&& forall|g: int|
                0 <= g < groups.len() ==> is_group_row(
                    table,
                    names,
                    aggs,
                    told,
                    groups[g],
                    (#[trigger] out[g]).row,
                )
        }
}

/// What a `group` gives whose rows count once for each time they have a key. `values` says what
/// its key terms give on a row, `told` what each aggregate says, and `fine` what holds of every
/// key that a row has.
#[verifier::spinoff_prover]
pub proof fn lemma_repeated_group(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    told: Told,
    good: spec_fn(Record) -> bool,
    fine: spec_fn(Seq<Value>) -> bool,
    rows: Table,
)
    requires
        p matches means::Plan::Group { names, keys, aggs, max_groups, past, on_empty, .. } && {
            &&& names.len() == keys.terms.len()
            &&& max_groups is None
            &&& names.len() > 0 ==> (keys.missing matches Some(missing) && taken(
                w.env,
                missing,
            ) is Drop)
            &&& forall|row: Record| #[trigger]
                good(row) ==> taken(w.env, keys.list) is Every || all_single(values(row))
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < keys.terms.len()
                    ==> #[trigger] gives(w, keys.terms[k], here, values(here.row)[k])
            &&& forall|row: Record| (#[trigger] values(row)).len() == keys.terms.len()
            &&& each_told_at(w, aggs, at, good, rows, group_turn(at), told)
        },
        table(w, *p->Group_input, at.part(0)) == Ok::<Table, Stop>(rows),
        forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
        forall|row: Record, k: int|
            #![trigger ways(values(row))[k]]
            good(row) && 0 <= k < ways(values(row)).len() ==> fine(ways(values(row))[k]),
        forall|k: Seq<Value>| #[trigger] fine(k) ==> k.len() == p->Group_names.len(),
    ensures
        table(w, p, at) matches Ok(out) && is_group_table(
            rows,
            p->Group_names,
            p->Group_aggs,
            values,
            told,
            p->Group_on_empty matches Some(on_empty) && taken(w.env, on_empty) is Row,
            fine,
            out,
        ),
{
    group_is(w, p, at);
    if let means::Plan::Group { input, names, keys, aggs, max_groups, past, on_empty } = p {
        let top = at.part(9);
        let by = keyed(w, keys);
        let of = ways_of(rows, values);
        assert forall|i: int| 0 <= i < rows.len() implies row_keys(
            by,
            top.part(0).on(i as nat, (#[trigger] rows[i]).row),
        ) == Ok::<Seq<RowKey>, Stop>(of(i).map_values(|k: Seq<Value>| Some(k))) by {
            let here = top.part(0).on(i as nat, rows[i].row);
            assert(good(rows[i].row));
            if names.len() > 0 {
                lemma_keys_ways(w, keys, at, here, values, good);
            } else {
                assert(by.terms.len() == 0) by {
                    reveal(keyed);
                    reveal(opentide_semantics::meaning::reads);
                }
                lemma_no_keys(by, here);
                assert(values(rows[i].row) =~= Seq::empty());
                lemma_no_way();
                assert(seq![Seq::<Value>::empty()].map_values(|k: Seq<Value>| Some(k)) =~= seq![
                    Some(Seq::<Value>::empty()),
                ]);
            }
        }
        lemma_repeated_groups(by, rows, top.part(0), of, fine, rows.len());
        let found = grouped_by(by, rows, top.part(0), rows.len())->Ok_0;
        let one_row = taken_if(w.env, on_empty) == Some(OnEmpty::Row);
        if names.len() == 0 && rows.len() > 0 && found.groups.len() == 0 {
            lemma_a_row(rows, values, found.groups, fine);
        }
        if rows.len() == 0 && found.groups.len() > 0 {
            assert(found.groups[0].rows.len() > 0);
        }
        let groups = if found.groups.len() == 0 && names.len() == 0 && one_row {
            seq![Group { values: Seq::empty(), rows: Seq::empty() }]
        } else {
            found.groups
        };
        let made = opentide_semantics::meaning::aggs(w, aggs);
        lemma_group_steps(
            w.env,
            rows,
            names,
            by,
            made,
            taken_if(w.env, past),
            taken_if(w.env, on_empty),
            top,
            found,
            groups,
        );
        assert forall|g: int| 0 <= g < groups.len() implies all_in(
            rows,
            (#[trigger] groups[g]).rows,
            good,
        ) && groups[g].values.len() == names.len() by {
            if groups == found.groups {
                lemma_rows_in(rows, of, good, as_keys(groups[g].values));
                assert(fine(groups[g].values));
            }
        }
        lemma_group_table(w, rows, names, by, aggs, at, top, good, told, groups);
    }
}

/// Of no keys there is one way.
proof fn lemma_no_way()
    ensures
        ways(Seq::empty()) == seq![Seq::<Value>::empty()],
{
    let none = Seq::<Value>::empty();
    assert(none.map_values(|v: Value| choices(v, ListKey::Every)) =~= Seq::empty());
    reveal_with_fuel(product, 1);
    let one_way = seq![none];
    assert(!lacks(none));
    reveal(Seq::filter);
    assert(one_way.drop_last() =~= Seq::empty());
    assert(one_way.drop_last().filter(|k: Seq<Value>| !lacks(k)) =~= Seq::empty());
    assert(one_way.filter(|k: Seq<Value>| !lacks(k)) =~= one_way);
}

/// Without keys, some rows are a group.
pub proof fn lemma_a_row(
    rows: Table,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    fine: spec_fn(Seq<Value>) -> bool,
)
    requires
        rows.len() > 0,
        forall|row: Record| (#[trigger] values(row)).len() == 0,
        are_groups(groups, |k: Seq<Key>| rows_of(ways_of(rows, values), rows.len(), k), fine),
    ensures
        groups.len() > 0,
{
    let of = |k: Seq<Key>| rows_of(ways_of(rows, values), rows.len(), k);
    let none = Seq::<Key>::empty();
    let last = rows[rows.len() - 1].row;
    assert(values(last) =~= Seq::empty());
    lemma_no_way();
    let one_way = seq![Seq::<Value>::empty()];
    assert(ways_of(rows, values)(rows.len() - 1) == one_way);
    assert(as_keys(one_way.last()) =~= none);
    reveal_with_fuel(times_of, 2);
    assert(times_of(one_way, none) >= 1);
    assert(of(none).len() > 0);
    assert(is_there(groups, none));
}

/// The rows of the groups.
#[verifier::spinoff_prover]
proof fn lemma_group_table(
    w: World,
    rows: Table,
    names: Seq<Text>,
    by: KeyedBy,
    aggs: Seq<means::Aggregate>,
    at: Scope,
    top: Scope,
    good: spec_fn(Record) -> bool,
    told: Told,
    groups: Seq<Group>,
)
    requires
        each_told_at(w, aggs, at, good, rows, top.part(3).site, told),
        within(top, at),
        forall|g: int|
            0 <= g < groups.len() ==> all_in(rows, (#[trigger] groups[g]).rows, good)
                && groups[g].values.len() == names.len(),
    ensures
        each_row(
            groups.len(),
            group_step(
                w.env,
                rows,
                names,
                by,
                opentide_semantics::meaning::aggs(w, aggs),
                top,
                groups,
            ),
        ) matches Ok(out) && out.len() == groups.len() && forall|g: int|
            0 <= g < groups.len() ==> is_group_row(
                rows,
                names,
                aggs,
                told,
                groups[g],
                (#[trigger] out[g]).row,
            ),
{
    hide(nodes::aggregates);
    hide(is_group_row);
    hide(all_in);
    let made = opentide_semantics::meaning::aggs(w, aggs);
    let n = groups.len();
    let f = group_step(w.env, rows, names, by, made, top, groups);
    let out = Seq::new(n, |k: int| f(k)->Ok_0[0]);
    assert forall|k: int| 0 <= k < n implies #[trigger] f(k) == Ok::<Table, Stop>(seq![out[k]])
        && is_group_row(rows, names, aggs, told, groups[k], out[k].row) by {
        let g = groups[k];
        let own = top.part(3).part(k as nat);
        assert(all_in(rows, g.rows, good) && g.values.len() == names.len());
        let said = lemma_row_of(w, rows, aggs, at, good, told, g.rows, top.part(3).site, own);
        assert(f(k)->Ok_0 =~= seq![out[k]]);
        assert(is_group_row(rows, names, aggs, told, g, out[k].row)) by {
            reveal(is_group_row);
            assert(said.len() == aggs.len());
        }
    }
    lemma_each_one(n, f, out);
    assert(out.take(n as int) =~= out);
}

} // verus!
