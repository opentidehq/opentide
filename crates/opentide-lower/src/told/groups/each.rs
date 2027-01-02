//! A `group` whose aggregates read each element of a list, as with `"elements": "each"`,
//! and may be estimates.
//!
//! What is proved: [`super::lemma_group_on`] for such aggregates. Each reads the elements
//! of its value on each row of the group that its condition holds of, in an order that the
//! engine picks. Or it is the `first` or the `last` of the rows in the order of one term
//! ([`is_ranked`]).
//!
//! Only ghost code: a normal build has none of it.
pub mod beside;

#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{
    AggregateOf, Item, aggregate, aggregated, allows, items_of, own_scope,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Site, Table, behind, each, each_row, is_order, picked, shuffled, taken_if,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::group_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{present, sorted};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{
    By, Group, KeyedBy, RowKey, as_ordered, grouped_by, in_picked_order, place_of, places,
    row_keys, those,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{agg, aggs as aggs_of, keyed};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Record, key, keys, listed, one, over, turned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, OnEmpty, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::rows::{lemma_sorted_order, within};
#[cfg(verus_keep_ghost)]
use super::super::*;
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// What an aggregate reads of one value: the value, or each element of a list.
pub open spec fn elements_of(each: bool, v: Value) -> Seq<Value> {
    if each {
        listed(v).map_values(|v: Value| one(v))
    } else {
        seq![one(v)]
    }
}

/// What it reads of some rows, row by row.
pub open spec fn read_of(
    each: bool,
    rows: Table,
    members: Seq<int>,
    value: spec_fn(Record) -> Value,
) -> Seq<Value>
    decreases members.len(),
{
    if members.len() == 0 {
        Seq::empty()
    } else {
        read_of(each, rows, members.drop_last(), value) + elements_of(
            each,
            value(rows[members.last()].row),
        )
    }
}

/// Whether this is the exact value of an aggregate over some rows, whose values it reads
/// in an order that the engine picks. With nothing to read it is a count of the rows.
pub open spec fn is_exactly(
    e: Env,
    a: means::Aggregate,
    rows: Table,
    members: Seq<int>,
    value: Option<spec_fn(Record) -> Value>,
    v: Value,
) -> bool {
    match value {
        None => v == Value::Int(members.len() as int),
        Some(value) => if is_ranked(a) {
            is_end(pairs_of(rows, members, value), a.agg is Last, v)
        } else {
            exists|order: Seq<int>| #[trigger]
                is_order(order, read_of(a.each, rows, members, value).len()) && {
                    let every = order.map_values(|i: int| read_of(a.each, rows, members, value)[i]);
                    &&& is_arranged(a) ==> in_turn(every, is_falling(a))
                    &&& v == aggregated(e, a, every, present(every))
                }
        },
    }
}

/// Whether an aggregate is the `first` or the `last` of the rows in the order of one term,
/// those without a value of it at the end that is not taken.
pub open spec fn is_ranked(a: means::Aggregate) -> bool {
    &&& a.agg is First || a.agg is Last
    &&& !a.each && a.of is Some && a.estimate is None
    &&& a.skip_missing == means::Choice::Set(false)
    &&& a.order matches Some(means::Choice::Set(by)) && by.len() == 1 && by[0].dir
        == means::Choice::Set(Dir::Asc) && by[0].missing == means::Choice::Set(
        if a.agg is Last {
            Place::First
        } else {
            Place::Last
        },
    )
}

/// Whether an aggregate lists the values that it reads in the order of the values themselves,
/// the missing ones last.
pub open spec fn is_arranged(a: means::Aggregate) -> bool {
    &&& a.agg is List && a.of is Some && a.estimate is None
    &&& a.order matches Some(means::Choice::Set(by)) && by.len() == 1 && by[0].dir is Set
        && by[0].missing == means::Choice::Set(Place::Last)
}

/// Whether it lists the greatest first.
pub open spec fn is_falling(a: means::Aggregate) -> bool {
    a.order->Some_0->Set_0[0].dir == means::Choice::Set(Dir::Desc)
}

/// How two values stand in such an order.
pub open spec fn stand(falling: bool) -> spec_fn(Value, Value) -> Order {
    |a: Value, b: Value|
        match (key(a) is Missing, key(b) is Missing) {
            (true, true) => Order::Tied,
            (true, false) => Order::After,
            (false, true) => Order::Before,
            (false, false) => if falling {
                turned(keys(key(a), key(b)))
            } else {
                keys(key(a), key(b))
            },
        }
}

/// Whether some values are in such an order.
pub open spec fn in_turn(values: Seq<Value>, falling: bool) -> bool {
    forall|i: int, j: int|
        0 <= i < j < values.len() ==> !(stand(falling)(
            #[trigger] values[i],
            #[trigger] values[j],
        ) is After)
}

/// Whether the order of such an aggregate reads each value itself.
pub open spec fn sorts_itself(w: World, a: means::Aggregate, at: Scope) -> bool {
    forall|here: Scope, j: nat, x: Value|
        #![trigger here.element(j, "value"@, x)]
        within(here, at) ==> gives(w, a.order->Some_0->Set_0[0].by, here.element(j, "value"@, x), x)
}

/// What such an aggregate reads of a row: what it gives of it, and what the row is ordered
/// by, in a list.
pub open spec fn pair_in(v: Value) -> (Value, Value) {
    (v->List_0[0], v->List_0[1])
}

/// The same of some rows.
pub open spec fn pairs_of(rows: Table, members: Seq<int>, value: spec_fn(Record) -> Value) -> Seq<
    (Value, Value),
> {
    members.map_values(|m: int| pair_in(value(rows[m].row)))
}

/// Whether a row that is ordered by one value is taken before one that is ordered by
/// another, by the `first` or by the `last`.
pub open spec fn is_past(a: Value, b: Value, last: bool) -> bool {
    !(key(a) is Missing) && (key(b) is Missing || keys(key(a), key(b)) == if last {
        Order::After
    } else {
        Order::Before
    })
}

/// Whether a value is that of a row that none is taken before.
pub open spec fn is_end(pairs: Seq<(Value, Value)>, last: bool, v: Value) -> bool {
    if pairs.len() == 0 {
        v is Missing
    } else {
        exists|k: int|
            0 <= k < pairs.len() && v == one((#[trigger] pairs[k]).0) && forall|j: int|
                0 <= j < pairs.len() ==> !is_past((#[trigger] pairs[j]).1, pairs[k].1, last)
    }
}

/// Whether the order of such an aggregate reads this of each row, whichever value the
/// aggregate has of it.
pub open spec fn ranks_as(
    w: World,
    a: means::Aggregate,
    at: Scope,
    value: spec_fn(Record) -> Value,
    good: spec_fn(Record) -> bool,
) -> bool {
    forall|here: Scope, x: Value|
        #![trigger here.element(0, "value"@, x)]
        within(here, at) && good(here.row) ==> gives(
            w,
            a.order->Some_0->Set_0[0].by,
            here.element(0, "value"@, x),
            pair_in(value(here.row)).1,
        )
}

/// Whether this is what an aggregate says of some rows: its exact value, or, where it is
/// an estimate, what the engine estimates for that value.
pub open spec fn is_told(
    e: Env,
    a: means::Aggregate,
    rows: Table,
    members: Seq<int>,
    value: Option<spec_fn(Record) -> Value>,
    v: Value,
) -> bool {
    exists|exact: Value| #[trigger]
        is_exactly(e, a, rows, members, value, exact) && (v == exact || (a.estimate is Some
            && exists|site: Site| v == #[trigger] (e.estimates)(site, exact)))
}

/// Whether an aggregate reads its rows in no order of its own.
pub open spec fn is_loose(a: means::Aggregate) -> bool {
    a.order is None && !opentide_semantics::aggregate::by_row(a)
}

/// [`super::read_on`] for such aggregates.
pub open spec fn read_each(
    w: World,
    aggs: Seq<means::Aggregate>,
    at: Scope,
    values: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
) -> bool {
    &&& values.len() == aggs.len()
    &&& only.len() == aggs.len()
    &&& forall|k: int|
        0 <= k < aggs.len() ==> reads_as(w, #[trigger] aggs[k], at, values[k], only[k], good)
}

/// Whether an aggregate reads this value of each row of which `good` holds, where this
/// condition holds of it.
pub open spec fn reads_as(
    w: World,
    a: means::Aggregate,
    at: Scope,
    value: Option<spec_fn(Record) -> Value>,
    only: Option<spec_fn(Record) -> bool>,
    good: spec_fn(Record) -> bool,
) -> bool {
    &&& is_loose(a) || is_arranged(a) && sorts_itself(w, a, at) || is_ranked(a) && value is Some
        && ranks_as(w, a, at, value->Some_0, good)
    &&& a.of is None <==> value is None
    &&& a.condition is None <==> only is None
    &&& a.of is None ==> a.agg is Count
    &&& a.of matches Some(x) ==> forall|here: Scope|
        #![trigger within(here, at)]
        within(here, at) && good(here.row) ==> gives(
            w,
            x,
            here,
            if is_ranked(a) {
                pair_in((value->Some_0)(here.row)).0
            } else {
                (value->Some_0)(here.row)
            },
        )
    &&& a.condition matches Some(c) ==> forall|here: Scope|
        #![trigger within(here, at)]
        within(here, at) && good(here.row) ==> tells(w, c, here, (only->Some_0)(here.row))
}

/// [`super::is_row_where`] for such aggregates.
pub open spec fn is_row_each(
    e: Env,
    rows: Table,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    values: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    of: Group,
    t: Tuple,
) -> bool {
    &&& t.behind == behind(those(rows, of.rows))
    &&& exists|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_told(
                e,
                aggs[k],
                rows,
                counted(rows, of.rows, only[k]),
                values[k],
                #[trigger] said[k],
            )) && t.row == over(
            over(Seq::empty(), Seq::new(names.len(), |c: int| (names[c], with_ints(of.values[c])))),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        )
}

/// The items of an aggregate over the first `n` of some rows.
proof fn lemma_items_each(
    f: spec_fn(int) -> Fate<Seq<Item>>,
    each: bool,
    rows: Table,
    members: Seq<int>,
    value: spec_fn(Record) -> Value,
    n: nat,
)
    requires
        n <= members.len(),
        forall|k: int|
            0 <= k < members.len() ==> (#[trigger] f(k) matches Ok(items) && items.map_values(
                |i: Item| i.value,
            ) == elements_of(each, value(rows[members[k]].row))),
    ensures
        each_row(n, f) matches Ok(items) && items.map_values(|i: Item| i.value) == read_of(
            each,
            rows,
            members.take(n as int),
            value,
        ),
    decreases n,
{
    if n == 0 {
        assert(Seq::<Item>::empty().map_values(|i: Item| i.value) =~= Seq::<Value>::empty());
    } else {
        let k = (n - 1) as nat;
        lemma_items_each(f, each, rows, members, value, k);
        assert(members.take(n as int).drop_last() =~= members.take(k as int));
        assert(members.take(n as int).last() == members[k as int]);
        assert(f(k as int) is Ok);
        let before = each_row(k, f)->Ok_0;
        let more = f(k as int)->Ok_0;
        assert((before + more).map_values(|i: Item| i.value) =~= before.map_values(
            |i: Item| i.value,
        ) + more.map_values(|i: Item| i.value));
    }
}

/// What one row gives an aggregate to read.
spec fn row_items(made: AggregateOf, rows: Table, row: int, here: Scope) -> Fate<Seq<Item>> {
    let there = here.on(row as nat, rows[row].row);
    match made.of {
        None => Ok(Seq::empty()),
        Some(of) => match of(there.part(0)) {
            Err(stop) => Err(stop),
            Ok(v) => {
                let values = if made.agg.each {
                    listed(v).map_values(|v: Value| one(v))
                } else {
                    seq![one(v)]
                };
                each_row(
                    values.len(),
                    |j: int|
                        match made.order {
                            None => Ok(seq![Item { value: values[j], row, place: Seq::empty() }]),
                            Some(order) => match place_of(
                                order,
                                there.element(j as nat, "value"@, values[j]),
                            ) {
                                Err(stop) => Err(stop),
                                Ok(place) => Ok(seq![Item { value: values[j], row, place }]),
                            },
                        },
                )
            },
        },
    }
}

/// It gives the elements of its value.
proof fn lemma_row_items(
    w: World,
    a: means::Aggregate,
    rows: Table,
    row: int,
    here: Scope,
    v: Value,
)
    requires
        a.order is None,
        a.of matches Some(x) && gives(w, x, here.on(row as nat, rows[row].row), v),
    ensures
        row_items(agg(w, a), rows, row, here) matches Ok(items) && items.map_values(
            |i: Item| i.value,
        ) == elements_of(a.each, v),
{
    reveal(agg);
    reveal(gives);
    let made = agg(w, a);
    let there = here.on(row as nat, rows[row].row);
    assert(alike(there.part(0), there));
    assert(made.of is Some && (made.of->Some_0)(there.part(0)) == Ok::<Value, Stop>(v));
    let values = elements_of(a.each, v);
    let all = values.map_values(|x: Value| Item { value: x, row, place: Seq::empty() });
    let f = |j: int|
        match made.order {
            None => Ok(seq![Item { value: values[j], row, place: Seq::empty() }]),
            Some(order) => match place_of(order, there.element(j as nat, "value"@, values[j])) {
                Err(stop) => Err(stop),
                Ok(place) => Ok(seq![Item { value: values[j], row, place }]),
            },
        };
    assert forall|j: int| 0 <= j < values.len() implies #[trigger] f(j) == Ok::<Seq<Item>, Stop>(
        seq![all[j]],
    ) by {
        assert(f(j)->Ok_0 =~= seq![all[j]]);
    }
    super::super::lemma_each_one(values.len(), f, all);
    assert(all.take(values.len() as int) =~= all);
    assert(row_items(made, rows, row, here) == each_row(values.len(), f));
    assert(all.map_values(|i: Item| i.value) =~= values);
}

/// The same of one that lists its values in their own order: each has its place in it.
#[verifier::spinoff_prover]
proof fn lemma_row_arranged(
    w: World,
    a: means::Aggregate,
    rows: Table,
    row: int,
    here: Scope,
    v: Value,
)
    requires
        is_arranged(a),
        sorts_itself(w, a, here),
        a.of matches Some(x) && gives(w, x, here.on(row as nat, rows[row].row), v),
    ensures
        row_items(agg(w, a), rows, row, here) == Ok::<Seq<Item>, Stop>(
            elements_of(a.each, v).map_values(|x: Value| itself(x, row)),
        ),
{
    reveal(agg);
    reveal(gives);
    reveal(opentide_semantics::meaning::ordering);
    reveal(opentide_semantics::meaning::by);
    let made = agg(w, a);
    let there = here.on(row as nat, rows[row].row);
    assert(alike(there.part(0), there));
    assert(made.of is Some && (made.of->Some_0)(there.part(0)) == Ok::<Value, Stop>(v));
    let order = made.order->Some_0;
    assert(order.len() == 1);
    let values = elements_of(a.each, v);
    let all = values.map_values(|x: Value| itself(x, row));
    let f = |j: int|
        match made.order {
            None => Ok(seq![Item { value: values[j], row, place: Seq::empty() }]),
            Some(order) => match place_of(order, there.element(j as nat, "value"@, values[j])) {
                Err(stop) => Err(stop),
                Ok(place) => Ok(seq![Item { value: values[j], row, place }]),
            },
        };
    assert forall|j: int| 0 <= j < values.len() implies #[trigger] f(j) == Ok::<Seq<Item>, Stop>(
        seq![all[j]],
    ) by {
        let x = values[j];
        let under = there.element(j as nat, "value"@, x);
        assert(within(there, here));
        assert(alike(under.part(0), under));
        let reads = order.map_values(|b: By| b.term);
        assert(reads.len() == 1);
        assert((reads[0])(under.part(0)) == Ok::<Value, Stop>(x));
        reveal_with_fuel(each_row, 2);
        reveal_with_fuel(each, 2);
        let read = opentide_semantics::keys::read_all(reads, under);
        assert(read matches Ok(vs) && vs =~= seq![x]);
        assert(place_of(order, under) matches Ok(place) && place =~= seq![key(x)]);
        assert(f(j)->Ok_0 =~= seq![all[j]]);
    }
    super::super::lemma_each_one(values.len(), f, all);
    assert(all.take(values.len() as int) =~= all);
    assert(row_items(made, rows, row, here) == each_row(values.len(), f));
}

/// A value of a row, in its own order.
pub open spec fn itself(x: Value, row: int) -> Item {
    Item { value: x, row, place: seq![key(x)] }
}

/// Items in an order that reads only their values are their values in that order.
proof fn lemma_sorted_mapped<T>(
    items: Seq<T>,
    by: spec_fn(T, T) -> Order,
    of: spec_fn(Value, Value) -> Order,
    value: spec_fn(T) -> Value,
)
    requires
        forall|i: int, j: int|
            0 <= i < items.len() && 0 <= j < items.len() ==> by(
                #[trigger] items[i],
                #[trigger] items[j],
            ) == of(value(items[i]), value(items[j])),
    ensures
        sorted(items, by).map_values(value) == sorted(items.map_values(value), of),
        sorted(items, by).len() == items.len(),
        forall|k: int| 0 <= k < items.len() ==> items.contains(#[trigger] sorted(items, by)[k]),
    decreases items.len(),
{
    if items.len() > 0 {
        let (less, x) = (items.drop_last(), items.last());
        lemma_sorted_mapped(less, by, of, value);
        assert(items.map_values(value).drop_last() =~= less.map_values(value));
        let had = sorted(less, by);
        assert forall|k: int| 0 <= k < had.len() implies by(#[trigger] had[k], x) == of(
            value(had[k]),
            value(x),
        ) by {
            assert(less.contains(had[k]));
            let i = less.index_of(had[k]);
            assert(items[i] == had[k] && items[items.len() - 1] == x);
        }
        lemma_placed_mapped(had, x, by, of, value);
        assert forall|k: int| 0 <= k < items.len() implies items.contains(
            #[trigger] sorted(items, by)[k],
        ) by {
            let one = sorted(items, by)[k];
            if one == x {
                assert(items[items.len() - 1] == one);
            } else {
                assert(had.contains(one));
                let m = had.index_of(one);
                assert(less.contains(had[m]));
                let i = less.index_of(one);
                assert(items[i] == one);
            }
        }
    } else {
        assert(items.map_values(value) =~= Seq::empty());
        assert(sorted(items, by).map_values(value) =~= Seq::empty());
    }
}

/// The same of one more item.
proof fn lemma_placed_mapped<T>(
    items: Seq<T>,
    x: T,
    by: spec_fn(T, T) -> Order,
    of: spec_fn(Value, Value) -> Order,
    value: spec_fn(T) -> Value,
)
    requires
        forall|k: int|
            0 <= k < items.len() ==> by(#[trigger] items[k], x) == of(value(items[k]), value(x)),
    ensures
        opentide_semantics::function::placed(items, x, by).map_values(value)
            == opentide_semantics::function::placed(items.map_values(value), value(x), of),
        opentide_semantics::function::placed(items, x, by).len() == items.len() + 1,
        forall|k: int|
            0 <= k <= items.len() ==> (#[trigger] opentide_semantics::function::placed(
                items,
                x,
                by,
            )[k]) == x || items.contains(opentide_semantics::function::placed(items, x, by)[k]),
    decreases items.len(),
{
    let all = opentide_semantics::function::placed(items, x, by);
    if items.len() > 0 && by(items.last(), x) is After {
        let less = items.drop_last();
        lemma_placed_mapped(less, x, by, of, value);
        assert(items.map_values(value).drop_last() =~= less.map_values(value));
        let inner = opentide_semantics::function::placed(less, x, by);
        assert(all == inner.push(items.last()));
        assert(all.map_values(value) =~= inner.map_values(value).push(value(items.last())));
        assert forall|k: int| 0 <= k <= items.len() implies (#[trigger] all[k]) == x
            || items.contains(all[k]) by {
            if k < items.len() {
                assert(all[k] == inner[k]);
                if inner[k] != x {
                    let i = less.index_of(inner[k]);
                    assert(items[i] == all[k]);
                }
            } else {
                assert(all[k] == items[items.len() - 1]);
            }
        }
    } else {
        assert(all == items.push(x));
        assert(all.map_values(value) =~= items.map_values(value).push(value(x)));
        assert forall|k: int| 0 <= k <= items.len() implies (#[trigger] all[k]) == x
            || items.contains(all[k]) by {
            if k < items.len() {
                assert(all[k] == items[k]);
            }
        }
    }
}

/// Some values, sorted, are those values in an order, and stand in it.
proof fn lemma_sorted_in_turn(values: Seq<Value>, falling: bool) -> (order: Seq<int>)
    ensures
        is_order(order, values.len()),
        sorted(values, stand(falling)) == order.map_values(|i: int| values[i]),
        in_turn(sorted(values, stand(falling)), falling),
{
    let by = stand(falling);
    let pairs = Seq::new(values.len(), |i: int| (i, values[i]));
    let cmp = |a: (int, Value), b: (int, Value)| by(a.1, b.1);
    let of = |a: (int, Value)| a.0;
    assert forall|a: (int, Value), b: (int, Value)| #[trigger] cmp(b, a) == turned(cmp(a, b)) by {
        super::super::rows::lemma_key_turn(key(a.1), key(b.1));
    }
    assert forall|a: (int, Value), b: (int, Value), c: (int, Value)|
        !(#[trigger] cmp(a, b) is After) && !(#[trigger] cmp(b, c) is After) implies !(cmp(
        a,
        c,
    ) is After) by {
        super::super::rows::lemma_key_chain(key(a.1), key(b.1), key(c.1));
        super::super::rows::lemma_key_turn(key(a.1), key(b.1));
        super::super::rows::lemma_key_turn(key(b.1), key(c.1));
        super::super::rows::lemma_key_turn(key(a.1), key(c.1));
    }
    lemma_sorted_order(pairs, cmp, of);
    let all = sorted(pairs, cmp);
    lemma_sorted_mapped(pairs, cmp, by, |a: (int, Value)| a.1);
    assert(pairs.map_values(|a: (int, Value)| a.1) =~= values);
    let order = all.map_values(|a: (int, Value)| a.0);
    assert forall|k: int| 0 <= k < all.len() implies 0 <= (#[trigger] all[k]).0 < values.len()
        && all[k].1 == values[all[k].0] by {
        assert(pairs.contains(all[k]));
        let i = pairs.index_of(all[k]);
        assert(pairs[i] == all[k]);
    }
    assert(order.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < order.len() && 0 <= j < order.len() && i != j implies order[i] != order[j] by {
            if i < j {
                assert(of(all[i]) != of(all[j]));
            } else {
                assert(of(all[j]) != of(all[i]));
            }
        }
    }
    let out = sorted(values, by);
    assert(out =~= order.map_values(|i: int| values[i]));
    assert forall|i: int, j: int| 0 <= i < j < out.len() implies !(by(
        #[trigger] out[i],
        #[trigger] out[j],
    ) is After) by {
        assert(!(cmp(all[i], all[j]) is After));
    }
    order
}

/// One item, in the order of its one key, comes after another exactly when the other is
/// past it, of the `first`; of the `last`, the other way round.
proof fn lemma_one_place(by: Seq<By>, a: Value, b: Value, last: bool)
    requires
        by.len() == 1,
        by[0].dir is Asc,
        by[0].missing is First <==> last,
    ensures
        !last ==> (places(by, seq![key(a)], seq![key(b)], 1) is After <==> is_past(b, a, last)),
        last ==> (places(by, seq![key(a)], seq![key(b)], 1) is After <==> is_past(a, b, last)),
{
    reveal_with_fuel(places, 2);
    super::super::rows::lemma_places_order(by, seq![key(a)], seq![key(b)], seq![key(a)], 1);
    super::super::rows::lemma_key_turn(key(a), key(b));
}

/// Each of some items is among as many that are of them, where no two have one row.
proof fn lemma_item_there(items: Seq<Item>, all: Seq<Item>, j: int) -> (m: int)
    requires
        all.len() == items.len(),
        0 <= j < items.len(),
        forall|i: int| 0 <= i < all.len() ==> items.contains(#[trigger] all[i]),
        forall|x: int, y: int|
            0 <= x < y < all.len() ==> (#[trigger] all[x]).row != (#[trigger] all[y]).row,
    ensures
        0 <= m < all.len(),
        all[m] == items[j],
{
    let spot = Seq::new(all.len(), |i: int| items.index_of(all[i]));
    assert forall|i: int| 0 <= i < all.len() implies 0 <= #[trigger] spot[i] < items.len()
        && items[spot[i]] == all[i] by {
        assert(items.contains(all[i]));
    }
    assert(is_order(spot, items.len())) by {
        assert forall|x: int, y: int| 0 <= x < y < items.len() implies #[trigger] spot[x]
            != #[trigger] spot[y] by {
            assert(items[spot[x]] == all[x] && items[spot[y]] == all[y]);
            assert(all[x].row != all[y].row);
        }
    }
    lemma_order_has(spot, items.len(), j);
    let m = choose|m: int| 0 <= m < spot.len() && spot[m] == j;
    assert(items[spot[m]] == all[m]);
    m
}

/// The first or the last of some items in the order of their places.
proof fn lemma_sorted_end(by: Seq<By>, items: Seq<Item>, values: Seq<Value>, last: bool)
    requires
        by.len() == 1,
        by[0].dir is Asc,
        by[0].missing is First <==> last,
        items.len() == values.len(),
        items.len() > 0,
        forall|i: int| 0 <= i < items.len() ==> (#[trigger] items[i]).place == seq![key(values[i])],
        forall|i: int, j: int|
            0 <= i < j < items.len() ==> (#[trigger] items[i]).row != (#[trigger] items[j]).row,
    ensures
        ({
            let all = sorted(items, |x: Item, y: Item| places(by, x.place, y.place, by.len()));
            &&& all.len() == items.len()
            &&& exists|k: int|
                0 <= k < items.len() && #[trigger] items[k] == all[if last {
                    all.len() - 1
                } else {
                    0
                }] && forall|j: int|
                    0 <= j < items.len() ==> !is_past(#[trigger] values[j], values[k], last)
        }),
{
    let cmp = |x: Item, y: Item| places(by, x.place, y.place, by.len());
    let row = |i: Item| i.row;
    assert forall|a: Item, b: Item| #[trigger] cmp(b, a) == turned(cmp(a, b)) by {
        super::super::rows::lemma_places_order(by, a.place, b.place, a.place, 1);
    }
    assert forall|a: Item, b: Item, c: Item|
        !(#[trigger] cmp(a, b) is After) && !(#[trigger] cmp(b, c) is After) implies !(cmp(
        a,
        c,
    ) is After) by {
        super::super::rows::lemma_places_order(by, a.place, b.place, c.place, 1);
    }
    lemma_sorted_order(items, cmp, row);
    let all = sorted(items, cmp);
    let e = if last {
        all.len() - 1
    } else {
        0
    };
    assert(items.contains(all[e]));
    let k = choose|k: int| 0 <= k < items.len() && items[k] == all[e];
    assert forall|i: int, j: int| 0 <= i < j < all.len() implies (#[trigger] all[i]).row != (
    #[trigger] all[j]).row by {
        assert(row(all[i]) != row(all[j]));
    }
    assert forall|j: int| 0 <= j < items.len() implies !is_past(
        #[trigger] values[j],
        values[k],
        last,
    ) by {
        let m = lemma_item_there(items, all, j);
        lemma_one_place(by, values[k], values[j], last);
        lemma_one_place(by, values[j], values[k], last);
        if m < e {
            assert(!(cmp(all[m], all[e]) is After));
        } else if m > e {
            assert(!(cmp(all[e], all[m]) is After));
        } else {
            assert(items[j].place == items[k].place);
            assert(seq![key(values[j])][0] == seq![key(values[k])][0]);
            super::super::rows::lemma_key_turn(key(values[k]), key(values[k]));
        }
    }
}

/// What one row gives an aggregate that goes by an order.
#[verifier::spinoff_prover]
proof fn lemma_row_ranked(
    w: World,
    a: means::Aggregate,
    rows: Table,
    row: int,
    here: Scope,
    v: Value,
    by: Value,
)
    requires
        is_ranked(a),
        a.of matches Some(x) && gives(w, x, here.on(row as nat, rows[row].row), v),
        gives(
            w,
            a.order->Some_0->Set_0[0].by,
            here.on(row as nat, rows[row].row).element(0, "value"@, one(v)),
            by,
        ),
    ensures
        row_items(agg(w, a), rows, row, here) == Ok::<Seq<Item>, Stop>(
            seq![Item { value: one(v), row, place: seq![key(by)] }],
        ),
{
    reveal(agg);
    reveal(gives);
    reveal(opentide_semantics::meaning::ordering);
    reveal(opentide_semantics::meaning::by);
    reveal_with_fuel(each_row, 2);
    reveal_with_fuel(each, 2);
    let made = agg(w, a);
    let there = here.on(row as nat, rows[row].row);
    assert(alike(there.part(0), there));
    assert(made.of is Some && (made.of->Some_0)(there.part(0)) == Ok::<Value, Stop>(v));
    let order = made.order->Some_0;
    let under = there.element(0, "value"@, one(v));
    assert(order.len() == 1);
    assert(alike(under.part(0), under));
    let reads = order.map_values(|b: By| b.term);
    assert(reads.len() == 1);
    assert((reads[0])(under.part(0)) == Ok::<Value, Stop>(by));
    let read = opentide_semantics::keys::read_all(reads, under);
    assert(read matches Ok(vs) && vs =~= seq![by]);
    assert(place_of(order, under) matches Ok(place) && place =~= seq![key(by)]);
    let out = row_items(made, rows, row, here);
    assert(out matches Ok(items) && items =~= seq![
        Item { value: one(v), row, place: seq![key(by)] },
    ]);
}

/// What the `first` or the `last` of some rows in an order says of them.
#[verifier::spinoff_prover]
proof fn lemma_exact_ranked(
    w: World,
    a: means::Aggregate,
    table: Table,
    members: Seq<int>,
    turn: Site,
    own: Scope,
    value: spec_fn(Record) -> Value,
    good: spec_fn(Record) -> bool,
)
    requires
        is_ranked(a),
        a.of matches Some(x) && forall|here: Scope|
            #![trigger within(here, own)]
            within(here, own) && good(here.row) ==> gives(w, x, here, pair_in(value(here.row)).0),
        ranks_as(w, a, own, value, good),
        are_rows(members, table.len()),
        forall|i: int| 0 <= i < table.len() ==> good(#[trigger] table[i].row),
    ensures
        opentide_semantics::aggregate::values_in_turn(
            w.env,
            agg(w, a),
            table,
            members,
            turn,
            own,
        ) matches Ok(every) && is_end(
            pairs_of(table, members, value),
            a.agg is Last,
            aggregated(w.env, a, every, present(every)),
        ) && every == values_as(w, a, table, members, turn, own.site, value),
{
    let made = agg(w, a);
    let last = a.agg is Last;
    let there = Scope { site: turn, ..own };
    let rows = in_picked_order(w.env, table, members, there);
    assert(as_ordered(picked(w.env, turn, table.len()), members) == rows);
    lemma_picked_rows(w.env, table, members, there);
    let pairs = pairs_of(table, members, value);
    let mine = pairs_of(table, rows, value);
    let all = Seq::new(
        rows.len(),
        |k: int| Item { value: one(mine[k].0), row: rows[k], place: seq![key(mine[k].1)] },
    );
    let f = |k: int| row_items(made, table, rows[k], own);
    assert forall|k: int| 0 <= k < rows.len() implies #[trigger] f(k) == Ok::<Seq<Item>, Stop>(
        seq![all[k]],
    ) by {
        assert(members.contains(rows[k]));
        let j = choose|j: int| 0 <= j < members.len() && members[j] == rows[k];
        assert(0 <= members[j] < table.len());
        let here = own.on(rows[k] as nat, table[rows[k]].row);
        assert(within(here, own) && good(here.row));
        let p = pair_in(value(here.row));
        assert(mine[k] == p);
        assert(gives(w, a.order->Some_0->Set_0[0].by, here.element(0, "value"@, one(p.0)), p.1));
        lemma_row_ranked(w, a, table, rows[k], own, p.0, p.1);
    }
    super::super::lemma_each_one(rows.len(), f, all);
    assert(all.take(rows.len() as int) =~= all);
    assert(items_of(made, table, rows, own) == each_row(rows.len(), f)) by {
        broadcast use lemma_same_rows;

        assert(items_of(made, table, rows, own) =~= each_row(rows.len(), f));
    }
    reveal(agg);
    reveal(opentide_semantics::meaning::ordering);
    reveal(opentide_semantics::meaning::by);
    let by = made.order->Some_0;
    assert(by.len() == 1 && by[0].dir is Asc && (by[0].missing is First <==> last));
    let sort = sorted(all, |x: Item, y: Item| places(by, x.place, y.place, by.len()));
    let every = sort.map_values(|i: Item| i.value);
    let given = opentide_semantics::aggregate::values_in_turn(
        w.env,
        made,
        table,
        members,
        turn,
        own,
    );
    assert(given == Ok::<Seq<Value>, Stop>(every));
    let v = aggregated(w.env, a, every, present(every));
    if rows.len() == 0 {
        assert(all.len() == 0 && every.len() == 0);
        assert(pairs.len() == 0);
    } else {
        let values = Seq::new(rows.len(), |k: int| mine[k].1);
        lemma_sorted_end(by, all, values, last);
        let e = if last {
            sort.len() - 1
        } else {
            0
        };
        let k = choose|k: int|
            0 <= k < all.len() && #[trigger] all[k] == sort[e] && forall|j: int|
                0 <= j < all.len() ==> !is_past(#[trigger] values[j], values[k], last);
        assert(v == every[e]);
        assert(every[e] == sort[e].value);
        assert(v == one(mine[k].0));
        assert(members.contains(rows[k]));
        let n = choose|n: int| 0 <= n < members.len() && members[n] == rows[k];
        assert(pairs[n] == mine[k]);
        assert forall|j: int| 0 <= j < pairs.len() implies !is_past(
            (#[trigger] pairs[j]).1,
            pairs[n].1,
            last,
        ) by {
            assert(members.contains(members[j]));
            assert(rows.contains(members[j]));
            let m = choose|m: int| 0 <= m < rows.len() && rows[m] == members[j];
            assert(mine[m] == pairs[j]);
            assert(!is_past(values[m], values[k], last));
        }
    }
}

/// The values that an aggregate reads of some rows, in the order that the engine reads them:
/// for the `first` or the `last` in the order of one term, where `turn` is the place of the
/// node's one order of its rows; else in one that it picks for the aggregate, at `site`.
pub open spec fn values_as(
    w: World,
    a: means::Aggregate,
    table: Table,
    members: Seq<int>,
    turn: Site,
    site: Site,
    value: spec_fn(Record) -> Value,
) -> Seq<Value> {
    if is_ranked(a) {
        let rows = as_ordered(picked(w.env, turn, table.len()), members);
        let pairs = pairs_of(table, rows, value);
        let by = agg(w, a).order->Some_0;
        sorted(
            Seq::new(
                rows.len(),
                |k: int|
                    Item { value: one(pairs[k].0), row: rows[k], place: seq![key(pairs[k].1)] },
            ),
            |x: Item, y: Item| places(by, x.place, y.place, by.len()),
        ).map_values(|i: Item| i.value)
    } else {
        let values = read_of(a.each, table, members, value);
        let every = picked(w.env, site, values.len()).map_values(|i: int| values[i]);
        if is_arranged(a) {
            sorted(every, stand(is_falling(a)))
        } else {
            every
        }
    }
}

/// What an aggregate over some rows is: [`is_told`] with what the engine picks. Of the place
/// where it is read, only the order that is picked there and the estimate that is made there
/// count.
pub open spec fn aggregate_as(
    w: World,
    a: means::Aggregate,
    table: Table,
    members: Seq<int>,
    turn: Site,
    site: Site,
    value: Option<spec_fn(Record) -> Value>,
) -> Value {
    let (every, v, many) = match value {
        None => (Seq::<Value>::empty(), Value::Int(members.len() as int), members.len()),
        Some(value) => {
            let every = values_as(w, a, table, members, turn, site, value);
            (every, aggregated(w.env, a, every, present(every)), present(every).len())
        },
    };
    match a.estimate {
        None => v,
        Some(said) => {
            let given = (w.env.estimates)(site, v);
            if allows(w.env, a, said, present(every), v, many, given) {
                given
            } else {
                v
            }
        },
    }
}

/// An aggregate with nothing to read has no items.
proof fn lemma_no_items(
    w: World,
    a: means::Aggregate,
    table: Table,
    members: Seq<int>,
    turn: Site,
    own: Scope,
)
    requires
        a.of is None,
        a.order is None,
    ensures
        opentide_semantics::aggregate::values_in_turn(w.env, agg(w, a), table, members, turn, own)
            == Ok::<Seq<Value>, Stop>(Seq::empty()),
{
    reveal(agg);
    let made = agg(w, a);
    assert(made.of is None && made.order is None);
    assert forall|rows: Seq<int>| #[trigger]
        items_of(made, table, rows, own) == Ok::<Seq<Item>, Stop>(Seq::empty()) by {
        let f = |k: int| row_items(made, table, rows[k], own);
        lemma_nothing_each(rows.len(), f);
        broadcast use lemma_same_rows;

        assert(items_of(made, table, rows, own) =~= each_row(rows.len(), f));
    }
    let none = Seq::<Item>::empty();
    assert(shuffled(w.env, own.site, none) =~= none);
    assert(none.map_values(|i: Item| i.value) =~= Seq::<Value>::empty());
}

/// Nothing of each row is nothing.
proof fn lemma_nothing_each(n: nat, f: spec_fn(int) -> Fate<Seq<Item>>)
    requires
        forall|k: int| 0 <= k < n ==> #[trigger] f(k) == Ok::<Seq<Item>, Stop>(Seq::empty()),
    ensures
        each_row(n, f) == Ok::<Seq<Item>, Stop>(Seq::empty()),
    decreases n,
{
    if n > 0 {
        lemma_nothing_each((n - 1) as nat, f);
        assert(f(n - 1) == Ok::<Seq<Item>, Stop>(Seq::empty()));
        assert(Seq::<Item>::empty() + Seq::<Item>::empty() =~= Seq::<Item>::empty());
    }
}

/// The places of the items of an aggregate that lists its values in their own order.
proof fn lemma_items_arranged(f: spec_fn(int) -> Fate<Seq<Item>>, n: nat)
    requires
        forall|k: int|
            0 <= k < n ==> (#[trigger] f(k) matches Ok(items) && forall|i: int|
                0 <= i < items.len() ==> (#[trigger] items[i]).place == seq![key(items[i].value)]),
    ensures
        each_row(n, f) matches Ok(items) && forall|i: int|
            0 <= i < items.len() ==> (#[trigger] items[i]).place == seq![key(items[i].value)],
    decreases n,
{
    if n > 0 {
        let k = (n - 1) as nat;
        lemma_items_arranged(f, k);
        assert(f(k as int) is Ok);
        let (before, more) = (each_row(k, f)->Ok_0, f(k as int)->Ok_0);
        assert forall|i: int| 0 <= i < (before + more).len() implies (#[trigger] (before
            + more)[i]).place == seq![key((before + more)[i].value)] by {
            if i >= before.len() {
                assert((before + more)[i] == more[i - before.len()]);
            }
        }
    }
}

/// What an aggregate that lists its values in their own order gives of some rows.
#[verifier::spinoff_prover]
proof fn lemma_exact_arranged(
    w: World,
    a: means::Aggregate,
    table: Table,
    members: Seq<int>,
    turn: Site,
    own: Scope,
    value: spec_fn(Record) -> Value,
    good: spec_fn(Record) -> bool,
)
    requires
        is_arranged(a),
        a.of matches Some(x) && forall|here: Scope|
            #![trigger within(here, own)]
            within(here, own) && good(here.row) ==> gives(w, x, here, value(here.row)),
        sorts_itself(w, a, own),
        are_rows(members, table.len()),
        forall|i: int| 0 <= i < table.len() ==> good(#[trigger] table[i].row),
    ensures
        opentide_semantics::aggregate::values_in_turn(
            w.env,
            agg(w, a),
            table,
            members,
            turn,
            own,
        ) matches Ok(every) && is_exactly(
            w.env,
            a,
            table,
            members,
            Some(value),
            aggregated(w.env, a, every, present(every)),
        ) && every == values_as(w, a, table, members, turn, own.site, value),
{
    let made = agg(w, a);
    let f = |k: int| row_items(made, table, members[k], own);
    assert forall|k: int| 0 <= k < members.len() implies (#[trigger] f(k) matches Ok(items)
        && items.map_values(|i: Item| i.value) == elements_of(a.each, value(table[members[k]].row))
        && forall|i: int|
        0 <= i < items.len() ==> (#[trigger] items[i]).place == seq![key(items[i].value)]) by {
        let there = own.on(members[k] as nat, table[members[k]].row);
        assert(within(there, own));
        assert(0 <= members[k] < table.len());
        assert(good(there.row));
        let v = value(table[members[k]].row);
        lemma_row_arranged(w, a, table, members[k], own, v);
        let items = f(k)->Ok_0;
        assert(items.map_values(|i: Item| i.value) =~= elements_of(a.each, v));
    }
    lemma_items_each(f, a.each, table, members, value, members.len());
    lemma_items_arranged(f, members.len());
    assert(members.take(members.len() as int) =~= members);
    reveal(agg);
    assert(items_of(made, table, members, own) == each_row(members.len(), f)) by {
        broadcast use lemma_same_rows;

        assert(items_of(made, table, members, own) =~= each_row(members.len(), f));
    }
    let items = items_of(made, table, members, own)->Ok_0;
    let values = read_of(a.each, table, members, value);
    let order = picked(w.env, own.site, items.len());
    assert(is_order(order, values.len())) by {
        assert(is_order(Seq::new(items.len(), |i: int| i), items.len()));
    }
    let mixed = shuffled(w.env, own.site, items);
    let first = order.map_values(|i: int| values[i]);
    assert forall|k: int| 0 <= k < order.len() implies #[trigger] first[k]
        == items[order[k]].value by {
        assert(items.map_values(|i: Item| i.value)[order[k]] == items[order[k]].value);
    }
    assert(first =~= mixed.map_values(|i: Item| i.value));
    reveal(opentide_semantics::meaning::ordering);
    reveal(opentide_semantics::meaning::by);
    let by = made.order->Some_0;
    let falling = is_falling(a);
    assert(by.len() == 1 && by[0].missing is Last && (by[0].dir is Desc <==> falling));
    let cmp = |x: Item, y: Item| places(by, x.place, y.place, by.len());
    assert forall|i: int, j: int| 0 <= i < mixed.len() && 0 <= j < mixed.len() implies cmp(
        #[trigger] mixed[i],
        #[trigger] mixed[j],
    ) == stand(falling)(mixed[i].value, mixed[j].value) by {
        let (x, y) = (items[order[i]], items[order[j]]);
        assert(x.place == seq![key(x.value)] && y.place == seq![key(y.value)]);
        reveal_with_fuel(places, 2);
    }
    lemma_sorted_mapped(mixed, cmp, stand(falling), |i: Item| i.value);
    let every = sorted(mixed, cmp).map_values(|i: Item| i.value);
    assert(every == sorted(first, stand(falling)));
    let again = lemma_sorted_in_turn(first, falling);
    let whole = again.map_values(|i: int| order[i]);
    assert(every =~= whole.map_values(|i: int| values[i])) by {
        assert forall|k: int| 0 <= k < again.len() implies #[trigger] every[k]
            == values[whole[k]] by {
            assert(first[again[k]] == values[order[again[k]]]);
        }
    }
    assert(is_order(whole, values.len())) by {
        assert forall|i: int, j: int| 0 <= i < j < whole.len() implies #[trigger] whole[i]
            != #[trigger] whole[j] by {
            let (p, q) = (again[i], again[j]);
            assert(p != q);
            if p < q {
                assert(order[p] != order[q]);
            } else {
                assert(order[q] != order[p]);
            }
        }
    }
    assert(every =~= whole.map_values(|i: int| read_of(a.each, table, members, value)[i]));
}

/// An aggregate over some rows says what [`is_told`] asks of those that it reads, and it is
/// [`aggregate_as`].
#[verifier::spinoff_prover]
proof fn lemma_aggregate_each(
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
        reads_as(w, a, here, value, only, good),
        are_rows(members, table.len()),
        forall|i: int| 0 <= i < table.len() ==> good(#[trigger] table[i].row),
    ensures
        aggregate(w.env, agg(w, a), table, members, turn, here) matches Ok(v) && is_told(
            w.env,
            a,
            table,
            counted(table, members, only),
            value,
            v,
        ) && v == aggregate_as(
            w,
            a,
            table,
            counted(table, members, only),
            turn,
            own_scope(a, here).site,
            value,
        ),
{
    reveal(agg);
    reveal(opentide_semantics::meaning::says);
    let made = agg(w, a);
    assert(made.agg == a);
    assert(made.of is None <==> a.of is None);
    let own = own_scope(a, here);
    let read_rows = counted(table, members, only);
    if a.condition is Some {
        let c = a.condition->Some_0;
        let says = made.condition->Some_0;
        let holds = only->Some_0;
        assert forall|there: Scope|
            #![trigger says(there)]
            within(there, own.part(1)) && good(there.row) implies (says(there) matches Ok(t) && (
        t is True <==> holds(there.row))) by {
            assert(within(there, here));
            assert(tells(w, c, there, holds(there.row)));
            reveal(tells);
            assert(alike(there, there));
        }
        lemma_only(says, table, members, own.part(1), holds, good);
        lemma_some_rows(members, |i: int| holds(table[i].row), table.len());
        assert(read_rows =~= members.filter(|i: int| holds(table[i].row)));
    } else {
        assert(made.condition is None);
    }
    assert(are_rows(read_rows, table.len()));
    let whole = opentide_semantics::aggregate::exact(w.env, made, table, members, turn, own);
    if is_ranked(a) {
        let read = value->Some_0;
        assert(ranks_as(w, a, own, read, good)) by {
            assert forall|there: Scope, x: Value|
                #![trigger there.element(0, "value"@, x)]
                within(there, own) && good(there.row) implies gives(
                w,
                a.order->Some_0->Set_0[0].by,
                there.element(0, "value"@, x),
                pair_in(read(there.row)).1,
            ) by {
                assert(within(there, here));
            }
        }
        assert forall|there: Scope|
            #![trigger within(there, own)]
            within(there, own) && good(there.row) implies gives(
            w,
            a.of->Some_0,
            there,
            pair_in(read(there.row)).0,
        ) by {
            assert(within(there, here));
        }
        lemma_exact_ranked(w, a, table, read_rows, turn, own, read, good);
    } else if is_arranged(a) {
        let read = value->Some_0;
        assert(sorts_itself(w, a, own)) by {
            assert forall|there: Scope, j: nat, x: Value|
                #![trigger there.element(j, "value"@, x)]
                within(there, own) implies gives(
                w,
                a.order->Some_0->Set_0[0].by,
                there.element(j, "value"@, x),
                x,
            ) by {
                assert(within(there, here));
            }
        }
        assert forall|there: Scope|
            #![trigger within(there, own)]
            within(there, own) && good(there.row) implies gives(
            w,
            a.of->Some_0,
            there,
            read(there.row),
        ) by {
            assert(within(there, here));
        }
        lemma_exact_arranged(w, a, table, read_rows, turn, own, read, good);
    } else if a.of is Some {
        assert(made.order is None);
        let read = value->Some_0;
        let f = |k: int| row_items(made, table, read_rows[k], own);
        assert forall|k: int| 0 <= k < read_rows.len() implies (#[trigger] f(k) matches Ok(items)
            && items.map_values(|i: Item| i.value) == elements_of(
            a.each,
            read(table[read_rows[k]].row),
        )) by {
            let there = own.on(read_rows[k] as nat, table[read_rows[k]].row);
            assert(within(there, here));
            assert(0 <= read_rows[k] < table.len());
            assert(good(there.row));
            lemma_row_items(w, a, table, read_rows[k], own, read(table[read_rows[k]].row));
        }
        lemma_items_each(f, a.each, table, read_rows, read, read_rows.len());
        assert(read_rows.take(read_rows.len() as int) =~= read_rows);
        assert(items_of(made, table, read_rows, own) == each_row(read_rows.len(), f)) by {
            broadcast use lemma_same_rows;

            assert(items_of(made, table, read_rows, own) =~= each_row(read_rows.len(), f));
        }
        let items = items_of(made, table, read_rows, own)->Ok_0;
        let values = read_of(a.each, table, read_rows, read);
        assert(items.map_values(|i: Item| i.value) == values);
        let order = picked(w.env, own.site, items.len());
        assert(is_order(order, values.len())) by {
            assert(is_order(Seq::new(items.len(), |i: int| i), items.len()));
        }
        let every = order.map_values(|i: int| values[i]);
        assert forall|k: int| 0 <= k < order.len() implies #[trigger] every[k]
            == items[order[k]].value by {
            assert(items.map_values(|i: Item| i.value)[order[k]] == items[order[k]].value);
        }
        assert(every =~= shuffled(w.env, own.site, items).map_values(|i: Item| i.value));
        assert(every == values_as(w, a, table, read_rows, turn, own.site, read));
        assert(is_exactly(
            w.env,
            a,
            table,
            read_rows,
            value,
            aggregated(w.env, a, every, present(every)),
        ));
    }
    assert(whole matches Ok((v, _)) && is_exactly(w.env, a, table, read_rows, value, v));
    if a.of is None {
        lemma_no_items(w, a, table, read_rows, turn, own);
    }
}

/// What each aggregate of a `group` says of some of its rows.
proof fn lemma_aggregates_each(
    w: World,
    aggs: Seq<means::Aggregate>,
    at: Scope,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
    table: Table,
    names: Seq<Text>,
    g: Group,
    turn: Site,
    here: Scope,
)
    requires
        read_each(w, aggs, at, read, only, good),
        within(here, at),
        are_rows(g.rows, table.len()),
        forall|i: int| 0 <= i < table.len() ==> good(#[trigger] table[i].row),
    ensures
        nodes::aggregates(w.env, aggs_of(w, aggs), table, g.rows, turn, here) matches Ok(more)
            && is_row_each(
            w.env,
            table,
            names,
            aggs,
            read,
            only,
            g,
            Tuple {
                row: over(over(Seq::empty(), key_columns(names, g.values)), more),
                behind: behind(those(table, g.rows)),
            },
        ),
{
    reveal(opentide_semantics::meaning::aggs);
    reveal(agg);
    let made = aggs_of(w, aggs);
    let n = aggs.len();
    let f = |i: int| aggregate(w.env, made[i], table, g.rows, turn, here);
    assert(made.len() == n);
    assert forall|k: int| 0 <= k < n implies (#[trigger] f(k)) is Ok && is_told(
        w.env,
        aggs[k],
        table,
        counted(table, g.rows, only[k]),
        read[k],
        f(k)->Ok_0,
    ) by {
        let a = aggs[k];
        assert(made[k] == agg(w, a));
        assert(reads_as(w, a, at, read[k], only[k], good));
        assert(reads_as(w, a, here, read[k], only[k], good)) by {
            assert forall|there: Scope| #[trigger] within(there, here) implies within(
                there,
                at,
            ) by {}
            if is_ranked(a) {
                assert forall|there: Scope, x: Value|
                    #![trigger there.element(0, "value"@, x)]
                    within(there, here) && good(there.row) implies gives(
                    w,
                    a.order->Some_0->Set_0[0].by,
                    there.element(0, "value"@, x),
                    pair_in((read[k]->Some_0)(there.row)).1,
                ) by {
                    assert(within(there, at));
                }
            }
        }
        lemma_aggregate_each(w, a, table, g.rows, turn, here, read[k], only[k], good);
    }
    lemma_each(n, f);
    let said = each(n, f)->Ok_0;
    assert forall|k: int| 0 <= k < n implies is_told(
        w.env,
        aggs[k],
        table,
        counted(table, g.rows, only[k]),
        read[k],
        #[trigger] said[k],
    ) by {
        assert(f(k) == Ok::<Value, Stop>(said[k]));
        assert(f(k) is Ok);
    }
    let more = nodes::aggregates(w.env, made, table, g.rows, turn, here);
    assert forall|k: int| 0 <= k < n implies (#[trigger] made[k]).agg.name == aggs[k].name by {
        assert(made[k] == agg(w, aggs[k]));
    }
    assert(more->Ok_0 =~= Seq::new(n, |k: int| (aggs[k].name, said[k])));
    assert(said.len() == n);
    assert(key_columns(names, g.values) =~= Seq::new(
        names.len(),
        |c: int| (names[c], with_ints(g.values[c])),
    ));
}

/// The row of each group, where the node's groups are these.
proof fn lemma_group_rows_each(
    w: World,
    rows: Table,
    names: Seq<Text>,
    by: KeyedBy,
    aggs: Seq<means::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
    top: Scope,
    at: Scope,
    groups: Seq<Group>,
)
    requires
        read_each(w, aggs, top, read, only, good),
        forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
        within(at, top),
        forall|g: int|
            0 <= g < groups.len() ==> are_rows((#[trigger] groups[g]).rows, rows.len())
                && groups[g].values.len() == names.len(),
    ensures
        each_row(
            groups.len(),
            group_step(w.env, rows, names, by, aggs_of(w, aggs), at, groups),
        ) matches Ok(out) && out.len() == groups.len() && forall|g: int|
            0 <= g < groups.len() ==> is_row_each(
                w.env,
                rows,
                names,
                aggs,
                read,
                only,
                groups[g],
                #[trigger] out[g],
            ),
{
    let made = aggs_of(w, aggs);
    let n = groups.len();
    let f = group_step(w.env, rows, names, by, made, at, groups);
    let out = Seq::new(n, |k: int| f(k)->Ok_0[0]);
    assert forall|k: int| 0 <= k < n implies #[trigger] f(k) == Ok::<Table, Stop>(seq![out[k]])
        && is_row_each(w.env, rows, names, aggs, read, only, groups[k], out[k]) by {
        let g = groups[k];
        assert(are_rows(g.rows, rows.len()) && g.values.len() == names.len());
        assert(within(at.part(3), top));
        let own = at.part(3).part(k as nat);
        lemma_aggregates_each(w, aggs, top, read, only, good, rows, names, g, at.part(3).site, own);
        assert(f(k)->Ok_0 =~= seq![out[k]]);
    }
    super::super::lemma_each_one(n, f, out);
    assert(out.take(n as int) =~= out);
}

/// Each part of a key of a row is one of the ways to take its term's value.
pub proof fn lemma_key_parts(
    missing: MissingKey,
    list: ListKey,
    values: Seq<Value>,
    key: Seq<Value>,
)
    requires
        !(missing is Drop),
        keys_in(missing, list, values).contains(key),
    ensures
        key.len() == values.len(),
        forall|c: int| 0 <= c < key.len() ==> choices(values[c], list).contains(#[trigger] key[c]),
{
    let columns = values.map_values(|v: Value| choices(v, list));
    let ways = product(columns);
    lemma_different(ways);
    let found = different_keys(ways);
    let i = choose|i: int| 0 <= i < found.len() && found[i] == key;
    assert(ways.contains(found[i]));
    super::super::unordered::lemma_product_has(columns, key);
    assert forall|c: int| 0 <= c < key.len() implies choices(values[c], list).contains(
        #[trigger] key[c],
    ) by {
        assert(columns[c].contains(key[c]));
    }
}

/// Whether these are the groups of a `group` with these keys, `none` saying that no rows
/// still make one.
pub open spec fn are_groups(
    rows: Table,
    names: nat,
    none: bool,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<Group>,
) -> bool {
    if rows.len() == 0 && names == 0 && none {
        groups == seq![Group { values: Seq::empty(), rows: Seq::empty() }]
    } else {
        is_grouped(rows, keys, groups)
    }
}

/// [`super::lemma_group_on`] for aggregates that may read each element of a list, and may
/// be estimates.
#[verifier::spinoff_prover]
pub proof fn lemma_group_each(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Group { names, keys, aggs, max_groups, past, on_empty, .. } && {
            &&& names.len() == keys.terms.len()
            &&& max_groups is None
            &&& !(taken(w.env, keys.list) is Every)
            &&& keys.missing matches Some(missing) ==> !(taken(w.env, missing) is Alone)
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < keys.terms.len()
                    ==> #[trigger] gives(w, keys.terms[k], here, values(here.row)[k])
            &&& forall|row: Record| (#[trigger] values(row)).len() == keys.terms.len()
            &&& read_each(w, aggs, at, read, only, good)
        },
        table(w, *p->Group_input, at.part(0)) matches Ok(rows) && forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        table(w, *p->Group_input, at.part(0)) matches Ok(rows) && table(w, p, at) matches Ok(out)
            && exists|groups: Seq<Group>|
            #![trigger groups.len()]
            {
                &&& out.len() == groups.len()
                &&& are_groups(
                    rows,
                    p->Group_names.len(),
                    p->Group_on_empty matches Some(o) && taken(w.env, o) is Row,
                    keys_by(w.env, p->Group_keys, values),
                    groups,
                )
                &&& forall|g: int|
                    0 <= g < groups.len() ==> is_row_each(
                        w.env,
                        rows,
                        p->Group_names,
                        p->Group_aggs,
                        read,
                        only,
                        groups[g],
                        #[trigger] out[g],
                    )
            },
{
    group_is(w, p, at);
    let (names, keys, aggs) = (p->Group_names, p->Group_keys, p->Group_aggs);
    let rows = table(w, *p->Group_input, at.part(0))->Ok_0;
    let top = at.part(9);
    let by = keyed(w, keys);
    let of = keys_by(w.env, keys, values);
    let on_empty = taken_if(w.env, p->Group_on_empty);
    assert(within(top, at));
    assert(within(top.part(0), at));
    lemma_rows_keys(w, keys, top.part(0), rows, values, good);
    lemma_wide_keys(w.env, keys, values);
    assert(by.terms.len() == keys.terms.len()) by {
        reveal(opentide_semantics::meaning::keyed);
        reveal(opentide_semantics::meaning::reads);
    }
    if rows.len() > 0 && names.len() == 0 {
        let here = top.part(0).on(0, rows[0].row);
        super::super::lemma_no_keys(by, here);
        assert(of(rows[0].row).map_values(|k: Seq<Value>| Some(k)).len() == 1);
    }
    lemma_all_grouped(by, rows, top.part(0), of);
    let found = grouped_by(by, rows, top.part(0), rows.len())->Ok_0;
    let whole = rows.len() == 0 && names.len() == 0 && on_empty == Some(OnEmpty::Row);
    if rows.len() == 0 {
        assert(found.groups.len() == 0) by {
            if found.groups.len() > 0 {
                lemma_members(rows, of, found.groups, 0);
                assert(found.groups[0].rows.len() > 0);
                assert(0 <= found.groups[0].rows[0] < rows.len());
            }
        }
    } else if names.len() == 0 {
        assert(of(rows[0].row).len() > 0);
        assert(in_a_group(found.groups, of(rows[0].row)[0]));
    }
    let groups = if whole {
        seq![Group { values: Seq::empty(), rows: Seq::empty() }]
    } else {
        found.groups
    };
    assert forall|g: int| 0 <= g < groups.len() implies are_rows(
        (#[trigger] groups[g]).rows,
        rows.len(),
    ) && groups[g].values.len() == names.len() by {
        if !whole {
            lemma_members(rows, of, groups, g);
            let first = groups[g].rows[0];
            assert(of(rows[first].row).contains(groups[g].values));
            assert(all_wide(of(rows[first].row), names.len()));
        }
    }
    let past = taken_if(w.env, p->Group_past);
    lemma_group_steps(w.env, rows, names, by, aggs_of(w, aggs), past, on_empty, top, found, groups);
    lemma_group_rows_each(w, rows, names, by, aggs, read, only, good, at, top, groups);
    assert(groups.len() >= 0);
}

} // verus!
