//! What the module's `last` aggregate gives where its rows are in the order of their times:
//! the value of a row that no row with a value is later than. `selectLast()` is such an
//! aggregate for each of its fields ("the field value of the most recent event with that
//! field", functions-selectlast). It holds for any rows of a table, so for all of them and
//! for those of one group, whatever order the engine picks for rows of one time.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{AggregateOf, Item, exact, items_of, rows_in};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Site, Table, each_row, is_order, picked, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{placed, present, sorted};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{By, as_ordered, places, times_in};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Record, Text, Value, key, keys, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::flow::a_time;
#[cfg(verus_keep_ghost)]
use super::super::stages::aggregates::{latest_has, newer};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Events, there};
#[cfg(verus_keep_ghost)]
use crate::told::lemma_is_order;

verus! {

// ---- Rows in the order the engine picks
/// A row that stands among some, stands among them at least once.
proof fn lemma_times_in(rows: Seq<int>, row: int)
    ensures
        times_in(rows, row) > 0 <==> rows.contains(row),
    decreases rows.len(),
{
    reveal_with_fuel(times_in, 2);
    if rows.len() > 0 {
        let less = rows.drop_last();
        lemma_times_in(less, row);
        if rows.contains(row) && rows.last() != row {
            let k = choose|k: int| 0 <= k < rows.len() && rows[k] == row;
            assert(less[k] == row);
        }
        if less.contains(row) {
            let k = choose|k: int| 0 <= k < less.len() && less[k] == row;
            assert(rows[k] == row);
        }
        if rows.last() == row {
            assert(rows[rows.len() - 1] == row);
        }
    }
}

/// Rows in an order are those rows that the order has.
proof fn lemma_as_ordered_has(order: Seq<int>, rows: Seq<int>, x: int)
    ensures
        as_ordered(order, rows).contains(x) <==> order.contains(x) && rows.contains(x),
    decreases order.len(),
{
    reveal_with_fuel(as_ordered, 2);
    if order.len() > 0 {
        let (less, last) = (order.drop_last(), order.last());
        lemma_as_ordered_has(less, rows, x);
        lemma_times_in(rows, last);
        let front = as_ordered(less, rows);
        let more = Seq::new(times_in(rows, last), |k: int| last);
        let all = as_ordered(order, rows);
        assert(all =~= front + more);
        assert(order.contains(x) <==> less.contains(x) || x == last) by {
            if order.contains(x) && x != last {
                let k = choose|k: int| 0 <= k < order.len() && order[k] == x;
                assert(less[k] == x);
            }
            if less.contains(x) {
                let k = choose|k: int| 0 <= k < less.len() && less[k] == x;
                assert(order[k] == x);
            }
            if x == last {
                assert(order[order.len() - 1] == x);
            }
        }
        assert(all.contains(x) <==> front.contains(x) || more.contains(x)) by {
            if all.contains(x) {
                let k = choose|k: int| 0 <= k < all.len() && all[k] == x;
                if k < front.len() {
                    assert(front[k] == x);
                } else {
                    assert(more[k - front.len()] == x);
                }
            }
            if front.contains(x) {
                let k = choose|k: int| 0 <= k < front.len() && front[k] == x;
                assert(all[k] == x);
            }
            if more.contains(x) {
                let k = choose|k: int| 0 <= k < more.len() && more[k] == x;
                assert(all[front.len() + k] == x);
            }
        }
        assert(more.contains(x) <==> x == last && rows.contains(x)) by {
            if x == last && rows.contains(x) {
                assert(more[0] == x);
            }
        }
    }
}

// ---- A sort by a number
/// Whether `by` puts an item behind another exactly where its number is greater.
pub open spec fn by_number<T>(
    by: spec_fn(T, T) -> Order,
    number: spec_fn(T) -> int,
    all: Seq<T>,
) -> bool {
    forall|a: T, b: T|
        all.contains(a) && all.contains(b) ==> ((#[trigger] by(a, b)) is After <==> number(a)
            > number(b))
}

/// Whether no item stands behind one with a greater number.
pub open spec fn rising<T>(s: Seq<T>, number: spec_fn(T) -> int) -> bool {
    forall|i: int, j: int|
        0 <= i < j < s.len() ==> number(#[trigger] s[i]) <= number(#[trigger] s[j])
}

proof fn lemma_push_has<T>(s: Seq<T>, x: T)
    ensures
        forall|y: T| #[trigger] s.push(x).contains(y) <==> s.contains(y) || y == x,
{
    assert forall|y: T| #[trigger] s.push(x).contains(y) <==> s.contains(y) || y == x by {
        if s.contains(y) {
            let k = choose|k: int| 0 <= k < s.len() && s[k] == y;
            assert(s.push(x)[k] == y);
        }
        if y == x {
            assert(s.push(x)[s.len() as int] == y);
        }
        if s.push(x).contains(y) && y != x {
            let k = choose|k: int| 0 <= k < s.push(x).len() && s.push(x)[k] == y;
            assert(s[k] == y);
        }
    }
}

/// One more item in its place keeps the numbers rising.
proof fn lemma_placed_rising<T>(
    items: Seq<T>,
    x: T,
    by: spec_fn(T, T) -> Order,
    number: spec_fn(T) -> int,
    all: Seq<T>,
)
    requires
        by_number(by, number, all),
        rising(items, number),
        all.contains(x),
        forall|y: T| #[trigger] items.contains(y) ==> all.contains(y),
    ensures
        rising(placed(items, x, by), number),
        forall|y: T| #[trigger] placed(items, x, by).contains(y) <==> items.contains(y) || y == x,
    decreases items.len(),
{
    reveal_with_fuel(placed, 2);
    if items.len() > 0 && by(items.last(), x) is After {
        let (less, last) = (items.drop_last(), items.last());
        assert(items =~= less.push(last));
        lemma_push_has(less, last);
        assert(items.contains(last));
        assert forall|y: T| #[trigger] less.contains(y) implies all.contains(y) by {
            assert(items.contains(y));
        }
        assert forall|i: int, j: int| 0 <= i < j < less.len() implies number(#[trigger] less[i])
            <= number(#[trigger] less[j]) by {
            assert(less[i] == items[i] && less[j] == items[j]);
        }
        lemma_placed_rising(less, x, by, number, all);
        let before = placed(less, x, by);
        let out = before.push(last);
        assert(placed(items, x, by) == out);
        lemma_push_has(before, last);
        assert forall|i: int, j: int| 0 <= i < j < out.len() implies number(#[trigger] out[i])
            <= number(#[trigger] out[j]) by {
            if j == before.len() {
                let y = before[i];
                assert(before.contains(y));
                if y != x {
                    let k = choose|k: int| 0 <= k < less.len() && less[k] == y;
                    assert(items[k] == y && items[items.len() - 1] == last);
                }
            } else {
                assert(out[i] == before[i] && out[j] == before[j]);
            }
        }
    } else {
        let out = items.push(x);
        lemma_push_has(items, x);
        assert forall|i: int, j: int| 0 <= i < j < out.len() implies number(#[trigger] out[i])
            <= number(#[trigger] out[j]) by {
            if j == items.len() {
                let last = items.last();
                assert(items[items.len() - 1] == last);
                assert(items.contains(last));
                assert(number(last) <= number(x));
                assert(out[i] == items[i]);
            } else {
                assert(out[i] == items[i] && out[j] == items[j]);
            }
        }
    }
}

/// A sort by such an order has the same items, with rising numbers.
pub proof fn lemma_sorted_rising<T>(
    items: Seq<T>,
    by: spec_fn(T, T) -> Order,
    number: spec_fn(T) -> int,
    all: Seq<T>,
)
    requires
        by_number(by, number, all),
        forall|y: T| #[trigger] items.contains(y) ==> all.contains(y),
    ensures
        rising(sorted(items, by), number),
        forall|y: T| #[trigger] sorted(items, by).contains(y) <==> items.contains(y),
    decreases items.len(),
{
    reveal_with_fuel(sorted, 2);
    if items.len() > 0 {
        let (less, last) = (items.drop_last(), items.last());
        assert(items =~= less.push(last));
        lemma_push_has(less, last);
        assert(items.contains(last));
        assert forall|y: T| #[trigger] less.contains(y) implies all.contains(y) by {
            assert(items.contains(y));
        }
        lemma_sorted_rising(less, by, number, all);
        let before = sorted(less, by);
        assert forall|y: T| #[trigger] before.contains(y) implies all.contains(y) by {
            assert(less.contains(y));
        }
        lemma_placed_rising(before, last, by, number, all);
    }
}

// ---- The items of the aggregate
/// A place after that of every time: where a row with no time stands.
pub open spec fn after_every_time() -> int {
    0x1_0000_0000_0000_0000int * 1_000_000int
}

/// Where a row of this time stands among the times.
pub open spec fn rank(time: Value) -> int {
    match time {
        Value::Time(m) => m,
        _ => after_every_time(),
    }
}

/// One item of a row: its value, and its time for a place.
pub open spec fn timed_item(
    table: Table,
    value: spec_fn(Record) -> Value,
    time: spec_fn(Record) -> Value,
    row: int,
) -> Item {
    Item { value: one(value(table[row].row)), row, place: seq![key(time(table[row].row))] }
}

/// Whether an aggregate is `last` of `value` in the order of `time`, of every row.
pub open spec fn last_by_time(
    e: Env,
    a: AggregateOf,
    table: Table,
    value: spec_fn(Record) -> Value,
    time: spec_fn(Record) -> Value,
) -> bool {
    &&& forall|i: int| 0 <= i < table.len() ==> a_time(time((#[trigger] table[i]).row))
    &&& a.condition is None
    &&& taken(e, a.agg.skip_missing)
    &&& a.order matches Some(order) && order.len() == 1 && order[0].dir is Asc
        && order[0].missing is Last
    &&& last_in_order(e, a, table, value, time)
}

/// Whether an aggregate is `last` of `value`, missing or not, in the order of `time`.
pub open spec fn last_in_order(
    e: Env,
    a: AggregateOf,
    table: Table,
    value: spec_fn(Record) -> Value,
    time: spec_fn(Record) -> Value,
) -> bool {
    &&& a.agg.agg is Last
    &&& !a.agg.each
    &&& a.agg.estimate is None
    &&& a.of matches Some(of) && forall|at: Scope, i: int|
        #![trigger of(at), table[i]]
        0 <= i < table.len() && at.row == table[i].row ==> of(at) == Ok::<
            Value,
            opentide_semantics::env::Stop,
        >(value(table[i].row))
    &&& a.order matches Some(order) && order.len() == 1 && order[0].dir is Asc && forall|
        at: Scope,
        i: int,
    |
        #![trigger (order[0].term)(at), table[i]]
        0 <= i < table.len() && at.row == table[i].row ==> (order[0].term)(at) == Ok::<
            Value,
            opentide_semantics::env::Stop,
        >(time(table[i].row))
}

/// The items of some rows are one for each.
proof fn lemma_timed_items(
    e: Env,
    a: AggregateOf,
    table: Table,
    rows: Seq<int>,
    value: spec_fn(Record) -> Value,
    time: spec_fn(Record) -> Value,
    at: Scope,
)
    requires
        last_in_order(e, a, table, value, time),
        forall|k: int| 0 <= k < rows.len() ==> 0 <= #[trigger] rows[k] < table.len(),
    ensures
        items_of(a, table, rows, at) == Ok::<Seq<Item>, opentide_semantics::env::Stop>(
            rows.map_values(|row: int| timed_item(table, value, time, row)),
        ),
{
    let of = a.of->Some_0;
    let order = a.order->Some_0;
    // The closure of `items_of`, as it is written there.
    let each = |k: int|
        {
            let here = at.on(rows[k] as nat, table[rows[k]].row);
            match a.of {
                None => Ok(Seq::empty()),
                Some(of) => match of(here.part(0)) {
                    Err(stop) => Err(stop),
                    Ok(v) => {
                        let values = if a.agg.each {
                            opentide_semantics::value::listed(v).map_values(|v: Value| one(v))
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
                                    Some(order) => match opentide_semantics::keys::place_of(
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
    let item = |row: int| timed_item(table, value, time, row);
    assert forall|k: int| 0 <= k < rows.len() implies #[trigger] each(k) == Ok::<
        Seq<Item>,
        opentide_semantics::env::Stop,
    >(seq![item(rows[k])]) by {
        let here = at.on(rows[k] as nat, table[rows[k]].row);
        assert(0 <= rows[k] < table.len());
        let v = value(table[rows[k]].row);
        assert(of(here.part(0)) == Ok::<Value, opentide_semantics::env::Stop>(v));
        let there = here.element(0, "value"@, one(v));
        assert(there.row == table[rows[k]].row);
        let t = time(table[rows[k]].row);
        assert((order[0].term)(there.part(0)) == Ok::<Value, opentide_semantics::env::Stop>(t));
        assert(opentide_semantics::keys::place_of(order, there) == Ok::<
            Seq<Key>,
            opentide_semantics::env::Stop,
        >(seq![key(time(table[rows[k]].row))])) by {
            let terms = order.map_values(|b: By| b.term);
            let read = opentide_semantics::keys::read_all(terms, there);
            assert(terms.len() == 1 && terms[0] == order[0].term);
            assert(read matches Ok(values) && values =~= seq![t]) by {
                reveal_with_fuel(opentide_semantics::env::each, 2);
            }
            reveal_with_fuel(key, 2);
            assert(opentide_semantics::keys::as_keys(read->Ok_0) =~= seq![
                key(time(table[rows[k]].row)),
            ]);
        }
        let values = seq![one(v)];
        reveal_with_fuel(each_row, 2);
        assert(each(k) matches Ok(found) && found =~= seq![item(rows[k])]);
    }
    lemma_each_one(rows.len(), each, |k: int| item(rows[k]));
    assert(items_of(a, table, rows, at) == each_row(rows.len(), each)) by {
        assert(items_of(a, table, rows, at) =~= each_row(rows.len(), each));
    }
    assert(Seq::new(rows.len(), |k: int| item(rows[k])) =~= rows.map_values(item));
}

/// Rows that give one item each give them in their order.
proof fn lemma_each_one<T>(n: nat, f: spec_fn(int) -> Fate<Seq<T>>, of: spec_fn(int) -> T)
    requires
        forall|k: int|
            0 <= k < n ==> #[trigger] f(k) == Ok::<Seq<T>, opentide_semantics::env::Stop>(
                seq![of(k)],
            ),
    ensures
        each_row(n, f) == Ok::<Seq<T>, opentide_semantics::env::Stop>(Seq::new(n, of)),
    decreases n,
{
    reveal_with_fuel(each_row, 2);
    if n == 0 {
        assert(Seq::new(n, of) =~= Seq::empty());
    } else {
        lemma_each_one((n - 1) as nat, f, of);
        assert(f(n - 1) == Ok::<Seq<T>, opentide_semantics::env::Stop>(seq![of(n - 1)]));
        assert(Seq::new((n - 1) as nat, of) + seq![of(n - 1)] =~= Seq::new(n, of));
    }
}

// ---- The last value
/// Whether a value is that of the last of some rows: none where no row has one, else that of
/// a row which no row with a value is later than.
pub open spec fn latest_of(
    table: Table,
    rows: Seq<int>,
    value: spec_fn(Record) -> Value,
    time: spec_fn(Record) -> Value,
    v: Value,
) -> bool {
    if forall|k: int| 0 <= k < rows.len() ==> one(value(table[#[trigger] rows[k]].row)) is Missing {
        v is Missing
    } else {
        exists|k: int|
            #![trigger rows[k]]
            0 <= k < rows.len() && !(v is Missing) && v == one(value(table[rows[k]].row)) && forall|
                j: int,
            |
                0 <= j < rows.len() && !(one(value(table[#[trigger] rows[j]].row)) is Missing)
                    ==> rank(time(table[rows[j]].row)) <= rank(time(table[rows[k]].row))
    }
}

/// The last of what is present stands where nothing present follows it.
proof fn lemma_present_last(s: Seq<Value>)
    ensures
        present(s).len() == 0 <==> forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]) is Missing,
        present(s).len() > 0 ==> exists|i: int|
            0 <= i < s.len() && #[trigger] s[i] == present(s).last() && !(s[i] is Missing)
                && forall|j: int| i < j < s.len() ==> (#[trigger] s[j]) is Missing,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let less = s.drop_last();
        lemma_present_last(less);
        if s.last() is Missing {
            assert(present(s) =~= present(less));
            assert forall|i: int| 0 <= i < less.len() implies #[trigger] less[i] == s[i] by {}
            if present(s).len() > 0 {
                let i = choose|i: int|
                    0 <= i < less.len() && #[trigger] less[i] == present(less).last() && !(
                    less[i] is Missing) && forall|j: int|
                        i < j < less.len() ==> (#[trigger] less[j]) is Missing;
                assert(s[i] == less[i]);
                assert forall|j: int| i < j < s.len() implies (#[trigger] s[j]) is Missing by {
                    if j < less.len() {
                        assert(less[j] == s[j]);
                    }
                }
            } else {
                assert forall|i: int| 0 <= i < s.len() implies (#[trigger] s[i]) is Missing by {
                    if i < less.len() {
                        assert(less[i] == s[i]);
                    }
                }
            }
        } else {
            assert(present(s) =~= present(less).push(s.last()));
            let i = s.len() - 1;
            assert(s[i] == present(s).last());
        }
    } else {
        assert(present(s) =~= Seq::empty());
    }
}

/// The rows in an order that the engine picks are those rows.
proof fn lemma_picked_rows(order: Seq<int>, rows: Seq<int>, n: nat)
    requires
        is_order(order, n),
        forall|k: int| 0 <= k < rows.len() ==> 0 <= #[trigger] rows[k] < n,
    ensures
        forall|x: int| #[trigger] as_ordered(order, rows).contains(x) <==> rows.contains(x),
        forall|k: int|
            0 <= k < as_ordered(order, rows).len() ==> 0 <= #[trigger] as_ordered(order, rows)[k]
                < n,
{
    lemma_is_order(order, n);
    let ordered = as_ordered(order, rows);
    assert forall|x: int| #[trigger] ordered.contains(x) <==> rows.contains(x) by {
        lemma_as_ordered_has(order, rows, x);
        if rows.contains(x) {
            let k = choose|k: int| 0 <= k < rows.len() && rows[k] == x;
            assert(0 <= rows[k] < n);
            assert(order.contains(x));
        }
    }
    assert forall|k: int| 0 <= k < ordered.len() implies 0 <= #[trigger] ordered[k] < n by {
        assert(ordered.contains(ordered[k]));
        let j = choose|j: int| 0 <= j < rows.len() && rows[j] == ordered[k];
        assert(0 <= rows[j] < n);
    }
}

/// The items of some rows, sorted by an order of their times, have rising times.
proof fn lemma_items_rising(
    by_order: Seq<By>,
    table: Table,
    ordered: Seq<int>,
    value: spec_fn(Record) -> Value,
    time: spec_fn(Record) -> Value,
)
    requires
        by_order.len() == 1,
        by_order[0].dir is Asc,
        by_order[0].missing is Last,
        forall|i: int| 0 <= i < table.len() ==> a_time(time((#[trigger] table[i]).row)),
        forall|k: int| 0 <= k < ordered.len() ==> 0 <= #[trigger] ordered[k] < table.len(),
    ensures
        ({
            let items = ordered.map_values(|row: int| timed_item(table, value, time, row));
            let s = sorted(
                items,
                |x: Item, y: Item| places(by_order, x.place, y.place, by_order.len()),
            );
            &&& rising(s, |x: Item| rank(time(table[x.row].row)))
            &&& forall|y: Item| #[trigger] s.contains(y) <==> items.contains(y)
        }),
{
    let item = |row: int| timed_item(table, value, time, row);
    let items = ordered.map_values(item);
    let by = |x: Item, y: Item| places(by_order, x.place, y.place, by_order.len());
    let number = |x: Item| rank(time(table[x.row].row));
    assert(by_number(by, number, items)) by {
        assert forall|x: Item, y: Item| items.contains(x) && items.contains(y) implies ((
        #[trigger] by(x, y)) is After <==> number(x) > number(y)) by {
            let i = choose|i: int| 0 <= i < items.len() && items[i] == x;
            let j = choose|j: int| 0 <= j < items.len() && items[j] == y;
            assert(x == item(ordered[i]) && y == item(ordered[j]));
            assert(0 <= ordered[i] < table.len() && 0 <= ordered[j] < table.len());
            assert(a_time(time(table[ordered[i]].row)) && a_time(time(table[ordered[j]].row)));
            reveal_with_fuel(places, 2);
            reveal_with_fuel(keys, 2);
        }
    }
    lemma_sorted_rising(items, by, number, items);
}

/// The last value present of items whose times rise is a latest value of the rows.
proof fn lemma_rising_latest(
    table: Table,
    rows: Seq<int>,
    value: spec_fn(Record) -> Value,
    time: spec_fn(Record) -> Value,
    s: Seq<Item>,
    v: Value,
)
    requires
        forall|i: int|
            0 <= i < s.len() ==> rows.contains((#[trigger] s[i]).row) && s[i] == timed_item(
                table,
                value,
                time,
                s[i].row,
            ),
        forall|j: int|
            #![trigger rows[j]]
            0 <= j < rows.len() ==> exists|i: int|
                0 <= i < s.len() && #[trigger] s[i] == timed_item(table, value, time, rows[j]),
        rising(s, |x: Item| rank(time(table[x.row].row))),
        v == (if present(s.map_values(|i: Item| i.value)).len() == 0 {
            Value::Missing
        } else {
            present(s.map_values(|i: Item| i.value)).last()
        }),
    ensures
        latest_of(table, rows, value, time, v),
{
    let item = |row: int| timed_item(table, value, time, row);
    let number = |x: Item| rank(time(table[x.row].row));
    let every = s.map_values(|i: Item| i.value);
    lemma_present_last(every);
    if present(every).len() == 0 {
        assert forall|k: int| 0 <= k < rows.len() implies one(
            value(table[#[trigger] rows[k]].row),
        ) is Missing by {
            let i = choose|i: int| 0 <= i < s.len() && #[trigger] s[i] == item(rows[k]);
            assert(every[i] is Missing);
        }
    } else {
        let i = choose|i: int|
            0 <= i < every.len() && #[trigger] every[i] == present(every).last() && !(
            every[i] is Missing) && forall|j: int|
                i < j < every.len() ==> (#[trigger] every[j]) is Missing;
        let row = s[i].row;
        assert(rows.contains(row));
        let k = choose|k: int| 0 <= k < rows.len() && rows[k] == row;
        assert(every[i] == s[i].value);
        assert(v == one(value(table[rows[k]].row)));
        assert forall|j: int|
            0 <= j < rows.len() && !(one(
                value(table[#[trigger] rows[j]].row),
            ) is Missing) implies rank(time(table[rows[j]].row)) <= rank(
            time(table[rows[k]].row),
        ) by {
            let m = choose|m: int| 0 <= m < s.len() && #[trigger] s[m] == item(rows[j]);
            assert(every[m] == s[m].value);
            assert(m <= i);
            if m < i {
                assert(number(s[m]) <= number(s[i]));
            }
        }
    }
}

/// The `last` aggregate by time gives the last value, whatever order the engine picks.
#[verifier::spinoff_prover]
pub proof fn lemma_latest(
    e: Env,
    a: AggregateOf,
    table: Table,
    rows: Seq<int>,
    value: spec_fn(Record) -> Value,
    time: spec_fn(Record) -> Value,
    turn: Site,
    at: Scope,
)
    requires
        last_by_time(e, a, table, value, time),
        forall|k: int| 0 <= k < rows.len() ==> 0 <= #[trigger] rows[k] < table.len(),
    ensures
        exact(e, a, table, rows, turn, at) matches Ok((v, _)) && latest_of(
            table,
            rows,
            value,
            time,
            v,
        ),
{
    let n = table.len();
    let order = picked(e, turn, n);
    assert(is_order(order, n)) by {
        assert(is_order(Seq::new(n, |i: int| i), n));
    }
    let ordered = as_ordered(order, rows);
    lemma_picked_rows(order, rows, n);
    lemma_timed_items(e, a, table, ordered, value, time, at);
    let item = |row: int| timed_item(table, value, time, row);
    let items = ordered.map_values(item);
    let by_order = a.order->Some_0;
    let by = |x: Item, y: Item| places(by_order, x.place, y.place, by_order.len());
    lemma_items_rising(by_order, table, ordered, value, time);
    let s = sorted(items, by);
    let every = s.map_values(|i: Item| i.value);
    let v = if present(every).len() == 0 {
        Value::Missing
    } else {
        present(every).last()
    };
    assert(exact(e, a, table, rows, turn, at) matches Ok((found, _)) && found == v) by {
        reveal_with_fuel(opentide_semantics::aggregate::aggregated, 1);
    }
    // Each item of the sort is that of one of the rows, and each row has one there.
    assert forall|i: int| 0 <= i < s.len() implies rows.contains((#[trigger] s[i]).row) && s[i]
        == item(s[i].row) by {
        assert(s.contains(s[i]));
        let k = choose|k: int| 0 <= k < items.len() && items[k] == s[i];
        assert(ordered.contains(ordered[k]));
    }
    assert forall|j: int| #![trigger rows[j]] 0 <= j < rows.len() implies exists|i: int|
        0 <= i < s.len() && #[trigger] s[i] == item(rows[j]) by {
        assert(rows.contains(rows[j]));
        assert(ordered.contains(rows[j]));
        let k = choose|k: int| 0 <= k < ordered.len() && ordered[k] == rows[j];
        assert(items[k] == item(rows[j]));
        assert(items.contains(item(rows[j])));
        assert(s.contains(item(rows[j])));
    }
    lemma_rising_latest(table, rows, value, time, s, v);
}

// ---- What the meaning says of it
/// The last value is, of events that are those rows, that of the most recent event that has
/// the field (`latest_has`), where an event that is more recent has a later time.
pub proof fn lemma_latest_event(
    table: Table,
    rows: Seq<int>,
    value: spec_fn(Record) -> Value,
    time: spec_fn(Record) -> Value,
    events: Events,
    field: Text,
    v: Value,
)
    requires
        latest_of(table, rows, value, time, v),
        events.len() == rows.len(),
        forall|k: int|
            0 <= k < rows.len() ==> (#[trigger] events[k])(field) == one(value(table[rows[k]].row)),
        forall|i: int, j: int|
            0 <= i < rows.len() && 0 <= j < rows.len() && #[trigger] newer(events[i], events[j])
                ==> rank(time(table[rows[i]].row)) > rank(time(table[rows[j]].row)),
    ensures
        if forall|k: int| 0 <= k < events.len() ==> !there((#[trigger] events[k])(field)) {
            v is Missing
        } else {
            exists|i: int| #[trigger] latest_has(events, field, i) && v == events[i](field)
        },
{
    assert forall|k: int| 0 <= k < rows.len() implies one(value(table[#[trigger] rows[k]].row))
        == events[k](field) by {}
    if forall|k: int| 0 <= k < rows.len() ==> one(value(table[#[trigger] rows[k]].row)) is Missing {
        assert forall|k: int| 0 <= k < events.len() implies !there(
            (#[trigger] events[k])(field),
        ) by {
            assert(one(value(table[rows[k]].row)) is Missing);
        }
    } else {
        let k = choose|k: int|
            #![trigger rows[k]]
            0 <= k < rows.len() && !(v is Missing) && v == one(value(table[rows[k]].row)) && forall|
                j: int,
            |
                0 <= j < rows.len() && !(one(value(table[#[trigger] rows[j]].row)) is Missing)
                    ==> rank(time(table[rows[j]].row)) <= rank(time(table[rows[k]].row));
        assert(events[k](field) == v);
        assert forall|j: int|
            0 <= j < events.len() && there((#[trigger] events[j])(field)) implies !newer(
            events[j],
            events[k],
        ) by {
            assert(one(value(table[rows[j]].row)) is Missing == (events[j](field) is Missing));
        }
        assert(latest_has(events, field, k));
    }
}

// ---- The value of the row with the greatest number, or the least
/// Where a number stands among the numbers: the other way round for the least.
pub open spec fn height(v: Value, greatest: bool) -> int {
    match key(v) {
        Key::Number(n) => if greatest {
            n
        } else {
            -n
        },
        _ => 0,
    }
}

/// The row that `last` in the order of a number takes, which no column has a say in: so the
/// columns of one node all take the same.
pub open spec fn taken_row(
    by_order: Seq<By>,
    table: Table,
    ordered: Seq<int>,
    number: spec_fn(Record) -> Value,
) -> int {
    sorted(ordered, by_rows(by_order, table, number)).last()
}

/// The order of two rows by their numbers.
pub open spec fn by_rows(
    by_order: Seq<By>,
    table: Table,
    number: spec_fn(Record) -> Value,
) -> spec_fn(int, int) -> Order {
    |a: int, b: int|
        places(
            by_order,
            seq![key(number(table[a].row))],
            seq![key(number(table[b].row))],
            by_order.len(),
        )
}

/// One more item, placed, is placed the same way after a change that keeps the order.
proof fn lemma_placed_map<T, U>(
    s: Seq<T>,
    x: T,
    f: spec_fn(T) -> U,
    by: spec_fn(T, T) -> Order,
    to: spec_fn(U, U) -> Order,
)
    requires
        forall|a: T, b: T| #[trigger] to(f(a), f(b)) == by(a, b),
    ensures
        placed(s.map_values(f), f(x), to) == placed(s, x, by).map_values(f),
    decreases s.len(),
{
    reveal_with_fuel(placed, 2);
    let mapped = s.map_values(f);
    if s.len() > 0 {
        assert(mapped.last() == f(s.last()));
        assert(to(mapped.last(), f(x)) == by(s.last(), x));
    }
    if s.len() > 0 && by(s.last(), x) is After {
        lemma_placed_map(s.drop_last(), x, f, by, to);
        assert(mapped.drop_last() =~= s.drop_last().map_values(f));
        assert(placed(mapped, f(x), to) =~= placed(s, x, by).map_values(f));
    } else {
        assert(mapped.push(f(x)) =~= s.push(x).map_values(f));
    }
}

/// A sort is the same sort after a change that keeps the order.
proof fn lemma_sorted_map<T, U>(
    s: Seq<T>,
    f: spec_fn(T) -> U,
    by: spec_fn(T, T) -> Order,
    to: spec_fn(U, U) -> Order,
)
    requires
        forall|a: T, b: T| #[trigger] to(f(a), f(b)) == by(a, b),
    ensures
        sorted(s.map_values(f), to) == sorted(s, by).map_values(f),
    decreases s.len(),
{
    reveal_with_fuel(sorted, 2);
    let mapped = s.map_values(f);
    if s.len() > 0 {
        assert(mapped.drop_last() =~= s.drop_last().map_values(f));
        lemma_sorted_map(s.drop_last(), f, by, to);
        lemma_placed_map(sorted(s.drop_last(), by), s.last(), f, by, to);
    } else {
        assert(sorted(mapped, to) =~= sorted(s, by).map_values(f));
    }
}

/// `last` in the order of a number, of rows that each have one, gives the value of one row,
/// than whose number no other is greater (in descending order: less). The row is the same
/// whatever the value: what `selectFromMax()` and `selectFromMin()` take of their fields.
#[verifier::spinoff_prover]
pub proof fn lemma_greatest(
    e: Env,
    a: AggregateOf,
    table: Table,
    rows: Seq<int>,
    passed: Seq<int>,
    value: spec_fn(Record) -> Value,
    number: spec_fn(Record) -> Value,
    greatest: bool,
    turn: Site,
    at: Scope,
)
    requires
        last_in_order(e, a, table, value, number),
        !taken(e, a.agg.skip_missing),
        a.order matches Some(order) && (order[0].dir is Asc <==> greatest),
        rows_in(a, table, rows, at) == Ok::<Seq<int>, opentide_semantics::env::Stop>(passed),
        forall|k: int| 0 <= k < passed.len() ==> 0 <= #[trigger] passed[k] < table.len(),
        forall|k: int|
            0 <= k < passed.len() ==> key(number(table[#[trigger] passed[k]].row)) is Number,
    ensures
        ({
            let pick = taken_row(
                a.order->Some_0,
                table,
                as_ordered(picked(e, turn, table.len()), passed),
                number,
            );
            exact(e, a, table, rows, turn, at) matches Ok((v, _)) && if passed.len() == 0 {
                v is Missing
            } else {
                &&& passed.contains(pick)
                &&& v == one(value(table[pick].row))
                &&& forall|j: int|
                    0 <= j < passed.len() ==> height(
                        number(table[#[trigger] passed[j]].row),
                        greatest,
                    ) <= height(number(table[pick].row), greatest)
            }
        }),
{
    let n = table.len();
    let order = picked(e, turn, n);
    assert(is_order(order, n)) by {
        assert(is_order(Seq::new(n, |i: int| i), n));
    }
    let ordered = as_ordered(order, passed);
    lemma_picked_rows(order, passed, n);
    lemma_timed_items(e, a, table, ordered, value, number, at);
    let item = |row: int| timed_item(table, value, number, row);
    let items = ordered.map_values(item);
    let by_order = a.order->Some_0;
    let by = |x: Item, y: Item| places(by_order, x.place, y.place, by_order.len());
    let tall = |x: Item| height(number(table[x.row].row), greatest);
    assert(by_number(by, tall, items)) by {
        assert forall|x: Item, y: Item| items.contains(x) && items.contains(y) implies ((
        #[trigger] by(x, y)) is After <==> tall(x) > tall(y)) by {
            let i = choose|i: int| 0 <= i < items.len() && items[i] == x;
            let j = choose|j: int| 0 <= j < items.len() && items[j] == y;
            assert(x == item(ordered[i]) && y == item(ordered[j]));
            assert(ordered.contains(ordered[i]) && ordered.contains(ordered[j]));
            let p = choose|p: int| 0 <= p < passed.len() && passed[p] == ordered[i];
            let q = choose|q: int| 0 <= q < passed.len() && passed[q] == ordered[j];
            assert(key(number(table[passed[p]].row)) is Number);
            assert(key(number(table[passed[q]].row)) is Number);
            reveal_with_fuel(places, 2);
            reveal_with_fuel(keys, 2);
        }
    }
    lemma_sorted_rising(items, by, tall, items);
    let s = sorted(items, by);
    let every = s.map_values(|i: Item| i.value);
    let v = if every.len() == 0 {
        Value::Missing
    } else {
        every.last()
    };
    assert(exact(e, a, table, rows, turn, at) matches Ok((found, _)) && found == v) by {
        reveal_with_fuel(opentide_semantics::aggregate::aggregated, 1);
    }
    let rowwise = by_rows(by_order, table, number);
    assert forall|x: int, y: int| #[trigger] by(item(x), item(y)) == rowwise(x, y) by {}
    lemma_sorted_map(ordered, item, rowwise, by);
    let plain = sorted(ordered, rowwise);
    assert(s =~= plain.map_values(item));
    // Each row that passes has its item in the sort, and each item there is one of them.
    assert forall|j: int| #![trigger passed[j]] 0 <= j < passed.len() implies s.contains(
        item(passed[j]),
    ) by {
        assert(passed.contains(passed[j]));
        assert(ordered.contains(passed[j]));
        let k = choose|k: int| 0 <= k < ordered.len() && ordered[k] == passed[j];
        assert(items[k] == item(passed[j]));
        assert(items.contains(item(passed[j])));
    }
    if passed.len() == 0 {
        if s.len() > 0 {
            assert(s.contains(s[0]));
            let k = choose|k: int| 0 <= k < items.len() && items[k] == s[0];
            assert(ordered.contains(ordered[k]));
        }
        assert(every.len() == 0);
    } else {
        assert(s.contains(item(passed[0])));
        let last = s.last();
        assert(s.contains(s[s.len() - 1]));
        let k = choose|k: int| 0 <= k < items.len() && items[k] == last;
        assert(ordered.contains(ordered[k]));
        let pick = plain.last();
        assert(last == item(pick));
        assert(pick == ordered[k]);
        assert(passed.contains(pick));
        assert(v == one(value(table[pick].row)));
        assert forall|j: int| 0 <= j < passed.len() implies height(
            number(table[#[trigger] passed[j]].row),
            greatest,
        ) <= height(number(table[pick].row), greatest) by {
            assert(s.contains(item(passed[j])));
            let i = choose|i: int| 0 <= i < s.len() && s[i] == item(passed[j]);
            if i < s.len() - 1 {
                assert(tall(s[i]) <= tall(s[s.len() - 1]));
            }
        }
    }
}

} // verus!
