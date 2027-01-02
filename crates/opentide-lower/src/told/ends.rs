//! What `first` and `last` give of some rows of a table.
//!
//! What is proved: the value of the row that stands first, or last, of those that have one, in the
//! order that is asked and, where rows tie on it, in the one order that the node picks for all of
//! its rows ([`lemma_end`]). So two such aggregates of one order read rows of one line, also of
//! two groups.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::aggregate::{
    AggregateOf, Item, aggregate, aggregated, by_row, items_of, own_scope, rows_in, values_in_turn,
};
use opentide_semantics::env::{Env, Fate, Site, Table, each_row, is_order, picked, taken};
use opentide_semantics::function::{present, sorted};
use opentide_semantics::keys::{By, as_ordered, place_of, places, times_in};
use opentide_semantics::value::{Key, Order, Record, one, turned};
use vstd::prelude::*;

use super::repeated::{all_in, item_step, items_step, lemma_each_item, lemma_items_steps};
use super::rows::{lemma_placed_slot, lemma_places_order, slot, within};
use super::*;

verus! {

// ---- The order that is picked
/// Whether some numbers stand as a picked order has them.
spec fn in_line(line: Seq<int>, rows: Seq<int>) -> bool {
    &&& forall|a: int| 0 <= a < rows.len() ==> line.contains(#[trigger] rows[a])
    &&& forall|a: int, b: int|
        0 <= a < b < rows.len() ==> line.index_of(#[trigger] rows[a]) <= line.index_of(
            #[trigger] rows[b],
        )
}

/// A place in an order without repeats is that of its number.
pub proof fn lemma_index(line: Seq<int>, k: int)
    requires
        line.no_duplicates(),
        0 <= k < line.len(),
    ensures
        line.index_of(line[k]) == k,
{
    let i = line.index_of(line[k]);
    assert(line.contains(line[k]));
    assert(line[i] == line[k]);
}

/// A number is among some when it is there at least once.
proof fn lemma_times_in(rows: Seq<int>, row: int)
    ensures
        times_in(rows, row) > 0 <==> rows.contains(row),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let front = rows.drop_last();
        lemma_times_in(front, row);
        if rows.contains(row) {
            let i = choose|i: int| 0 <= i < rows.len() && rows[i] == row;
            if i < front.len() {
                assert(front[i] == row);
            }
        }
        if front.contains(row) {
            let i = choose|i: int| 0 <= i < front.len() && front[i] == row;
            assert(rows[i] == row);
        }
        if rows.last() == row {
            assert(rows[rows.len() - 1] == row);
        }
    }
}

/// Some rows in the picked order are those rows, and stand in it.
proof fn lemma_in_line(line: Seq<int>, members: Seq<int>, n: nat)
    requires
        line.no_duplicates(),
        n <= line.len(),
    ensures
        ({
            let out = as_ordered(line.take(n as int), members);
            &&& in_line(line, out)
            &&& forall|a: int|
                0 <= a < out.len() ==> members.contains(#[trigger] out[a]) && line.index_of(out[a])
                    < n
            &&& forall|k: int|
                0 <= k < n && members.contains(#[trigger] line[k]) ==> out.contains(line[k])
        }),
    decreases n,
{
    let some = line.take(n as int);
    let out = as_ordered(some, members);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_in_line(line, members, m);
        assert(some.drop_last() =~= line.take(m as int));
        assert(some.last() == line[m as int]);
        let before = as_ordered(line.take(m as int), members);
        let x = line[m as int];
        lemma_index(line, m as int);
        lemma_times_in(members, x);
        let more = Seq::new(times_in(members, x), |k: int| x);
        assert(out == before + more);
        assert forall|a: int| 0 <= a < out.len() implies members.contains(#[trigger] out[a])
            && line.index_of(out[a]) < n && line.contains(out[a]) && (a >= before.len() ==> out[a]
            == x) && (a < before.len() ==> out[a] == before[a]) by {
            if a >= before.len() {
                assert(more[a - before.len()] == x);
            }
        }
        assert forall|a: int, b: int| 0 <= a < b < out.len() implies line.index_of(
            #[trigger] out[a],
        ) <= line.index_of(#[trigger] out[b]) by {
            if b < before.len() {
                assert(line.index_of(before[a]) <= line.index_of(before[b]));
            }
        }
        assert forall|k: int|
            0 <= k < n && members.contains(#[trigger] line[k]) implies out.contains(line[k]) by {
            if k < m {
                let i = choose|i: int| 0 <= i < before.len() && before[i] == line[k];
                assert(before.contains(line[k]));
                assert(out[i] == line[k]);
            } else {
                assert(out[before.len() as int] == x);
            }
        }
    }
}

// ---- Sorting keeps those that tie as they are
/// Whether one stands before another: by the order, and where they tie, by `so`.
pub open spec fn stands_by<T>(
    by: spec_fn(T, T) -> Order,
    so: spec_fn(T, T) -> bool,
    a: T,
    b: T,
) -> bool {
    by(a, b) is Before || by(a, b) is Tied && so(a, b)
}

/// Sorting gives the same items, each before the later ones, and those that tie as they were.
#[verifier::spinoff_prover]
pub proof fn lemma_stable<T>(items: Seq<T>, by: spec_fn(T, T) -> Order, so: spec_fn(T, T) -> bool)
    requires
        forall|a: T, b: T| #[trigger] by(b, a) == turned(by(a, b)),
        forall|a: T, b: T, c: T|
            !(#[trigger] by(a, b) is After) && !(#[trigger] by(b, c) is After) ==> !(by(
                a,
                c,
            ) is After),
        forall|i: int, j: int|
            0 <= i < j < items.len() ==> so(#[trigger] items[i], #[trigger] items[j]),
    ensures
        ({
            let out = sorted(items, by);
            &&& out.len() == items.len()
            &&& forall|x: T| #[trigger] out.contains(x) <==> items.contains(x)
            &&& forall|i: int, j: int|
                0 <= i < j < out.len() ==> stands_by(by, so, #[trigger] out[i], #[trigger] out[j])
        }),
    decreases items.len(),
{
    if items.len() > 0 {
        let (front, x) = (items.drop_last(), items.last());
        assert forall|i: int, j: int| 0 <= i < j < front.len() implies so(
            #[trigger] front[i],
            #[trigger] front[j],
        ) by {
            assert(so(items[i], items[j]));
        }
        lemma_stable(front, by, so);
        let mid = sorted(front, by);
        lemma_placed_slot(mid, x, by);
        let k = slot(mid, x, by);
        let out = mid.insert(k, x);
        assert(sorted(items, by) == out);
        assert forall|i: int| 0 <= i < mid.len() implies so(#[trigger] mid[i], x) by {
            assert(mid.contains(mid[i]));
            let j = choose|j: int| 0 <= j < front.len() && front[j] == mid[i];
            assert(so(items[j], items[items.len() - 1]));
        }
        assert forall|i: int| 0 <= i < k implies !(by(#[trigger] mid[i], x) is After) by {
            if i < k - 1 {
                assert(stands_by(by, so, mid[i], mid[k - 1]));
            }
        }
        assert forall|y: T| #[trigger] out.contains(y) <==> items.contains(y) by {
            if out.contains(y) {
                let i = choose|i: int| 0 <= i < out.len() && out[i] == y;
                if i < k {
                    assert(mid.contains(mid[i]));
                    assert(front.contains(y));
                } else if i > k {
                    assert(mid.contains(mid[i - 1]));
                    assert(front.contains(y));
                } else {
                    assert(items[items.len() - 1] == y);
                }
                if front.contains(y) {
                    let j = choose|j: int| 0 <= j < front.len() && front[j] == y;
                    assert(items[j] == y);
                }
            }
            if items.contains(y) {
                let j = choose|j: int| 0 <= j < items.len() && items[j] == y;
                if j < front.len() {
                    assert(front[j] == y);
                    assert(mid.contains(y));
                    let i = choose|i: int| 0 <= i < mid.len() && mid[i] == y;
                    if i < k {
                        assert(out[i] == y);
                    } else {
                        assert(out[i + 1] == y);
                    }
                } else {
                    assert(out[k] == y);
                }
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < out.len() implies stands_by(
            by,
            so,
            #[trigger] out[i],
            #[trigger] out[j],
        ) by {
            if j < k {
                assert(out[i] == mid[i] && out[j] == mid[j]);
            } else if j == k {
                assert(out[i] == mid[i] && out[j] == x);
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

// ---- What the aggregate gives
/// Whether an order has these keys of a row, wherever it is asked.
pub open spec fn orders_by(w: World, by: Seq<By>, spot: spec_fn(Record) -> Seq<Key>) -> bool {
    forall|at: Scope| #[trigger] place_of(by, at) == Ok::<Seq<Key>, Stop>(spot(at.row))
}

/// Whether it has them of each row of which `good` holds.
pub open spec fn orders_on(
    w: World,
    by: Seq<By>,
    spot: spec_fn(Record) -> Seq<Key>,
    good: spec_fn(Record) -> bool,
) -> bool {
    forall|at: Scope|
        good(at.row) ==> #[trigger] place_of(by, at) == Ok::<Seq<Key>, Stop>(spot(at.row))
}

/// Whether one row of a table stands before another, or is the same: by the order, and where they
/// tie by the picked line.
pub open spec fn precedes(
    by: Seq<By>,
    spot: spec_fn(Record) -> Seq<Key>,
    line: Seq<int>,
    table: Table,
    i: int,
    j: int,
) -> bool {
    let so = places(by, spot(table[i].row), spot(table[j].row), by.len());
    so is Before || so is Tied && line.index_of(i) <= line.index_of(j)
}

/// Whether the row at a place of some has a value.
pub open spec fn has_one(
    table: Table,
    members: Seq<int>,
    value: spec_fn(Record) -> Value,
    k: int,
) -> bool {
    !(one(value(table[members[k]].row)) is Missing)
}

/// Whether the row at a place is the first of those that have a value, or the last.
pub open spec fn is_end(
    by: Seq<By>,
    spot: spec_fn(Record) -> Seq<Key>,
    line: Seq<int>,
    table: Table,
    members: Seq<int>,
    value: spec_fn(Record) -> Value,
    last: bool,
    k: int,
) -> bool {
    &&& 0 <= k < members.len() && has_one(table, members, value, k)
    &&& forall|j: int|
        0 <= j < members.len() && #[trigger] has_one(table, members, value, j) ==> if last {
            precedes(by, spot, line, table, members[j], members[k])
        } else {
            precedes(by, spot, line, table, members[k], members[j])
        }
}

/// Whether a value is that of the first row that has one, or of the last.
pub open spec fn is_of_end(
    by: Seq<By>,
    spot: spec_fn(Record) -> Seq<Key>,
    line: Seq<int>,
    table: Table,
    members: Seq<int>,
    value: spec_fn(Record) -> Value,
    last: bool,
    v: Value,
) -> bool {
    if exists|k: int| 0 <= k < members.len() && #[trigger] has_one(table, members, value, k) {
        exists|k: int| #[trigger]
            is_end(by, spot, line, table, members, value, last, k) && v == one(
                value(table[members[k]].row),
            )
    } else {
        v is Missing
    }
}

/// Whether an aggregate is one that [`lemma_end`] is about.
pub open spec fn is_ended(a: means::Aggregate) -> bool {
    &&& by_row(a) && !a.each
    &&& a.estimate is None && a.condition is None
    &&& a.skip_missing == means::Choice::Set(true)
    &&& a.order is Some
}

/// The item of a row.
pub(crate) open spec fn item_at(
    table: Table,
    spot: spec_fn(Record) -> Seq<Key>,
    value: spec_fn(Record) -> Value,
    row: int,
) -> Item {
    Item { value: one(value(table[row].row)), row, place: spot(table[row].row) }
}

/// The items of the rows.
pub(crate) open spec fn ended_items(
    table: Table,
    spot: spec_fn(Record) -> Seq<Key>,
    value: spec_fn(Record) -> Value,
    rows: Seq<int>,
) -> Seq<Item> {
    rows.map_values(|i: int| item_at(table, spot, value, i))
}

/// The aggregate reads them.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ended_items(
    w: World,
    a: means::Aggregate,
    table: Table,
    rows: Seq<int>,
    here: Scope,
    spot: spec_fn(Record) -> Seq<Key>,
    value: spec_fn(Record) -> Value,
    good: spec_fn(Record) -> bool,
)
    requires
        a.order is Some && !a.each,
        forall|there: Scope, v: Value|
            within(there, here) && good(there.row) ==> #[trigger] place_of(
                opentide_semantics::meaning::ordering(w, a.order->Some_0),
                there.element(0, "value"@, v),
            ) == Ok::<Seq<Key>, Stop>(spot(there.row)),
        a.of matches Some(x) && forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> gives(w, x, there, value(there.row)),
        all_in(table, rows, good),
    ensures
        items_of(opentide_semantics::meaning::agg(w, a), table, rows, here) == Ok::<
            Seq<Item>,
            Stop,
        >(ended_items(table, spot, value, rows)),
{
    let made = opentide_semantics::meaning::agg(w, a);
    let f = items_step(made, table, rows, here);
    let all = ended_items(table, spot, value, rows);
    lemma_items_steps(made, table, rows, here);
    assert forall|k: int| 0 <= k < all.len() implies #[trigger] f(k) == Ok::<Seq<Item>, Stop>(
        seq![all[k]],
    ) by {
        reveal(opentide_semantics::meaning::agg);
        reveal(gives);
        let there = here.on(rows[k] as nat, table[rows[k]].row);
        let x = a.of->Some_0;
        assert(0 <= rows[k] < table.len());
        assert(good(table[rows[k]].row));
        assert(within(there, here));
        assert(gives(w, x, there, value(there.row)));
        assert(alike(there.part(0), there));
        let v = value(there.row);
        let values = seq![one(v)];
        let g = item_step(made.order, there, values, rows[k]);
        let order = made.order->Some_0;
        let at = there.element(0, "value"@, values[0]);
        assert(order == opentide_semantics::meaning::ordering(w, a.order->Some_0)) by {
            reveal(opentide_semantics::meaning::ordering);
        }
        assert(at.row == there.row);
        assert(place_of(order, at) == Ok::<Seq<Key>, Stop>(spot(at.row)));
        assert(g(0) == Ok::<Seq<Item>, Stop>(seq![all[k]]));
        let alone = seq![all[k]];
        assert forall|j: int| 0 <= j < alone.len() implies #[trigger] g(j) == Ok::<Seq<Item>, Stop>(
            seq![alone[j]],
        ) by {}
        lemma_each_item(g, alone, 1);
        assert(alone.take(1) =~= alone);
    }
    lemma_each_item(f, all, all.len());
    assert(all.take(all.len() as int) =~= all);
}

/// The first of what is there is that of the first item that has a value, or the last.
#[verifier::spinoff_prover]
proof fn lemma_present_end(every: Seq<Value>, last: bool) -> (k: int)
    ensures
        present(every).len() == 0 <==> forall|i: int|
            0 <= i < every.len() ==> #[trigger] every[i] is Missing,
        present(every).len() > 0 ==> 0 <= k < every.len() && !(every[k] is Missing) && (if last {
            present(every).last()
        } else {
            present(every)[0]
        }) == every[k] && forall|i: int|
            0 <= i < every.len() && !(#[trigger] every[i] is Missing) ==> if last {
                i <= k
            } else {
                k <= i
            },
    decreases every.len(),
{
    reveal(Seq::filter);
    if every.len() == 0 {
        0
    } else {
        let (front, x) = (every.drop_last(), every.last());
        let n = every.len() - 1;
        let k = lemma_present_end(front, last);
        assert(every[n] == x);
        assert forall|i: int| 0 <= i < n implies front[i] == #[trigger] every[i] by {}
        assert(present(every) == if x is Missing {
            present(front)
        } else {
            present(front).push(x)
        });
        if x is Missing {
            if present(front).len() == 0 {
                assert forall|i: int|
                    0 <= i < every.len() implies #[trigger] every[i] is Missing by {
                    if i < n {
                        assert(front[i] is Missing);
                    }
                }
            } else {
                assert(!(every[k] is Missing));
            }
            k
        } else if present(front).len() == 0 || last {
            assert forall|i: int|
                0 <= i < every.len() && !(#[trigger] every[i] is Missing) implies if last {
                i <= n
            } else {
                n <= i
            } by {
                if i < n && !last {
                    assert(front[i] is Missing);
                }
            }
            n
        } else {
            k
        }
    }
}

/// What such an aggregate gives of some rows.
#[verifier::spinoff_prover]
pub proof fn lemma_end(
    w: World,
    a: means::Aggregate,
    table: Table,
    members: Seq<int>,
    turn: Site,
    here: Scope,
    spot: spec_fn(Record) -> Seq<Key>,
    value: spec_fn(Record) -> Value,
    good: spec_fn(Record) -> bool,
)
    requires
        is_ended(a),
        orders_on(w, opentide_semantics::meaning::ordering(w, a.order->Some_0), spot, good),
        a.of matches Some(x) && forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> gives(w, x, there, value(there.row)),
        all_in(table, members, good),
    ensures
        aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, a),
            table,
            members,
            turn,
            here,
        ) matches Ok(v) && is_of_end(
            opentide_semantics::meaning::ordering(w, a.order->Some_0),
            spot,
            picked(w.env, turn, table.len()),
            table,
            members,
            value,
            a.agg is Last,
            v,
        ),
{
    hide(items_of);
    hide(as_ordered);
    hide(places);
    let made = opentide_semantics::meaning::agg(w, a);
    let own = own_scope(a, here);
    let line = picked(w.env, turn, table.len());
    let order = opentide_semantics::meaning::ordering(w, a.order->Some_0);
    assert(made.agg == a && made.of is Some) by {
        reveal(opentide_semantics::meaning::agg);
    }
    assert(made.condition is None) by {
        reveal(opentide_semantics::meaning::agg);
        reveal(opentide_semantics::meaning::says);
    }
    assert(made.order == Some(order)) by {
        reveal(opentide_semantics::meaning::agg);
        reveal(opentide_semantics::meaning::ordering);
    }
    lemma_line(w.env, turn, table.len());
    lemma_in_line(line, members, line.len());
    assert(line.take(line.len() as int) =~= line);
    let rows = as_ordered(line, members);
    assert(all_in(table, rows, good)) by {
        assert forall|k: int| 0 <= k < rows.len() implies 0 <= #[trigger] rows[k] < table.len() by {
            assert(members.contains(rows[k]));
        }
    }
    assert forall|there: Scope| #[trigger] within(there, own) implies within(there, here) by {}
    lemma_ended_items(w, a, table, rows, own, spot, value, good);
    let items = ended_items(table, spot, value, rows);
    let by = |x: Item, y: Item| places(order, x.place, y.place, order.len());
    let so = |x: Item, y: Item| line.index_of(x.row) <= line.index_of(y.row);
    assert forall|a: int| 0 <= a < members.len() implies rows.contains(#[trigger] members[a]) by {
        assert(0 <= members[a] < table.len());
        assert(line.contains(members[a]));
        let k = line.index_of(members[a]);
        assert(members.contains(line[k]));
    }
    lemma_by_places(order);
    assert forall|i: int, j: int| 0 <= i < j < items.len() implies so(
        #[trigger] items[i],
        #[trigger] items[j],
    ) by {
        assert(line.index_of(rows[i]) <= line.index_of(rows[j]));
    }
    lemma_stable(items, by, so);
    let out = sorted(items, by);
    let every = out.map_values(|i: Item| i.value);
    assert(values_in_turn(w.env, made, table, members, turn, own) == Ok::<Seq<Value>, Stop>(every));
    let v = aggregated(w.env, a, every, present(every));
    assert(aggregate(w.env, made, table, members, turn, here) == Ok::<Value, Stop>(v));
    let last = a.agg is Last;
    let k = lemma_present_end(every, last);
    lemma_end_of(order, spot, line, table, members, value, last, rows, items, out, every, k, v);
}

/// The engine's order has each row once.
pub proof fn lemma_line(e: Env, turn: Site, n: nat)
    ensures
        picked(e, turn, n).no_duplicates(),
        picked(e, turn, n).len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] picked(e, turn, n).contains(i),
{
    let line = picked(e, turn, n);
    assert(is_order(line, n)) by {
        if !is_order((e.order)(turn, n), n) {
            assert(line =~= Seq::new(n, |i: int| i));
        }
    }
    assert forall|i: int| 0 <= i < n implies #[trigger] line.contains(i) by {
        super::groups::lemma_order_has(line, n, i);
    }
}

/// How places stand is an order.
pub(crate) proof fn lemma_by_places(order: Seq<By>)
    ensures
        ({
            let by = |x: Item, y: Item| places(order, x.place, y.place, order.len());
            &&& forall|a: Item, b: Item| #[trigger] by(b, a) == turned(by(a, b))
            &&& forall|a: Item, b: Item, c: Item|
                !(#[trigger] by(a, b) is After) && !(#[trigger] by(b, c) is After) ==> !(by(
                    a,
                    c,
                ) is After)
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
}

/// The value of the end of the sorted items is that of the end of the rows.
#[verifier::spinoff_prover]
proof fn lemma_end_of(
    order: Seq<By>,
    spot: spec_fn(Record) -> Seq<Key>,
    line: Seq<int>,
    table: Table,
    members: Seq<int>,
    value: spec_fn(Record) -> Value,
    last: bool,
    rows: Seq<int>,
    items: Seq<Item>,
    out: Seq<Item>,
    every: Seq<Value>,
    k: int,
    v: Value,
)
    requires
        items == ended_items(table, spot, value, rows),
        every == out.map_values(|i: Item| i.value),
        forall|x: Item| #[trigger] out.contains(x) <==> items.contains(x),
        forall|i: int, j: int|
            0 <= i < j < out.len() ==> stands_by(
                |x: Item, y: Item| places(order, x.place, y.place, order.len()),
                |x: Item, y: Item| line.index_of(x.row) <= line.index_of(y.row),
                #[trigger] out[i],
                #[trigger] out[j],
            ),
        forall|a: int| 0 <= a < rows.len() ==> members.contains(#[trigger] rows[a]),
        forall|a: int| 0 <= a < members.len() ==> rows.contains(#[trigger] members[a]),
        present(every).len() == 0 <==> forall|i: int|
            0 <= i < every.len() ==> #[trigger] every[i] is Missing,
        present(every).len() == 0 ==> v is Missing,
        present(every).len() > 0 ==> 0 <= k < every.len() && !(every[k] is Missing) && v == every[k]
            && forall|i: int|
            0 <= i < every.len() && !(#[trigger] every[i] is Missing) ==> if last {
                i <= k
            } else {
                k <= i
            },
    ensures
        is_of_end(order, spot, line, table, members, value, last, v),
{
    hide(places);
    let full = |m: int| 0 <= m < members.len() && has_one(table, members, value, m);
    // Each row stands among the sorted items, and each of those is a row.
    assert forall|m: int| 0 <= m < members.len() implies #[trigger] out.contains(
        item_at(table, spot, value, members[m]),
    ) by {
        let a = choose|a: int| 0 <= a < rows.len() && rows[a] == members[m];
        assert(rows.contains(members[m]));
        assert(items[a] == item_at(table, spot, value, members[m]));
    }
    if exists|m: int| #[trigger] full(m) {
        let m = choose|m: int| #[trigger] full(m);
        assert(out.contains(item_at(table, spot, value, members[m])));
        let i = choose|i: int|
            0 <= i < out.len() && out[i] == item_at(table, spot, value, members[m]);
        assert(!(every[i] is Missing));
        assert(present(every).len() > 0);
        assert(out.contains(out[k]));
        assert(items.contains(out[k]));
        let a = choose|a: int| 0 <= a < items.len() && items[a] == out[k];
        assert(members.contains(rows[a]));
        let own = choose|own: int| 0 <= own < members.len() && members[own] == rows[a];
        assert(out[k] == item_at(table, spot, value, members[own]));
        assert(every[k] == one(value(table[members[own]].row)));
        assert(is_end(order, spot, line, table, members, value, last, own)) by {
            assert forall|j: int|
                0 <= j < members.len() && #[trigger] has_one(
                    table,
                    members,
                    value,
                    j,
                ) implies if last {
                precedes(order, spot, line, table, members[j], members[own])
            } else {
                precedes(order, spot, line, table, members[own], members[j])
            } by {
                assert(out.contains(item_at(table, spot, value, members[j])));
                let l = choose|l: int|
                    0 <= l < out.len() && out[l] == item_at(table, spot, value, members[j]);
                assert(!(every[l] is Missing));
                if l == k {
                    lemma_tied_itself(order, spot(table[members[own]].row));
                } else if last {
                    assert(stands_by(
                        |x: Item, y: Item| places(order, x.place, y.place, order.len()),
                        |x: Item, y: Item| line.index_of(x.row) <= line.index_of(y.row),
                        out[l],
                        out[k],
                    ));
                } else {
                    assert(stands_by(
                        |x: Item, y: Item| places(order, x.place, y.place, order.len()),
                        |x: Item, y: Item| line.index_of(x.row) <= line.index_of(y.row),
                        out[k],
                        out[l],
                    ));
                }
            }
        }
        assert(has_one(table, members, value, m));
    } else {
        assert forall|i: int| 0 <= i < every.len() implies #[trigger] every[i] is Missing by {
            assert(out.contains(out[i]));
            assert(items.contains(out[i]));
            let a = choose|a: int| 0 <= a < items.len() && items[a] == out[i];
            assert(members.contains(rows[a]));
            let own = choose|own: int| 0 <= own < members.len() && members[own] == rows[a];
            assert(!full(own));
        }
        assert forall|m: int| 0 <= m < members.len() implies !#[trigger] has_one(
            table,
            members,
            value,
            m,
        ) by {
            assert(!full(m));
        }
    }
}

/// A place is tied with itself.
proof fn lemma_tied_itself(order: Seq<By>, a: Seq<Key>)
    ensures
        places(order, a, a, order.len()) is Tied,
{
    lemma_places_order(order, a, a, a, order.len());
}

} // verus!
