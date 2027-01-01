//! What `list` gives of some rows of a table, in an order of the rows.
//!
//! What is proved: the values of the rows that have one, in an order of these rows that the
//! order of the aggregate allows, and no more of them than it takes ([`lemma_list`]). Of rows
//! that tie nothing is said of which comes first: the engine picks it for each list by itself.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::aggregate::{
    Item, aggregate, aggregated, items_of, own_scope, rows_in, values_in_turn,
};
use opentide_semantics::env::{Env, Site, Table, shuffled, taken_if};
use opentide_semantics::function::{present, sorted};
use opentide_semantics::keys::{By, place_of, places};
use opentide_semantics::value::{Key, Record, listed, one};
use vstd::prelude::*;

use super::ends::{lemma_by_places, orders_on};
use super::pending::order::{lemma_map_multiset, lemma_shuffled_multiset};
use super::repeated::{
    all_in, item_step, items_step, lemma_each_item, lemma_items_steps, lemma_sorted_bag,
};
use super::rows::within;
use super::*;

verus! {

/// Whether an aggregate is one that [`lemma_list`] is about.
pub open spec fn is_listing(a: means::Aggregate) -> bool {
    &&& a.agg is List && a.each
    &&& a.estimate is None && a.condition is None
    &&& a.order is Some
    &&& a.empty == Some(Value::Missing)
}

/// The list of some values, no more of them than it takes.
pub open spec fn list_of(e: Env, max: Option<means::Choice<nat>>, read: Seq<Value>) -> Value {
    let values = match taken_if(e, max) {
        Some(most) if most < read.len() => read.take(most as int),
        _ => read,
    };
    if values.len() == 0 {
        Value::Missing
    } else {
        Value::List(values)
    }
}

/// The value of each of some rows.
pub open spec fn values_at(table: Table, rows: Seq<int>, value: spec_fn(Record) -> Value) -> Seq<
    Value,
> {
    rows.map_values(|i: int| value(table[i].row))
}

/// The item of a row.
spec fn item_at(
    table: Table,
    spot: spec_fn(Record) -> Seq<Key>,
    value: spec_fn(Record) -> Value,
) -> spec_fn(int) -> Item {
    |row: int| Item { value: value(table[row].row), row, place: spot(table[row].row) }
}

/// The aggregate reads one item of each row.
#[verifier::spinoff_prover]
proof fn lemma_listed_items(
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
        is_listing(a),
        orders_on(w, opentide_semantics::meaning::ordering(w, a.order->Some_0), spot, good),
        a.of matches Some(x) && forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> gives(w, x, there, value(there.row)),
        forall|row: Record| #[trigger]
            good(row) ==> one(value(row)) == value(row) && !(value(row) is List),
        all_in(table, rows, good),
    ensures
        items_of(opentide_semantics::meaning::agg(w, a), table, rows, here) == Ok::<
            Seq<Item>,
            Stop,
        >(rows.map_values(item_at(table, spot, value))),
{
    let made = opentide_semantics::meaning::agg(w, a);
    let f = items_step(made, table, rows, here);
    let all = rows.map_values(item_at(table, spot, value));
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
        let values = listed(v).map_values(|v: Value| one(v));
        assert(values =~= seq![v]);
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

/// What such an aggregate gives of some rows: `rows` has them in the order that it reads them in.
#[verifier::spinoff_prover]
pub proof fn lemma_list(
    w: World,
    a: means::Aggregate,
    table: Table,
    members: Seq<int>,
    turn: Site,
    here: Scope,
    spot: spec_fn(Record) -> Seq<Key>,
    value: spec_fn(Record) -> Value,
    good: spec_fn(Record) -> bool,
) -> (rows: Seq<int>)
    requires
        is_listing(a),
        orders_on(w, opentide_semantics::meaning::ordering(w, a.order->Some_0), spot, good),
        a.of matches Some(x) && forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> gives(w, x, there, value(there.row)),
        forall|row: Record| #[trigger]
            good(row) ==> one(value(row)) == value(row) && !(value(row) is List),
        all_in(table, members, good),
    ensures
        rows.to_multiset() == members.to_multiset(),
        ({
            let order = opentide_semantics::meaning::ordering(w, a.order->Some_0);
            forall|i: int, j: int|
                0 <= i < j < rows.len() ==> !(places(
                    order,
                    spot(table[#[trigger] rows[i]].row),
                    spot(table[#[trigger] rows[j]].row),
                    order.len(),
                ) is After)
        }),
        aggregate(w.env, opentide_semantics::meaning::agg(w, a), table, members, turn, here)
            == Ok::<Value, Stop>(list_of(w.env, a.max, present(values_at(table, rows, value)))),
{
    hide(items_of);
    hide(places);
    let made = opentide_semantics::meaning::agg(w, a);
    let own = own_scope(a, here);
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
    assert forall|there: Scope| #[trigger] within(there, own) implies within(there, here) by {}
    lemma_listed_items(w, a, table, members, own, spot, value, good);
    let item = item_at(table, spot, value);
    let items = members.map_values(item);
    let mixed = shuffled(w.env, own.site, items);
    lemma_shuffled_multiset(w.env, own.site, items);
    let by = |x: Item, y: Item| places(order, x.place, y.place, order.len());
    lemma_by_places(order);
    lemma_sorted_bag(mixed, by);
    let out = sorted(mixed, by);
    let row = |i: Item| i.row;
    let rows = out.map_values(row);
    lemma_map_multiset(out, items, row);
    assert(items.map_values(row) =~= members);
    assert forall|k: int| 0 <= k < out.len() implies #[trigger] out[k] == item(rows[k]) by {
        vstd::seq_lib::to_multiset_contains(out, out[k]);
        vstd::seq_lib::to_multiset_contains(items, out[k]);
        assert(out.contains(out[k]));
        let m = choose|m: int| 0 <= m < items.len() && items[m] == out[k];
        assert(items[m] == item(members[m]));
    }
    assert forall|i: int, j: int| 0 <= i < j < rows.len() implies !(places(
        order,
        spot(table[#[trigger] rows[i]].row),
        spot(table[#[trigger] rows[j]].row),
        order.len(),
    ) is After) by {
        assert(!(by(out[i], out[j]) is After));
    }
    let every = out.map_values(|i: Item| i.value);
    assert(every =~= values_at(table, rows, value));
    assert(values_in_turn(w.env, made, table, members, turn, own) == Ok::<Seq<Value>, Stop>(every));
    assert(rows_in(made, table, members, own) == Ok::<Seq<int>, Stop>(members));
    let v = aggregated(w.env, a, every, present(every));
    assert(aggregate(w.env, made, table, members, turn, here) == Ok::<Value, Stop>(v));
    rows
}

} // verus!
