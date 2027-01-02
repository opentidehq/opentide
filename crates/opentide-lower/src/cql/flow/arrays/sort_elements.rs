//! The subquery that `array:sort()` reads its elements in order with. [`lemma_elements_table`]
//! is its table before the aggregate: one row for each element, in the place that it has.
//! [`lemma_sorted_list`] is what the aggregate reads of such a table: one item for each row,
//! none after a later one.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_is_order};
#[cfg(verus_keep_ghost)]
use crate::told::groups::ended::{
    are_sorted, item_of, item_order, lemma_items_placed, lemma_items_sorted, orders_by,
};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
#[cfg(verus_keep_ghost)]
use crate::told::expanded::{
    Opening, cell, lemma_count, lemma_expand_tells, lemma_row_is, lists_of, rows_of, spread,
};
#[cfg(verus_keep_ghost)]
use crate::words::{DropKeep, Maps};
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{Item, values_in_turn};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Site, Stop, Table, Tuple, is_order, picked, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one, value_at};
use vstd::prelude::*;

verus! {

/// An `expand` of a column of one row that holds a list, in place, gives a row for each
/// element, in order, with the element in the column.
pub(in crate::cql) proof fn lemma_elements_table(
    w: World,
    p: means::Plan,
    at: Scope,
    t: Tuple,
    each: Text,
    items: Seq<Value>,
)
    requires
        p matches means::Plan::Expand { input, columns, index, missing, empty, maps }
            && columns == seq![(each, each)] && index is None && taken(w.env, missing) is Drop
            && taken(w.env, empty) is Drop && table(w, *input, at.part(0)) == Ok::<Table, Stop>(
            seq![t],
        ),
        cell(t, each) == Value::List(items),
    ensures
        table(w, p, at) matches Ok(rows) && rows.len() == items.len() && forall|i: int|
            0 <= i < items.len() ==> value_at((#[trigger] rows[i]).row, each) == one(items[i]),
{
    if let means::Plan::Expand { input, columns, index, missing, empty, maps } = p {
        let o = Opening {
            columns,
            index,
            missing: taken(w.env, missing),
            empty: taken(w.env, empty),
            maps: taken(w.env, maps),
            most: None,
        };
        lemma_expand_tells(w, p, at, seq![t]);
        let all = seq![t].map_values(|t: Tuple| rows_of(t, o));
        assert(all =~= seq![rows_of(t, o)]);
        assert(spread(seq![t], o) =~= rows_of(t, o)) by {
            seq![rows_of(t, o)].lemma_flatten_one_element();
        }
        let lists = lists_of(t, o);
        assert(lists.len() == 1);
        assert(lists[0] == items);
        assert(opentide_semantics::nodes::longest(lists) == items.len()) by {
            reveal_with_fuel(opentide_semantics::nodes::longest, 3);
        }
        lemma_count(t, o);
        assert forall|i: int| 0 <= i < items.len() implies value_at(
            (#[trigger] rows_of(t, o)[i]).row,
            each,
        ) == one(items[i]) by {
            lemma_row_is(t, o, i);
            assert(o.columns[0].1 == each);
        }
    }
}

/// An aggregate that lists one value of each row in an order, over rows that are each read
/// once: the values of a sequence that has one item for each row, none after a later one.
pub(in crate::cql) proof fn lemma_sorted_list(
    w: World,
    a: means::Aggregate,
    table: Table,
    members: Seq<int>,
    turn: Site,
    here: Scope,
    value: spec_fn(Record) -> Value,
    by: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        a.agg is List,
        !a.each,
        a.of matches Some(x) && forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> gives(w, x, there, value(there.row)),
        a.order matches Some(means::Choice::Set(keys)) && orders_by(w, keys, here, by, good),
        members.no_duplicates(),
        forall|k: int| 0 <= k < members.len() ==> good(table[#[trigger] members[k]].row),
    ensures
        a.order matches Some(means::Choice::Set(keys)) && exists|out| #[trigger]
            are_sorted(opentide_semantics::meaning::by(w, keys), table, members, value, by, out)
                && values_in_turn(
                w.env,
                opentide_semantics::meaning::agg(w, a),
                table,
                members,
                turn,
                here,
            ) == Ok::<Seq<Value>, Stop>(out.map_values(|i: Item| i.value)),
{
    reveal(opentide_semantics::meaning::agg);
    reveal(opentide_semantics::meaning::ordering);
    let made = opentide_semantics::meaning::agg(w, a);
    let keys = a.order->Some_0->Set_0;
    let order = opentide_semantics::meaning::by(w, keys);
    assert(made.order == Some(order));
    lemma_items_placed(w, a, table, members, here, value, by, good);
    let of = |i: int| item_of(table, value, by, i);
    let items = members.map_values(of);
    let places = picked(w.env, here.site, items.len());
    assert(is_order(places, members.len())) by {
        assert(is_order(Seq::new(items.len(), |i: int| i), items.len()));
    }
    let read = places.map_values(|i: int| members[i]);
    assert(read.map_values(of) =~= places.map_values(|i: int| items[i]));
    lemma_is_order(places, members.len());
    assert(read.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < read.len() && 0 <= j < read.len() && i != j implies read[i] != read[j] by {
            assert(places[i] != places[j]);
            assert(places.contains(places[i]) && places.contains(places[j]));
        }
    }
    assert forall|x: int| #[trigger] read.contains(x) <==> members.contains(x) by {
        if read.contains(x) {
            let k = choose|k: int| 0 <= k < read.len() && read[k] == x;
            assert(places.contains(places[k]));
            assert(members.contains(members[places[k]]));
        }
        if members.contains(x) {
            let j = choose|j: int| 0 <= j < members.len() && members[j] == x;
            assert(places.contains(j));
            let k = choose|k: int| 0 <= k < places.len() && places[k] == j;
            assert(read[k] == x);
        }
    }
    lemma_items_sorted(order, table, members, read, value, by);
    let out = opentide_semantics::function::sorted(read.map_values(of), item_order(order));
    assert(are_sorted(order, table, members, value, by, out));
}

} // verus!
