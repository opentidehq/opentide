//! What a `group` without keys of one `first` per column gives of at most one row: that row's
//! values, or nothing of no row (#5243).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #6133
use opentide_semantics::aggregate::{Item, aggregate, items_of};
use opentide_semantics::env::{
    Scope, Site, Stop, Table as Tuples, each, each_row, is_order, picked, taken_if,
};
use opentide_semantics::equation::group_is;
use opentide_semantics::function::{placed, sorted};
use opentide_semantics::keys::{Group, as_ordered, grouped_by};
use opentide_semantics::meaning::{World, agg, aggs, table};
use opentide_semantics::module as means;
use opentide_semantics::nodes;
use opentide_semantics::value::{Order, Record, Value, column, lemma_one_is_settled, one, over};
use opentide_semantics::words::OnEmpty;
use vstd::prelude::*;

use super::lookup::lemma_one_group;
use super::*;

verus! {

/// Whether an aggregate is the first value of the column of its own name, an absent one too,
/// in an order of no keys.
pub open spec fn is_plain_first(a: means::Aggregate) -> bool {
    &&& a.agg is First
    &&& a.of == Some(means::Term::Field(a.name, None))
    &&& a.condition is None
    &&& !a.each
    &&& a.skip_missing == means::Choice::Set(false)
    &&& a.order == Some(means::Choice::Set(Seq::<means::OrderKey>::empty()))
    &&& a.estimate is None
}

/// The value that the first of a column gives of at most one row.
pub open spec fn first_value(rows: Tuples, name: Seq<char>) -> Value {
    if rows.len() == 0 {
        Value::Missing
    } else {
        one(column(Value::Map(rows[0].row), name))
    }
}

/// Each aggregate's name with its value.
pub open spec fn firsts_named(of: Seq<means::Aggregate>, rows: Tuples) -> Record {
    Seq::new(of.len(), |i: int| (of[i].name, first_value(rows, of[i].name)))
}

/// The row that such a `group` gives of at most one row.
pub open spec fn firsts_row(of: Seq<means::Aggregate>, rows: Tuples) -> Record {
    over(Seq::empty(), firsts_named(of, rows))
}

/// At most one item is in every order.
proof fn lemma_sorted_one<T>(items: Seq<T>, by: spec_fn(T, T) -> Order)
    requires
        items.len() <= 1,
    ensures
        sorted(items, by) == items,
{
    reveal_with_fuel(sorted, 2);
    reveal_with_fuel(placed, 2);
    if items.len() == 1 {
        assert(items.drop_last() =~= Seq::empty());
        assert(sorted(items, by) =~= items);
    }
}

/// What such an aggregate reads: its column, of every row, in an order of nothing.
proof fn lemma_first_read(w: World, a: means::Aggregate)
    requires
        is_plain_first(a),
    ensures
        agg(w, a).agg == a,
        agg(w, a).condition is None,
        agg(w, a).of is Some,
        forall|here: Scope| #[trigger]
            (agg(w, a).of->0)(here) == Ok::<Value, Stop>(one(column(Value::Map(here.row), a.name))),
        agg(w, a).order is Some,
        agg(w, a).order->0.len() == 0,
{
    reveal(opentide_semantics::meaning::agg);
    reveal(opentide_semantics::meaning::ordering);
    reveal(opentide_semantics::meaning::by);
    reveal(opentide_semantics::meaning::says);
    reveal(opentide_semantics::meaning::term);
}

/// One such aggregate over all of at most one row.
#[verifier::spinoff_prover]
proof fn lemma_first_of_one(
    w: World,
    a: means::Aggregate,
    rows: Tuples,
    members: Seq<int>,
    turn: Site,
    at: Scope,
)
    requires
        is_plain_first(a),
        rows.len() <= 1,
        members == Seq::new(rows.len(), |i: int| i),
    ensures
        aggregate(w.env, agg(w, a), rows, members, turn, at) == Ok::<Value, Stop>(
            first_value(rows, a.name),
        ),
{
    let of = agg(w, a);
    lemma_first_read(w, a);
    let own = opentide_semantics::aggregate::own_scope(a, at);
    let order = picked(w.env, turn, rows.len());
    assert(is_order(order, rows.len())) by {
        assert(is_order(Seq::new(rows.len(), |i: int| i), rows.len()));
    }
    lemma_as_ordered(order, rows.len());
    assert(as_ordered(order, members) == order);
    let found = items_of(of, rows, order, own);
    assert(found matches Ok(items) && items.len() == rows.len() && (rows.len() == 1
        ==> items[0].value == first_value(rows, a.name))) by {
        reveal_with_fuel(each_row, 2);
        if rows.len() == 1 {
            assert(order[0] == 0);
            let here = own.on(0, rows[0].row);
            let v = one(column(Value::Map(rows[0].row), a.name));
            assert(here.part(0).row == rows[0].row);
            assert((of.of->0)(here.part(0)) == Ok::<Value, Stop>(v));
            lemma_one_is_settled(column(Value::Map(rows[0].row), a.name));
        }
    }
    let items = found->Ok_0;
    let by = of.order->0;
    let stand = |x: Item, y: Item| opentide_semantics::keys::places(by, x.place, y.place, by.len());
    lemma_sorted_one(items, stand);
    let every = items.map_values(|i: Item| i.value);
    assert(opentide_semantics::aggregate::values_in_turn(w.env, of, rows, members, turn, own)
        == Ok::<Seq<Value>, Stop>(every));
}

/// Such aggregates over all of at most one row give its values, or none.
#[verifier::spinoff_prover]
proof fn lemma_firsts_of_one(
    w: World,
    of: Seq<means::Aggregate>,
    rows: Tuples,
    members: Seq<int>,
    turn: Site,
    at: Scope,
)
    requires
        forall|k: int| 0 <= k < of.len() ==> is_plain_first(#[trigger] of[k]),
        rows.len() <= 1,
        members == Seq::new(rows.len(), |i: int| i),
    ensures
        nodes::aggregates(w.env, aggs(w, of), rows, members, turn, at) == Ok::<Record, Stop>(
            firsts_named(of, rows),
        ),
{
    hide(is_plain_first);
    hide(first_value);
    reveal(opentide_semantics::meaning::aggs);
    let made = aggs(w, of);
    let f = |i: int| aggregate(w.env, made[i], rows, members, turn, at);
    let values = Seq::new(of.len(), |i: int| first_value(rows, of[i].name));
    assert forall|i: int| 0 <= i < made.len() implies #[trigger] f(i) == Ok::<Value, Stop>(
        values[i],
    ) by {
        assert(made[i] == agg(w, of[i]));
        lemma_first_of_one(w, of[i], rows, members, turn, at);
    }
    lemma_each(made.len(), f);
    assert forall|i: int| 0 <= i < made.len() implies (#[trigger] made[i]).agg.name
        == of[i].name by {
        assert(made[i] == agg(w, of[i]));
        assert(is_plain_first(of[i])) by {
            reveal(is_plain_first);
        }
        lemma_first_read(w, of[i]);
    }
    assert(each(made.len(), f) matches Ok(got) && got =~= values);
    let column = firsts_named(of, rows);
    assert(nodes::aggregates(w.env, made, rows, members, turn, at) matches Ok(got) && got
        =~= column);
}

/// Such a `group` gives one row of at most one: its values, or none.
#[verifier::spinoff_prover]
pub proof fn lemma_group_of_one(w: World, p: means::Plan, at: Scope)
    requires
        p matches means::Plan::Group { names, keys, aggs: of, max_groups, on_empty, .. } && {
            &&& names.len() == 0
            &&& keys.terms.len() == 0
            &&& max_groups is None
            &&& on_empty == Some(means::Choice::Set(OnEmpty::Row))
            &&& forall|k: int| 0 <= k < of.len() ==> is_plain_first(#[trigger] of[k])
        },
    ensures
        match table(w, *p->Group_input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Tuples, Stop>(stop),
            Ok(rows) => rows.len() <= 1 ==> (table(w, p, at) matches Ok(out) && out.len() == 1
                && out[0].row == firsts_row(p->Group_aggs, rows)),
        },
{
    hide(is_plain_first);
    hide(first_value);
    hide(opentide_semantics::aggregate::aggregate);
    group_is(w, p, at);
    if let means::Plan::Group { input, names, keys, aggs: of, max_groups, past, on_empty } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            if rows.len() <= 1 {
                reveal(opentide_semantics::meaning::keyed);
                reveal(opentide_semantics::meaning::reads);
                let by = opentide_semantics::meaning::keyed(w, keys);
                let made = aggs(w, of);
                let own = at.part(9);
                assert(by.terms.len() == 0);
                lemma_one_group(by, rows, own.part(0), rows.len());
                let members = Seq::new(rows.len(), |i: int| i);
                let turn = own.part(3).site;
                let here = own.part(3).part(0);
                lemma_firsts_of_one(w, of, rows, members, turn, here);
                let column = Seq::new(
                    of.len(),
                    |i: int| (of[i].name, first_value(rows, of[i].name)),
                );
                let none = over(Seq::empty(), Seq::new(0, |c: int| (names[c], Value::Missing)));
                assert(none =~= Record::empty());
                let one_group = seq![Group { values: Seq::empty(), rows: members }];
                let found = grouped_by(by, rows, own.part(0), rows.len())->Ok_0;
                assert(found.alone.len() == 0);
                if rows.len() == 0 {
                    assert(members =~= Seq::<int>::empty());
                    assert(found.groups.len() == 0);
                } else {
                    assert(found.groups =~= one_group);
                }
                reveal_with_fuel(over, 2);
                reveal_with_fuel(each_row, 2);
                reveal(opentide_semantics::nodes::group);
                assert(table(w, p, at) is Ok);
                let out = table(w, p, at)->Ok_0;
                assert(out.len() == 1);
                assert(out[0].row == over(none, column));
            }
        }
    }
}

} // verus!
