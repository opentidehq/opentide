//! What one aggregate of a `group` node that has an order gives of some rows: the values that it
//! reads, in an order of the rows that is sorted by the order's keys.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::aggregate::{
    Item, aggregate, aggregated, items_in_turn, own_scope, values_in_turn,
};
use opentide_semantics::env::{Env, Scope, Site, Stop, Table as Tuples, is_order, picked};
use opentide_semantics::function::{present, sorted};
use opentide_semantics::keys::{as_keys, as_ordered, place_of, places, times_in};
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Key, Order, Record, Value, one};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

use super::agg_told::{rows_read, values_read};
use super::flows::plain;
use super::group_told::{always_gives, gave, gave_at};
use super::meaning::groups::in_this_turn;
use crate::told::ends::{ended_items, item_at, lemma_ended_items, lemma_line, orders_on};
use crate::told::groups::{are_rows, rises};
use crate::told::repeated::all_in;
use crate::told::rows::{
    directions, lemma_places_order, lemma_places_stand, lemma_read_values, lemma_sorted_order,
    stands, within,
};
use crate::told::windows::{all_rows_are, lemma_passing};
use crate::told::{alike, gives, tells};

verus! {

/// Whether `first` or `last` with an order reads `value` of each row, and the rows that `only`
/// says, in the order of keys that read `spot`, where a row is one of which `good` holds.
pub open spec fn picks(
    w: World,
    m: means::Aggregate,
    keys: Seq<means::OrderKey>,
    value: spec_fn(Record) -> Value,
    only: spec_fn(Record) -> bool,
    spot: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
) -> bool {
    &&& m.agg is First || m.agg is Last
    &&& !m.each
    &&& m.estimate is None
    &&& m.order == Some(means::Choice::Set(keys))
    &&& m.of matches Some(x) && forall|here: Scope|
        plain(here) && good(here.row) ==> #[trigger] gives(w, x, here, value(here.row))
    &&& match m.condition {
        Some(c) => forall|here: Scope|
            plain(here) && good(here.row) ==> #[trigger] tells(w, c, here, only(here.row)),
        None => forall|row: Record| good(row) ==> #[trigger] only(row),
    }
    &&& forall|here: Scope, v: Value, k: int|
        plain(here) && good(here.row) && 0 <= k < keys.len() ==> #[trigger] gives(
            w,
            keys[k].by,
            here.element(0, "value"@, v),
            spot(here.row)[k],
        )
    &&& forall|row: Record| (#[trigger] spot(row)).len() == keys.len()
}

/// Whether some of the rows `of` are turned so that none stands before one that is before it.
pub open spec fn turned_by(
    by: Seq<(Dir, Place)>,
    rows: Tuples,
    of: Seq<int>,
    spot: spec_fn(Record) -> Seq<Value>,
    turn: Seq<int>,
) -> bool {
    &&& is_order(turn, of.len())
    &&& forall|a: int, b: int|
        0 <= a < b < turn.len() ==> !(stands(
            by,
            as_keys(spot(rows[of[#[trigger] turn[b]]].row)),
            as_keys(spot(rows[of[#[trigger] turn[a]]].row)),
            by.len(),
        ) is Before)
}

/// What the aggregate says of the values read in one order of their rows.
pub open spec fn picked_in(e: Env, m: means::Aggregate, read: Seq<Value>, turn: Seq<int>) -> Value {
    aggregated(e, m, in_this_turn(read, turn), present(in_this_turn(read, turn)))
}

/// Rows that are each there once, in an order that has each row once, are each there once.
proof fn lemma_in_order_once(line: Seq<int>, members: Seq<int>)
    requires
        line.no_duplicates(),
        members.no_duplicates(),
    ensures
        as_ordered(line, members).no_duplicates(),
        forall|x: int| #[trigger]
            as_ordered(line, members).contains(x) <==> line.contains(x) && members.contains(x),
    decreases line.len(),
{
    let out = as_ordered(line, members);
    if line.len() > 0 {
        let (front, last) = (line.drop_last(), line.last());
        lemma_in_order_once(front, members);
        lemma_times_once(members, last);
        let before = as_ordered(front, members);
        let more = Seq::new(times_in(members, last), |k: int| last);
        assert(out == before + more);
        assert(!front.contains(last)) by {
            if front.contains(last) {
                let i = choose|i: int| 0 <= i < front.len() && front[i] == last;
                assert(line[i] == line[line.len() - 1]);
            }
        }
        assert(line =~= front.push(last));
        if members.contains(last) {
            assert(out =~= before.push(last));
            assert(!before.contains(last));
            lemma_pushed_once(before, last);
        } else {
            assert(out =~= before);
        }
        assert forall|x: int| #[trigger] out.contains(x) <==> line.contains(x) && members.contains(
            x,
        ) by {
            vstd::seq_lib::lemma_seq_contains_after_push(before, last, x);
            vstd::seq_lib::lemma_seq_contains_after_push(front, last, x);
        }
    } else {
        assert(out =~= Seq::empty());
    }
}

/// One more that was not there leaves each there once.
proof fn lemma_pushed_once(of: Seq<int>, x: int)
    requires
        of.no_duplicates(),
        !of.contains(x),
    ensures
        of.push(x).no_duplicates(),
{
    let out = of.push(x);
    assert forall|i: int, j: int|
        0 <= i < out.len() && 0 <= j < out.len() && i != j implies out[i] != out[j] by {
        if i == of.len() {
            assert(of.contains(of[j]));
        } else if j == of.len() {
            assert(of.contains(of[i]));
        }
    }
}

proof fn lemma_times_once(members: Seq<int>, x: int)
    requires
        members.no_duplicates(),
    ensures
        times_in(members, x) == if members.contains(x) {
            1nat
        } else {
            0
        },
    decreases members.len(),
{
    if members.len() > 0 {
        let (front, last) = (members.drop_last(), members.last());
        lemma_times_once(front, x);
        assert(members =~= front.push(last));
        vstd::seq_lib::lemma_seq_contains_after_push(front, last, x);
        assert(!front.contains(last)) by {
            if front.contains(last) {
                let i = choose|i: int| 0 <= i < front.len() && front[i] == last;
                assert(members[i] == members[members.len() - 1]);
            }
        }
    }
}

/// The rows that an aggregate reads are among its members, each once.
proof fn lemma_rows_read(rows: Tuples, members: Seq<int>, only: spec_fn(Record) -> bool)
    requires
        are_rows(members, rows.len()),
        rises(members),
    ensures
        are_rows(rows_read(rows, members, only), rows.len()),
{
    let keep = |i: int| only(rows[i].row);
    let out = rows_read(rows, members, only);
    assert(out == members.filter(keep));
    lemma_filtered_once(members, keep);
    assert forall|i: int| 0 <= i < out.len() implies 0 <= #[trigger] out[i] < rows.len() by {
        assert(out.contains(out[i]));
        let k = choose|k: int| 0 <= k < members.len() && members[k] == out[i];
    }
}

/// A filter keeps some of what was there, each once where each was once.
proof fn lemma_filtered_once(of: Seq<int>, keep: spec_fn(int) -> bool)
    requires
        of.no_duplicates(),
    ensures
        of.filter(keep).no_duplicates(),
        forall|x: int| #[trigger] of.filter(keep).contains(x) ==> of.contains(x),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let (front, last) = (of.drop_last(), of.last());
        lemma_filtered_once(front, keep);
        assert(of =~= front.push(last));
        assert(!front.contains(last)) by {
            if front.contains(last) {
                let i = choose|i: int| 0 <= i < front.len() && front[i] == last;
                assert(of[i] == of[of.len() - 1]);
            }
        }
        if keep(last) {
            assert(!front.filter(keep).contains(last));
            lemma_pushed_once(front.filter(keep), last);
            assert(of.filter(keep) =~= front.filter(keep).push(last));
        } else {
            assert(of.filter(keep) =~= front.filter(keep));
        }
        assert forall|x: int| #[trigger] of.filter(keep).contains(x) implies of.contains(x) by {
            vstd::seq_lib::lemma_seq_contains_after_push(front, last, x);
            if keep(last) {
                vstd::seq_lib::lemma_seq_contains_after_push(front.filter(keep), last, x);
            }
        }
    }
}

/// A filter that keeps everything changes nothing.
proof fn lemma_all_kept(of: Seq<int>, keep: spec_fn(int) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> keep(#[trigger] of[i]),
    ensures
        of.filter(keep) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let front = of.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies keep(#[trigger] front[i]) by {
            assert(front[i] == of[i]);
        }
        lemma_all_kept(front, keep);
        assert(keep(of[of.len() - 1]));
        assert(of =~= front.push(of.last()));
    } else {
        assert(of.filter(keep) =~= of);
    }
}

/// `first` and `last` with an order give a value of any rows, and it is what they say of the values
/// of those that they read, in an order of them that is sorted by the order's keys.
#[verifier::spinoff_prover]
pub proof fn lemma_picked(
    w: World,
    m: means::Aggregate,
    keys: Seq<means::OrderKey>,
    rows: Tuples,
    members: Seq<int>,
    turn: Site,
    at: Scope,
    value: spec_fn(Record) -> Value,
    only: spec_fn(Record) -> bool,
    spot: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
) -> (order: Seq<int>)
    requires
        picks(w, m, keys, value, only, spot, good),
        forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
        are_rows(members, rows.len()),
        rises(members),
        plain(at),
    ensures
        turned_by(
            directions(w.env, keys),
            rows,
            rows_read(rows, members, only),
            spot,
            order,
        ),
        aggregate(w.env, opentide_semantics::meaning::agg(w, m), rows, members, turn, at)
            == Ok::<Value, Stop>(
            picked_in(
                w.env,
                m,
                values_read(rows, rows_read(rows, members, only), value),
                order,
            ),
        ),
{
    hide(places);
    hide(stands);
    let made = opentide_semantics::meaning::agg(w, m);
    let own = own_scope(m, at);
    assert(plain(own));
    let line = picked(w.env, turn, rows.len());
    let by = opentide_semantics::meaning::ordering(w, m.order->Some_0);
    assert(made.agg == m && made.of is Some) by {
        reveal(opentide_semantics::meaning::agg);
    }
    assert(made.order == Some(by)) by {
        reveal(opentide_semantics::meaning::agg);
        reveal(opentide_semantics::meaning::ordering);
    }
    assert(m.order->Some_0 == means::Choice::Set(keys));
    assert(by == opentide_semantics::meaning::by(w, keys)) by {
        reveal(opentide_semantics::meaning::ordering);
        reveal(opentide_semantics::meaning::by);
    }
    assert(by.len() == keys.len()) by {
        reveal(opentide_semantics::meaning::by);
    }
    let read = rows_read(rows, members, only);
    lemma_rows_read(rows, members, only);
    assert(opentide_semantics::aggregate::rows_in(made, rows, members, own) == Ok::<
        Seq<int>,
        Stop,
    >(read)) by {
        match m.condition {
            Some(c) => {
                assert(made.condition == Some(opentide_semantics::equation::saying(w, c))) by {
                    reveal(opentide_semantics::meaning::agg);
                    reveal(opentide_semantics::meaning::says);
                }
                assert forall|there: Scope|
                    #![trigger within(there, own)]
                    within(there, own) && good(there.row) implies tells(
                    w,
                    c,
                    there,
                    only(there.row),
                ) by {
                    assert(plain(there));
                }
                lemma_passing(w, c, rows, members, own, only, good);
            },
            None => {
                assert(made.condition is None) by {
                    reveal(opentide_semantics::meaning::agg);
                    reveal(opentide_semantics::meaning::says);
                }
                assert forall|i: int| 0 <= i < members.len() implies only(
                    rows[#[trigger] members[i]].row,
                ) by {
                    assert(good(rows[members[i]].row));
                }
                lemma_all_kept(members, |i: int| only(rows[i].row));
            },
        }
    }
    lemma_line(w.env, turn, rows.len());
    lemma_in_order_once(line, read);
    let taken = as_ordered(line, read);
    assert forall|x: int| #[trigger] taken.contains(x) <==> read.contains(x) by {
        if read.contains(x) {
            let i = choose|i: int| 0 <= i < read.len() && read[i] == x;
            assert(line.contains(x));
        }
    }
    let places_of = |row: Record| as_keys(spot(row));
    assert forall|there: Scope, v: Value|
        within(there, own) && good(there.row) implies #[trigger] place_of(
        by,
        there.element(0, "value"@, v),
    ) == Ok::<Seq<Key>, Stop>(places_of(there.row)) by {
        assert(plain(there));
        lemma_place(w, keys, there, v, spot, good);
    }
    assert(all_in(rows, taken, good)) by {
        assert forall|k: int| 0 <= k < taken.len() implies 0 <= #[trigger] taken[k]
            < rows.len() by {
            assert(taken.contains(taken[k]));
            let i = choose|i: int| 0 <= i < read.len() && read[i] == taken[k];
        }
    }
    assert forall|there: Scope|
        #![trigger within(there, own)]
        within(there, own) && good(there.row) implies gives(
        w,
        m.of->Some_0,
        there,
        value(there.row),
    ) by {
        assert(plain(there));
    }
    lemma_ended_items(w, m, rows, taken, own, places_of, value, good);
    let items = ended_items(rows, places_of, value, taken);
    let compare = |x: Item, y: Item| places(by, x.place, y.place, by.len());
    crate::told::ends::lemma_by_places(by);
    let of = |x: Item| x.row;
    assert forall|i: int, j: int| 0 <= i < j < items.len() implies of(#[trigger] items[i]) != of(
        #[trigger] items[j],
    ) by {
        assert(taken[i] != taken[j]);
    }
    lemma_sorted_order(items, compare, of);
    let out = sorted(items, compare);
    let every = out.map_values(|i: Item| i.value);
    assert(values_in_turn(w.env, made, rows, read, turn, own) == Ok::<Seq<Value>, Stop>(every)) by {
        assert(items_in_turn(w.env, made, rows, read, turn, own) == Ok::<Seq<Item>, Stop>(items));
    }
    // The place of each row among those read.
    let order = Seq::new(out.len(), |i: int| read.index_of(out[i].row));
    assert(taken.len() == read.len()) by {
        taken.unique_seq_to_set();
        read.unique_seq_to_set();
        assert(taken.to_set() =~= read.to_set());
    }
    assert forall|i: int| 0 <= i < out.len() implies {
        &&& 0 <= #[trigger] order[i] < read.len()
        &&& read[order[i]] == out[i].row
        &&& out[i] == item_at(rows, places_of, value, out[i].row)
    } by {
        assert(items.contains(out[i]));
        let k = choose|k: int| 0 <= k < items.len() && items[k] == out[i];
        assert(taken.contains(taken[k]));
        assert(read.contains(out[i].row));
    }
    assert(is_order(order, read.len())) by {
        assert forall|i: int, j: int| 0 <= i < j < read.len() implies #[trigger] order[i]
            != #[trigger] order[j] by {
            assert(of(out[i]) != of(out[j]));
        }
    }
    let values = values_read(rows, read, value);
    assert(every =~= in_this_turn(values, order));
    let ways = directions(w.env, keys);
    assert forall|a: int, b: int| 0 <= a < b < order.len() implies !(stands(
        ways,
        as_keys(spot(rows[read[#[trigger] order[b]]].row)),
        as_keys(spot(rows[read[#[trigger] order[a]]].row)),
        ways.len(),
    ) is Before) by {
        assert(!(compare(out[a], out[b]) is After));
        lemma_places_order(by, out[a].place, out[b].place, out[a].place, by.len());
        assert forall|k: int| 0 <= k < by.len() implies (#[trigger] by[k]).dir == ways[k].0
            && by[k].missing == ways[k].1 by {
            reveal(opentide_semantics::meaning::by);
        }
        lemma_places_stand(by, ways, out[b].place, out[a].place, by.len());
    }
    assert(opentide_semantics::aggregate::exact(w.env, made, rows, members, turn, own) == Ok::<
        (Value, nat),
        Stop,
    >((picked_in(w.env, m, values, order), present(every).len())));
    order
}

/// The place of a row by keys that read `spot`, as an aggregate reads it.
proof fn lemma_place(
    w: World,
    keys: Seq<means::OrderKey>,
    here: Scope,
    v: Value,
    spot: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        good(here.row),
        plain(here),
        forall|here: Scope, v: Value, k: int|
            plain(here) && good(here.row) && 0 <= k < keys.len() ==> #[trigger] gives(
                w,
                keys[k].by,
                here.element(0, "value"@, v),
                spot(here.row)[k],
            ),
        forall|row: Record| (#[trigger] spot(row)).len() == keys.len(),
    ensures
        place_of(opentide_semantics::meaning::by(w, keys), here.element(0, "value"@, v)) == Ok::<
            Seq<Key>,
            Stop,
        >(as_keys(spot(here.row))),
{
    let order = opentide_semantics::meaning::by(w, keys);
    let terms = order.map_values(|b: opentide_semantics::keys::By| b.term);
    let there = here.element(0, "value"@, v);
    reveal(opentide_semantics::meaning::by);
    assert(spot(here.row).len() == keys.len());
    assert forall|k: int| 0 <= k < terms.len() implies #[trigger] (terms[k])(there.part(k as nat))
        == Ok::<Value, Stop>(spot(here.row)[k]) by {
        let part = there.part(k as nat);
        assert(gives(w, keys[k].by, here.element(0, "value"@, v), spot(here.row)[k]));
        reveal(gives);
        assert(alike(part, there));
    }
    lemma_read_values(terms, there, spot(here.row));
}

} // verus!
