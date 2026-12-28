//! Aggregates over some rows of a table (specs/mir.md, "Aggregates"), in every
//! world and scope that these are.

#[cfg(verus_keep_ghost)]
use crate::held::{
    all_held, lemma_aggregate, lemma_aggregate_opens, lemma_aggregate_well, lemma_each_aggregate,
    own_opens,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{aggregate_opens, aggregate_own, aggregate_parts};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{
    Item, aggregate, by_row, exact, items_in_turn, items_of, own_scope, rows_in, values_in_turn,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope as Sees, Site, Table, each, picked, shuffled};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::saying;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{aggregate_well, aggregates_well, extends};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::sorted;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{By, as_ordered, places};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, agg, aggs, ordering, says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::aggregates;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Record, Text, Value as Means};

use crate::aggregated::{aggregated, estimated, how_many};
use crate::by_order::ways;
#[cfg(verus_keep_ghost)]
use crate::chosen::to_ints;
use crate::chosen::{as_picked, passing};
#[cfg(verus_keep_ghost)]
use crate::family::{
    Family, agrees, all_give, gives, is_here, lemma_next, lemma_none, lemma_stops, pushed,
};
use crate::given::{Ended, Given, Picks};
#[cfg(verus_keep_ghost)]
use crate::given::{are_open, given_by, lacking, lemma_open_both, order_of};
#[cfg(verus_keep_ghost)]
use crate::grouping::{are_rows, ints_of};
use crate::items::{Taken, items};
#[cfg(verus_keep_ghost)]
use crate::items::{all_items, all_long, item_of, order_if, to_items, ways_are};
use crate::keyed::{again, all_again};
use crate::lists::how_many_present;
use crate::module::{Agg, Aggregate};
#[cfg(verus_keep_ghost)]
use crate::picks::numbers_of;
use crate::picks::order;
use crate::scope::{Here, Scope};
use crate::size::{add_up, keep};
#[cfg(verus_keep_ghost)]
use crate::sorting::first;
use crate::standing::{Way, in_order};
#[cfg(verus_keep_ghost)]
use crate::standing::{by_place, lemma_sorted, lemma_stands, places_of, runs};
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::{lines_of, paired};
#[cfg(verus_keep_ghost)]
use crate::terms::{to_value, to_values};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{aggregate_of, aggregates_of, module_of, names_of, ordering_of, predicate_of};

verus! {

/// How two values stand by their places.
pub open(crate) spec fn item_order(order: Seq<By>) -> spec_fn(Item, Item) -> Order {
    |x: Item, y: Item| places(order, x.place, y.place, order.len())
}

/// The values of some items.
pub open(crate) spec fn item_values(of: Seq<Item>) -> Seq<Means> {
    of.map_values(|i: Item| i.value)
}

/// A value and how many were read, to the definition.
pub open(crate) spec fn to_exact(r: Result<(Value, usize), Ended>) -> Result<(Means, nat), Ended> {
    match r {
        Ok((v, many)) => Ok((value_of(v), many as nat)),
        Err(why) => Err(why),
    }
}

/// What an aggregate is, part by part.
proof fn lemma_agg(f: World, a: Aggregate)
    ensures
        ({
            let of = agg(f, aggregate_of(a));
            &&& of.agg == aggregate_of(a)
            &&& of.of is Some == a.of is Some
            &&& of.condition == match a.condition {
                Some(p) => Some(saying(f, predicate_of(p))),
                None => None,
            }
            &&& of.order == match order_if(a.order) {
                Some(order) => Some(ordering(f, order)),
                None => None,
            }
        }),
{
    reveal(agg);
    reveal(says);
}

} // verus!

/// The values of what was read, as it stands.
#[verus_spec(r =>
    ensures
        values_of(r) == item_values(all_items(of@)),
)]
fn values_read(of: &Vec<Taken>) -> Vec<Value> {
    let mut out: Vec<Value> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> value_of(#[trigger] out@[k]) == value_of(of@[k].value),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        out.push(again(&of[i].value));
        i += 1;
    }
    proof! { assert(values_of(out) =~= item_values(all_items(of@))); }
    out
}

/// The values of what was read, in order.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < of@.len() ==> (#[trigger] of@[i]).place@.len() == ways@.len(),
    ensures
        forall|order: Seq<By>| #[trigger] runs(order, ways@) ==> values_of(r) == item_values(
            sorted(all_items(of@), item_order(order)),
        ),
)]
fn values_in_order(ways: &Vec<Way>, of: &Vec<Taken>) -> Vec<Value> {
    let mut places: Vec<Vec<Value>> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            places@.len() == i,
            forall|i: int| 0 <= i < of@.len() ==> (#[trigger] of@[i]).place@.len() == ways@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] places@[k])@.len() == ways@.len()
                && values_of(places@[k]) == values_of(of@[k].place),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        places.push(all_again(&of[i].place));
        i += 1;
    }
    let found = in_order(ways, &places);
    let mut out: Vec<Value> = Vec::with_capacity(found.len());
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= found@.len(),
            out@.len() == k,
            crate::sorting::below(ints_of(found@), of@.len() as int),
            forall|j: int| 0 <= j < k ==> value_of(#[trigger] out@[j]) == value_of(
                of@[found@[j] as int].value,
            ),
        decreases found@.len() - k,
    ))]
    while k < found.len() {
        proof! { assert(ints_of(found@)[k as int] == found@[k as int]); }
        out.push(again(&of[found[k]].value));
        k += 1;
    }
    proof! {
        let all = all_items(of@);
        let by = by_place(ways@, places_of(places@));
        assert forall|order: Seq<By>| #[trigger] runs(order, ways@) implies values_of(out)
            == item_values(sorted(all, item_order(order))) by {
            assert forall|i: int, j: int| 0 <= i < all.len() && 0 <= j < all.len() implies
                item_order(order)(all[i], all[j]) == #[trigger] by(i, j) by {
                assert(places_of(places@)[i] == all[i].place);
                assert(places_of(places@)[j] == all[j].place);
                lemma_stands(order, ways@, all[i].place, all[j].place, order.len());
            }
            lemma_sorted(all, item_order(order), by, all.len());
            assert(all.take(all.len() as int) =~= all);
            assert(values_of(out) =~= item_values(sorted(all, item_order(order))));
        }
    }
    out
}

/// The rows an aggregate reads: those of which its `where` is true.
#[verus_spec(r =>
    requires
        all_held(*w, aggregate_own(aggregate_of(*a))),
        are_rows(rows@, table@.len() as int),
    ensures
        forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> agrees(
            *w,
            to_ints(r),
            rows_in(agg(f, aggregate_of(*a)), lines_of(table@), ints_of(rows@), s),
        ),
        r matches Ok(r) ==> are_rows(r@, table@.len() as int),
    decreases w.left, *a, 4nat,
)]
fn rows_read(
    w: &Here<'_>,
    a: &Aggregate,
    table: &Vec<Line>,
    rows: &Vec<usize>,
    at: Scope<'_>,
) -> Result<Vec<usize>, Ended> {
    proof! { lemma_aggregate(module_of(*w.module), *a); }
    let r = match &a.condition {
        Some(p) => passing(w, p, table, rows, at),
        None => Ok(rows.clone()),
    };
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            to_ints(r),
            rows_in(agg(f, aggregate_of(*a)), lines_of(table@), ints_of(rows@), s),
        ) by {
            lemma_agg(f, *a);
            assert(is_here(*w, at, f, s.part(1)));
        }
    }
    r
}

/// Whether an aggregate reads a row, and not a value.
#[verus_spec(r =>
    ensures
        r == by_row(aggregate_of(*a)),
)]
fn reads_a_row(a: &Aggregate) -> bool {
    matches!(a.agg, Agg::First | Agg::Last)
}

/// Values in the order the engine picks for them: the same ones where that
/// leaves them as they stand, which it does for one value or none.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => {
                &&& forall|e: Env, site: Site|
                    extends(e, given_by(*g)) ==> #[trigger] shuffled(e, site, all_items(of@))
                        == all_items(r@)
                &&& forall|k: int|
                    0 <= k < r@.len() ==> exists|j: int|
                        0 <= j < of@.len() && (#[trigger] r@[k]).place@.len() == (
                        #[trigger] of@[j]).place@.len()
            },
            Err(Ended::Lacks(what)) => lacking(*g, what),
            Err(_) => false,
        },
)]
fn dealt(g: &Given<'_>, of: Vec<Taken>) -> Result<Vec<Taken>, Ended> {
    if of.len() <= 1 || matches!(g.env.pick, Some(Picks::First)) {
        proof! {
            assert forall|e: Env, site: Site| extends(e, given_by(*g)) implies
                #[trigger] shuffled(e, site, all_items(of@)) == all_items(of@) by {
                let n = of@.len();
                assert(all_items(of@).len() == n);
                if n > 1 {
                    assert(e.order == given_by(*g).order->Some_0);
                    assert((e.order)(site, n) == order_of(Picks::First, n));
                }
                assert(picked(e, site, n) =~= Seq::new(n, |i: int| i));
                assert(shuffled(e, site, all_items(of@)) =~= all_items(of@));
            }
            assert forall|k: int| 0 <= k < of@.len() implies exists|j: int|
                0 <= j < of@.len() && (#[trigger] of@[k]).place@.len() == (
                #[trigger] of@[j]).place@.len() by {
                assert(of@[k].place@.len() == of@[k].place@.len());
            }
        }
        return Ok(of);
    }
    let picks = order(g, of.len())?;
    let mut out: Vec<Taken> = Vec::with_capacity(picks.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= picks@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < picks@.len() ==> #[trigger] picks@[k] < of@.len(),
            forall|k: int| 0 <= k < i ==> item_of(#[trigger] out@[k]) == item_of(
                of@[picks@[k] as int]) && out@[k].place@.len() == of@[picks@[k] as int].place@.len(),
        decreases picks@.len() - i,
    ))]
    while i < picks.len() {
        let one = &of[picks[i]];
        out.push(Taken {
            value: again(&one.value),
            row: one.row,
            place: all_again(&one.place),
        });
        proof! {
            assert(values_of(out@[i as int].place) == values_of(one.place));
            assert(values_of(out@[i as int].place).len() == values_of(one.place).len());
        }
        i += 1;
    }
    proof! {
        assert forall|e: Env, site: Site| extends(e, given_by(*g)) implies
            #[trigger] shuffled(e, site, all_items(of@)) == all_items(out@) by {
            assert(all_items(of@).len() == of@.len());
            assert(picked(e, site, of@.len()) == numbers_of(picks@));
            assert(shuffled(e, site, all_items(of@)) =~= all_items(out@));
        }
        assert forall|k: int| 0 <= k < out@.len() implies exists|j: int|
            0 <= j < of@.len() && (#[trigger] out@[k]).place@.len() == (#[trigger] of@[j]).place@.len() by {
            assert(out@[k].place@.len() == of@[picks@[k] as int].place@.len());
        }
    }
    Ok(out)
}

/// The values an aggregate reads of some rows, in the order the engine picks.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, aggregate_own(aggregate_of(*a))),
        are_open(*w.env, own_opens(aggregate_of(*a))),
        ways_are(*w, a.order, ways@),
        a.of is Some,
        are_rows(rows@, table@.len() as int),
    ensures
        forall|f: World, s: Sees, turn: Site| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_items(r),
            #[trigger] items_in_turn(
                f.env,
                agg(f, aggregate_of(*a)),
                lines_of(table@),
                ints_of(rows@),
                turn,
                s,
            ),
        ),
        r matches Ok(r) ==> all_long(r@, *a, ways@.len()),
    decreases w.left, *a, 4nat,
)]
fn in_turn(
    w: &Here<'_>,
    a: &Aggregate,
    ways: &Vec<Way>,
    table: &Vec<Line>,
    rows: &Vec<usize>,
    at: Scope<'_>,
) -> Result<Vec<Taken>, Ended> {
    if reads_a_row(a) {
        let picks = as_picked(w.env, rows, table.len())?;
        let r = items(w, a, ways, table, &picks, at);
        proof! {
            assert forall|f: World, s: Sees, turn: Site| is_here(*w, at, f, s) implies agrees(
                *w,
                to_items(r),
                #[trigger] items_in_turn(
                    f.env,
                    agg(f, aggregate_of(*a)),
                    lines_of(table@),
                    ints_of(rows@),
                    turn,
                    s,
                ),
            ) by {
                lemma_agg(f, *a);
                assert(as_ordered(picked(f.env, turn, table@.len()), ints_of(rows@)) == ints_of(picks@));
                assert(agrees(
                    *w,
                    to_items(r),
                    items_of(agg(f, aggregate_of(*a)), lines_of(table@), ints_of(picks@), s),
                ));
            }
        }
        r
    } else {
        let found = items(w, a, ways, table, rows, at);
        proof_decl! { let ghost given = to_items(found); }
        let r = match found {
            Err(why) => Err(why),
            Ok(found) => dealt(w.env, found),
        };
        proof! {
            assert forall|f: World, s: Sees, turn: Site| is_here(*w, at, f, s) implies agrees(
                *w,
                to_items(r),
                #[trigger] items_in_turn(
                    f.env,
                    agg(f, aggregate_of(*a)),
                    lines_of(table@),
                    ints_of(rows@),
                    turn,
                    s,
                ),
            ) by {
                lemma_agg(f, *a);
                assert(agrees(
                    *w,
                    given,
                    items_of(agg(f, aggregate_of(*a)), lines_of(table@), ints_of(rows@), s),
                ));
            }
        }
        r
    }
}

/// The values an aggregate reads of some rows, in its order.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, aggregate_own(aggregate_of(*a))),
        are_open(*w.env, own_opens(aggregate_of(*a))),
        a.of is Some,
        are_rows(rows@, table@.len() as int),
    ensures
        forall|f: World, s: Sees, turn: Site| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_values(r),
            #[trigger] values_in_turn(
                f.env,
                agg(f, aggregate_of(*a)),
                lines_of(table@),
                ints_of(rows@),
                turn,
                s,
            ),
        ),
    decreases w.left, *a, 5nat,
)]
fn values_taken(
    w: &Here<'_>,
    a: &Aggregate,
    table: &Vec<Line>,
    rows: &Vec<usize>,
    at: Scope<'_>,
) -> Result<Vec<Value>, Ended> {
    proof! { broadcast use lemma_open_both; }
    let how = match &a.order {
        Some(order) => ways(w, order)?,
        None => Vec::new(),
    };
    let found = in_turn(w, a, &how, table, rows, at);
    proof_decl! { let ghost given = to_items(found); }
    let r = match found {
        Err(why) => Err(why),
        Ok(found) => Ok(if a.order.is_some() {
            values_in_order(&how, &found)
        } else {
            values_read(&found)
        }),
    };
    proof! {
        assert forall|f: World, s: Sees, turn: Site| is_here(*w, at, f, s) implies agrees(
            *w,
            to_values(r),
            #[trigger] values_in_turn(
                f.env,
                agg(f, aggregate_of(*a)),
                lines_of(table@),
                ints_of(rows@),
                turn,
                s,
            ),
        ) by {
            lemma_agg(f, *a);
            assert(agrees(
                *w,
                given,
                items_in_turn(
                    f.env,
                    agg(f, aggregate_of(*a)),
                    lines_of(table@),
                    ints_of(rows@),
                    turn,
                    s,
                ),
            ));
            if a.order is Some {
                assert(runs(ordering(f, ordering_of(a.order->Some_0)), how@));
            }
        }
    }
    r
}

/// An aggregate's own value over some rows, and how many values it read.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, aggregate_own(aggregate_of(*a))),
        are_open(*w.env, own_opens(aggregate_of(*a))),
        aggregate_well(aggregate_of(*a), true),
        are_rows(rows@, table@.len() as int),
    ensures
        forall|f: World, s: Sees, turn: Site| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_exact(r),
            #[trigger] exact(
                f.env,
                agg(f, aggregate_of(*a)),
                lines_of(table@),
                ints_of(rows@),
                turn,
                s,
            ),
        ),
    decreases w.left, *a, 6nat,
)]
fn read_exactly(
    w: &Here<'_>,
    a: &Aggregate,
    table: &Vec<Line>,
    rows: &Vec<usize>,
    at: Scope<'_>,
) -> Result<(Value, usize), Ended> {
    let read = rows_read(w, a, table, rows, at);
    proof_decl! { let ghost given = to_ints(read); }
    let r = match &read {
        Err(why) => Err(why.again()),
        Ok(rows) => {
            if a.of.is_none() {
                if matches!(a.agg, Agg::Count) {
                    match how_many(rows.len()) {
                        Ok(v) => Ok((v, rows.len())),
                        Err(why) => Err(why),
                    }
                } else {
                    Ok((Value::Missing, rows.len()))
                }
            } else {
                match values_taken(w, a, table, rows, at) {
                    Err(why) => Err(why),
                    Ok(every) => match add_up(w.budget, &a.agg, &every) {
                        Err(why) => Err(why),
                        Ok(()) => match aggregated(w.env, a, &every) {
                            Err(why) => Err(why),
                            Ok(v) => Ok((v, how_many_present(&every))),
                        },
                    },
                }
            }
        }
    };
    proof! {
        assert forall|f: World, s: Sees, turn: Site| is_here(*w, at, f, s) implies agrees(
            *w,
            to_exact(r),
            #[trigger] exact(
                f.env,
                agg(f, aggregate_of(*a)),
                lines_of(table@),
                ints_of(rows@),
                turn,
                s,
            ),
        ) by {
            lemma_agg(f, *a);
            let of = agg(f, aggregate_of(*a));
            assert(of.order matches Some(order) ==> item_order(order) == (
                |x: Item, y: Item| places(order, x.place, y.place, order.len())));
        }
    }
    r
}

/// What an engine gives for an aggregate over some rows.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, aggregate_own(aggregate_of(*a))),
        are_open(*w.env, own_opens(aggregate_of(*a))),
        aggregate_well(aggregate_of(*a), true),
        are_rows(rows@, table@.len() as int),
    ensures
        forall|f: World, s: Sees, turn: Site| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_value(r),
            #[trigger] aggregate(
                f.env,
                agg(f, aggregate_of(*a)),
                lines_of(table@),
                ints_of(rows@),
                turn,
                s,
            ),
        ),
    decreases w.left, *a, 7nat,
)]
pub(crate) fn over_rows(
    w: &Here<'_>,
    a: &Aggregate,
    table: &Vec<Line>,
    rows: &Vec<usize>,
    at: Scope<'_>,
) -> Result<Value, Ended> {
    let before = w.budget.held();
    let found = read_exactly(w, a, table, rows, at);
    proof_decl! { let ghost given = to_exact(found); }
    let r = match found {
        Err(why) => Err(why),
        Ok((v, many)) => {
            // What it read is gone, and its value stays.
            keep(w.budget, before, &v)?;
            estimated(w.env, a, v, many)
        }
    };
    proof! {
        assert forall|f: World, s: Sees, turn: Site| is_here(*w, at, f, s) implies agrees(
            *w,
            to_value(r),
            #[trigger] aggregate(
                f.env,
                agg(f, aggregate_of(*a)),
                lines_of(table@),
                ints_of(rows@),
                turn,
                s,
            ),
        ) by {
            lemma_agg(f, *a);
            // It is computed in a scope of its own, where only the site differs.
            let own = own_scope(agg(f, aggregate_of(*a)).agg, s);
            assert(is_here(*w, at, f, own));
            assert(agrees(
                *w,
                given,
                exact(f.env, agg(f, aggregate_of(*a)), lines_of(table@), ints_of(rows@), turn, own),
            ));
        }
    }
    r
}

verus! {

/// The names of some aggregates' columns.
pub open(crate) spec fn agg_names(of: Seq<Aggregate>) -> Seq<Text> {
    of.map_values(|a: Aggregate| a.name@)
}

/// The aggregate with this number over some rows.
pub open(crate) spec fn of_aggs(
    of: Seq<Aggregate>,
    table: Table,
    rows: Seq<int>,
    turn: Site,
) -> Family<Means> {
    |f: World, s: Sees| |i: int| aggregate(f.env, agg(f, aggregate_of(of[i])), table, rows, turn, s)
}

/// Aggregates give their columns one by one.
#[verifier::spinoff_prover]
proof fn lemma_aggregates(
    f: World,
    of: Vec<Aggregate>,
    table: Table,
    rows: Seq<int>,
    turn: Site,
    s: Sees,
)
    ensures
        aggregates(f.env, aggs(f, aggregates_of(of)), table, rows, turn, s) == match each(
            of@.len(),
            of_aggs(of@, table, rows, turn)(f, s),
        ) {
            Err(stop) => Err(stop),
            Ok(values) => Ok(paired(agg_names(of@), values)),
        },
{
    reveal(aggs);
    broadcast use each_same;

    let all = aggs(f, aggregates_of(of));
    assert(all.len() == of@.len());
    assert forall|i: int| 0 <= i < of@.len() implies #[trigger] all[i].agg.name == of@[i].name@ by {
        lemma_agg(f, of@[i]);
    }
    let one_by_one = |i: int| aggregate(f.env, all[i], table, rows, turn, s);
    assert(each(of@.len(), one_by_one) == each(of@.len(), of_aggs(of@, table, rows, turn)(f, s)));
    if let Ok(values) = each(of@.len(), one_by_one) {
        assert(Seq::new(all.len(), |i: int| (all[i].agg.name, values[i])) =~= paired(
            agg_names(of@),
            values,
        ));
    }
}

/// The columns of some aggregates.
pub open(crate) spec fn to_columns(names: Seq<Text>, r: Result<Vec<Value>, Ended>) -> Result<
    Record,
    Ended,
> {
    match r {
        Ok(values) => Ok(paired(names, values_of(values))),
        Err(why) => Err(why),
    }
}

} // verus!

/// The names of some aggregates' columns.
#[verus_spec(r =>
    ensures
        names_of(r) == agg_names(of@),
        r@.len() == of@.len(),
)]
pub(crate) fn columns_of_aggs(of: &Vec<Aggregate>) -> Vec<String> {
    let mut out: Vec<String> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] out@[k])@ == of@[k].name@,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        out.push(of[i].name.clone());
        i += 1;
    }
    proof! { assert(names_of(out) =~= agg_names(of@)); }
    out
}

/// The values of some aggregates over some rows.
#[expect(
    clippy::too_many_lines,
    reason = "one loop, and what each way out of it proves"
)]
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, aggregate_parts(aggregates_of(*of))),
        are_open(*w.env, aggregate_opens(aggregates_of(*of))),
        aggregates_well(aggregates_of(*of), false),
        are_rows(rows@, table@.len() as int),
    ensures
        forall|f: World, s: Sees, turn: Site| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_columns(agg_names(of@), r),
            #[trigger] aggregates(
                f.env,
                aggs(f, aggregates_of(*of)),
                lines_of(table@),
                ints_of(rows@),
                turn,
                s,
            ),
        ),
        r matches Ok(r) ==> r@.len() == of@.len(),
    decreases w.left, *of,
)]
pub(crate) fn all_over_rows(
    w: &Here<'_>,
    of: &Vec<Aggregate>,
    table: &Vec<Line>,
    rows: &Vec<usize>,
    at: Scope<'_>,
) -> Result<Vec<Value>, Ended> {
    let mut out: Vec<Value> = Vec::with_capacity(of.len());
    let mut gone = false;
    let mut i: usize = 0;
    proof_decl! {
        let ghost table_of = lines_of(table@);
        let ghost rows_of = ints_of(rows@);
    }
    proof! {
        assert forall|turn: Site| all_give(
            *w,
            at,
            #[trigger] of_aggs(of@, table_of, rows_of, turn),
            0,
            Ok(Seq::empty()),
        ) by {
            lemma_none(*w, at, of_aggs(of@, table_of, rows_of, turn));
        }
        assert(values_of(out) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, aggregate_parts(aggregates_of(*of))),
            are_open(*w.env, aggregate_opens(aggregates_of(*of))),
            aggregates_well(aggregates_of(*of), false),
            i <= of@.len(),
            !gone ==> out@.len() == i,
            are_rows(rows@, table@.len() as int),
            table_of == lines_of(table@),
            rows_of == ints_of(rows@),
            forall|turn: Site|
                all_give(
                    *w,
                    at,
                    #[trigger] of_aggs(of@, table_of, rows_of, turn),
                    i as nat,
                    if gone { Err(Ended::Row) } else { Ok(values_of(out)) },
                ),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! {
            broadcast use lemma_each_aggregate;
            lemma_aggregate_well(*of, false, i as int);
            lemma_aggregate_opens(*w.env, *of, i as int);
        }
        let made = over_rows(w, &of[i], table, rows, at);
        proof! {
            assert forall|turn: Site| gives(
                *w,
                at,
                #[trigger] of_aggs(of@, table_of, rows_of, turn),
                i as int,
                to_value(made),
            ) by {}
        }
        match made {
            Ok(v) => {
                proof_decl! {
                    let ghost before = values_of(out);
                    let ghost so_far = if gone { Err(Ended::Row) } else { Ok(values_of(out)) };
                }
                proof! {
                    assert forall|turn: Site| all_give(
                        *w,
                        at,
                        #[trigger] of_aggs(of@, table_of, rows_of, turn),
                        i as nat + 1,
                        pushed(so_far, Ok(value_of(v))),
                    ) by {
                        let family = of_aggs(of@, table_of, rows_of, turn);
                        lemma_next(*w, at, family, i as nat, so_far, Ok(value_of(v)));
                    }
                }
                out.push(v);
                proof! { assert(values_of(out) =~= before.push(value_of(v))); }
            }
            Err(Ended::Row) => {
                proof_decl! {
                    let ghost so_far = if gone { Err(Ended::Row) } else { Ok(values_of(out)) };
                }
                proof! {
                    assert forall|turn: Site| all_give(
                        *w,
                        at,
                        #[trigger] of_aggs(of@, table_of, rows_of, turn),
                        i as nat + 1,
                        Err(Ended::Row),
                    ) by {
                        let family = of_aggs(of@, table_of, rows_of, turn);
                        lemma_next(*w, at, family, i as nat, so_far, Err(Ended::Row));
                    }
                }
                gone = true;
            }
            Err(why) => {
                proof_decl! {
                    let ghost so_far = if gone { Err(Ended::Row) } else { Ok(values_of(out)) };
                }
                proof! {
                    assert forall|turn: Site| all_give(
                        *w,
                        at,
                        #[trigger] of_aggs(of@, table_of, rows_of, turn),
                        of@.len(),
                        Err(why),
                    ) by {
                        let family = of_aggs(of@, table_of, rows_of, turn);
                        lemma_stops(*w, at, family, i as nat, of@.len(), so_far, why);
                    }
                    lemma_all_over(*w, at, *of, table_of, rows_of, Err(why));
                }
                return Err(why);
            }
        }
        i += 1;
    }
    if gone {
        proof! {
            lemma_all_over(*w, at, *of, lines_of(table@), ints_of(rows@), Err(Ended::Row));
        }
        return Err(Ended::Row);
    }
    proof! {
        lemma_all_over(*w, at, *of, lines_of(table@), ints_of(rows@), Ok(values_of(out)));
    }
    Ok(out)
}

verus! {

/// What the aggregates give one by one is their columns.
proof fn lemma_all_over(
    w: Here,
    at: Scope,
    of: Vec<Aggregate>,
    table: Table,
    rows: Seq<int>,
    r: Result<Seq<Means>, Ended>,
)
    requires
        forall|turn: Site|
            all_give(w, at, #[trigger] of_aggs(of@, table, rows, turn), of@.len(), r),
    ensures
        forall|f: World, s: Sees, turn: Site|
            is_here(w, at, f, s) ==> agrees(
                w,
                match r {
                    Ok(values) => Ok(paired(agg_names(of@), values)),
                    Err(why) => Err(why),
                },
                #[trigger] aggregates(f.env, aggs(f, aggregates_of(of)), table, rows, turn, s),
            ),
{
    assert forall|f: World, s: Sees, turn: Site| is_here(w, at, f, s) implies agrees(
        w,
        match r {
            Ok(values) => Ok(paired(agg_names(of@), values)),
            Err(why) => Err(why),
        },
        #[trigger] aggregates(f.env, aggs(f, aggregates_of(of)), table, rows, turn, s),
    ) by {
        lemma_aggregates(f, of, table, rows, turn, s);
        assert(agrees(w, r, each(of@.len(), of_aggs(of@, table, rows, turn)(f, s))));
    }
}

} // verus!
