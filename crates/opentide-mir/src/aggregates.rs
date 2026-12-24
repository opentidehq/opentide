//! Aggregates over some rows of a table (specs/mir.md, "Aggregates"), in every
//! world and scope that these are.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{Item, aggregate, exact, items_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope as Sees, picked};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::saying;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::sorted;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{By, in_picked_order, passing as formal_passing, places};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, agg, ordering, says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Value as Means};

use crate::aggregated::{aggregated, estimated, how_many};
use crate::by_order::ways;
#[cfg(verus_keep_ghost)]
use crate::chosen::to_ints;
use crate::chosen::{as_picked, passing};
#[cfg(verus_keep_ghost)]
use crate::family::{agrees, is_here};
use crate::given::Ended;
#[cfg(verus_keep_ghost)]
use crate::grouping::{are_rows, ints_of};
use crate::items::{Taken, items};
#[cfg(verus_keep_ghost)]
use crate::items::{all_items, order_if, to_items};
use crate::keyed::{again, all_again};
use crate::lists::present;
use crate::module::{Agg, Aggregate};
use crate::scope::{Here, Scope};
use crate::standing::{Way, in_order};
#[cfg(verus_keep_ghost)]
use crate::standing::{by_place, first, lemma_sorted, lemma_stands, places_of, runs};
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::lines_of;
#[cfg(verus_keep_ghost)]
use crate::terms::{to_value, to_values};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{aggregate_of, ordering_of, predicate_of};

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
            crate::standing::below(ints_of(found@), of@.len() as int),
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
        are_rows(rows@, table@.len() as int),
    ensures
        forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> agrees(
            *w,
            to_ints(r),
            match agg(f, aggregate_of(*a)).condition {
                Some(p) => formal_passing(p, lines_of(table@), ints_of(rows@), s.part(1)),
                None => Ok(ints_of(rows@)),
            },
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
    let r = match &a.condition {
        Some(p) => passing(w, p, table, rows, at),
        None => Ok(rows.clone()),
    };
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            to_ints(r),
            match agg(f, aggregate_of(*a)).condition {
                Some(p) => formal_passing(p, lines_of(table@), ints_of(rows@), s.part(1)),
                None => Ok(ints_of(rows@)),
            },
        ) by {
            lemma_agg(f, *a);
            assert(is_here(*w, at, f, s.part(1)));
        }
    }
    r
}

/// The values an aggregate reads of some rows, in its order.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        a.of is Some,
        are_rows(rows@, table@.len() as int),
    ensures
        forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> agrees(
            *w,
            to_values(r),
            match items_of(
                agg(f, aggregate_of(*a)),
                lines_of(table@),
                in_picked_order(f.env, lines_of(table@), ints_of(rows@), s),
                s,
            ) {
                Err(stop) => Err(stop),
                Ok(items) => Ok(
                    item_values(
                        match agg(f, aggregate_of(*a)).order {
                            Some(order) => sorted(items, item_order(order)),
                            None => items,
                        },
                    ),
                ),
            },
        ),
    decreases w.left, *a, 4nat,
)]
fn values_taken(
    w: &Here<'_>,
    a: &Aggregate,
    table: &Vec<Line>,
    rows: &Vec<usize>,
    at: Scope<'_>,
) -> Result<Vec<Value>, Ended> {
    let picks = as_picked(w.env, rows, table.len())?;
    let how = match &a.order {
        Some(order) => ways(w, order)?,
        None => Vec::new(),
    };
    let found = items(w, a, &how, table, &picks, at);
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
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            to_values(r),
            match items_of(
                agg(f, aggregate_of(*a)),
                lines_of(table@),
                in_picked_order(f.env, lines_of(table@), ints_of(rows@), s),
                s,
            ) {
                Err(stop) => Err(stop),
                Ok(items) => Ok(
                    item_values(
                        match agg(f, aggregate_of(*a)).order {
                            Some(order) => sorted(items, item_order(order)),
                            None => items,
                        },
                    ),
                ),
            },
        ) by {
            lemma_agg(f, *a);
            assert(in_picked_order(f.env, lines_of(table@), ints_of(rows@), s) == ints_of(picks@))
                by {
                assert(picked(f.env, s.site, table@.len()).filter(
                    |i: int| ints_of(rows@).contains(i)) == ints_of(picks@));
            }
            assert(agrees(
                *w,
                given,
                items_of(agg(f, aggregate_of(*a)), lines_of(table@), ints_of(picks@), s),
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
        are_rows(rows@, table@.len() as int),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_exact(r),
            #[trigger] exact(
                f.env,
                agg(f, aggregate_of(*a)),
                lines_of(table@),
                ints_of(rows@),
                s,
            ),
        ),
    decreases w.left, *a, 5nat,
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
                    Ok(every) => match aggregated(w.env, a, &every) {
                        Err(why) => Err(why),
                        Ok(v) => Ok((v, present(&every).len())),
                    },
                }
            }
        }
    };
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_exact(r),
            #[trigger] exact(
                f.env,
                agg(f, aggregate_of(*a)),
                lines_of(table@),
                ints_of(rows@),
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
        are_rows(rows@, table@.len() as int),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_value(r),
            #[trigger] aggregate(
                f.env,
                agg(f, aggregate_of(*a)),
                lines_of(table@),
                ints_of(rows@),
                s,
            ),
        ),
    decreases w.left, *a, 6nat,
)]
pub(crate) fn over_rows(
    w: &Here<'_>,
    a: &Aggregate,
    table: &Vec<Line>,
    rows: &Vec<usize>,
    at: Scope<'_>,
) -> Result<Value, Ended> {
    let found = read_exactly(w, a, table, rows, at);
    proof_decl! { let ghost given = to_exact(found); }
    let r = match found {
        Err(why) => Err(why),
        Ok((v, many)) => estimated(w.env, a, v, many),
    };
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_value(r),
            #[trigger] aggregate(
                f.env,
                agg(f, aggregate_of(*a)),
                lines_of(table@),
                ints_of(rows@),
                s,
            ),
        ) by {
            lemma_agg(f, *a);
            assert(agrees(
                *w,
                given,
                exact(f.env, agg(f, aggregate_of(*a)), lines_of(table@), ints_of(rows@), s),
            ));
        }
    }
    r
}
