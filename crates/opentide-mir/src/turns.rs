//! "The engine breaks each tie once": one order of all the different rows of a
//! `sequence`, and each row's turn in it (specs/mir.md, "Sequences").

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Site, came_at, picked, shuffled};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{placed, sorted};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{By, places};
#[cfg(verus_keep_ghost)]
use opentide_semantics::sequence::{self as formal, Entry, Who};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Text, numbers};
use opentide_semantics::words::StepTies;

#[cfg(verus_keep_ghost)]
use crate::among::{is_among, lemma_all_among};
use crate::entered::{Entered, same_who};
#[cfg(verus_keep_ghost)]
use crate::entered::{all_placed, entries_of, entry_of};
use crate::given::{Ended, Given, Lacks};
#[cfg(verus_keep_ghost)]
use crate::given::{given_by, lacking, lemma_some_env};
#[cfg(verus_keep_ghost)]
use crate::grouping::ints_of;
use crate::hunt::{Hunt, Met, one_key, stands};
#[cfg(verus_keep_ghost)]
use crate::hunt::{
    all_met, found_of, has_turn, is_met, is_sound, met_of, plain, steps_of, turns_of,
};
use crate::keyed::all_again;
#[cfg(verus_keep_ghost)]
use crate::picks::numbers_of;
use crate::picks::order;
use crate::sorting::{Stands, numbers_in_order, sizes_in_order};
#[cfg(verus_keep_ghost)]
use crate::sorting::{below, by_size, first};
use crate::standing::{Way, in_order};
#[cfg(verus_keep_ghost)]
use crate::standing::{by_place, lemma_places_order, lemma_sorted, lemma_stands, places_of, runs};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::values_of;
use vstd::hash_map::StringHashMap;

verus! {

/// Some rows by their numbers.
spec fn at_numbers(of: Seq<Entry>, numbers: Seq<int>) -> Seq<Entry> {
    numbers.map_values(|i: int| of[i])
}

/// How two rows stand in an order.
pub open(crate) spec fn entry_order(order: Seq<By>) -> spec_fn(Entry, Entry) -> Order {
    |a: Entry, b: Entry| places(order, a.place, b.place, order.len())
}

/// "The engine breaks each tie once": some different rows in the one order,
/// which starts from that of the events.
pub open(crate) spec fn one_order(e: Env, site: Site, of: Seq<Entry>, order: Seq<By>) -> Seq<
    Entry,
> {
    sorted(shuffled(e, site, sorted(of, formal::by_event(e.came))), entry_order(order))
}

/// Of no more than one, the order says nothing.
proof fn lemma_one_sorted<T>(of: Seq<T>, by: spec_fn(T, T) -> Order)
    requires
        of.len() <= 1,
    ensures
        sorted(of, by) == of,
{
    reveal_with_fuel(sorted, 3);
    assert(sorted(of, by) =~= of);
}

/// Whether all have a place of so many values.
pub open(crate) spec fn refs_placed(of: Seq<&Entered>, many: nat) -> bool {
    forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).place@.len() == many
}

} // verus!

/// Adds the rows that are not there yet.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    with
        Ghost(before): Ghost<Seq<Entry>>,
        Ghost(many): Ghost<nat>,
    requires
        turns_of(old(out)@) == formal::once_each(before),
        refs_placed(old(out)@, many),
        all_placed(rows@, many),
        indexes(*old(index), turns_of(old(out)@)),
    ensures
        turns_of(final(out)@) == formal::once_each(before + entries_of(rows@)),
        refs_placed(final(out)@, many),
        indexes(*final(index), turns_of(final(out)@)),
)]
fn add_different<'a>(out: &mut Vec<&'a Entered>, index: &mut Index, rows: &'a Vec<Entered>) {
    let mut i: usize = 0;
    proof_decl! { let ghost all = entries_of(rows@); }
    proof! { assert(before + all.take(0) =~= before); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rows@.len(),
            all == entries_of(rows@),
            all_placed(rows@, many),
            refs_placed(out@, many),
            turns_of(out@) == formal::once_each(before + all.take(i as int)),
            indexes(*index, turns_of(out@)),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        proof_decl! { let ghost was = turns_of(out@); }
        proof! {
            let some = before + all.take(i + 1);
            assert(some.drop_last() =~= before + all.take(i as int));
            assert(some.last() == entry_of(rows@[i as int]));
        }
        if turn(index, out, &rows[i]).is_none() {
            proof_with! { Ghost(was) }
            note(index, &rows[i], out.len());
            out.push(&rows[i]);
            proof! { assert(turns_of(out@) =~= was.push(entry_of(rows@[i as int]))); }
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
}

/// Some rows in the order of the events behind them.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(many): Ghost<nat>,
    requires
        refs_placed(rows@, many),
    ensures
        r@.len() == rows@.len(),
        refs_placed(r@, many),
        turns_of(r@) == sorted(turns_of(rows@), formal::by_event(given_by(*g).came)),
)]
fn by_event<'a>(g: &Given<'_>, rows: &Vec<&'a Entered>) -> Vec<&'a Entered> {
    let mut places: Vec<usize> = Vec::with_capacity(rows.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rows@.len(),
            places@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] places@[k] == came_at(
                given_by(*g).came,
                entry_of(*rows@[k]).tuple.behind,
            ),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        places.push(match g.came {
            Some(came) => came.place(&rows[i].line.behind),
            None => 0,
        });
        i += 1;
    }
    let found = sizes_in_order(&places);
    proof! {
        lemma_by_size(turns_of(rows@), formal::by_event(given_by(*g).came), places@);
        lemma_sorted_len(turns_of(rows@), formal::by_event(given_by(*g).came));
        assert(ints_of(found@).len() == found@.len());
    }
    let mut out: Vec<&'a Entered> = Vec::with_capacity(found.len());
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= found@.len(),
            out@.len() == k,
            found@.len() == rows@.len(),
            below(ints_of(found@), rows@.len() as int),
            forall|j: int| 0 <= j < k ==> #[trigger] out@[j] == rows@[found@[j] as int],
        decreases found@.len() - k,
    ))]
    while k < found.len() {
        proof! { assert(ints_of(found@)[k as int] == found@[k as int]); }
        out.push(rows[found[k]]);
        k += 1;
    }
    proof! {
        let items = turns_of(rows@);
        let by = formal::by_event(given_by(*g).came);
        assert(turns_of(out@) =~= sorted(items, by)) by {
            assert forall|j: int| 0 <= j < out@.len() implies #[trigger] turns_of(out@)[j]
                == items[found@[j] as int] by {
                assert(ints_of(found@)[j] == found@[j]);
            }
        }
        assert forall|j: int| 0 <= j < out@.len() implies (#[trigger] out@[j]).place@.len() == many by {
            assert(ints_of(found@)[j] == found@[j]);
        }
    }
    out
}

/// The different rows, in the one order.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        refs_placed(rows@, ways@.len()),
    ensures
        match r {
            Ok(r) => forall|e: Env, site: Site, order: Seq<By>|
                extends(e, given_by(*g)) && runs(order, ways@) ==> #[trigger] one_order(
                    e,
                    site,
                    turns_of(rows@),
                    order,
                ) == turns_of(r@),
            Err(Ended::Lacks(what)) => lacking(*g, what),
            Err(_) => false,
        },
)]
fn in_one_order<'a>(
    g: &Given<'_>,
    ways: &Vec<Way>,
    rows: &Vec<&'a Entered>,
) -> Result<Vec<&'a Entered>, Ended> {
    let picks = order(g, rows.len())?;
    proof_decl! { let ghost given = turns_of(rows@); }
    proof_with! { Ghost(ways@.len()) }
    let rows = by_event(g, rows);
    let mut places: Vec<Vec<Value>> = Vec::with_capacity(picks.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= picks@.len(),
            picks@.len() == rows@.len(),
            places@.len() == i,
            refs_placed(rows@, ways@.len()),
            forall|k: int| 0 <= k < picks@.len() ==> #[trigger] picks@[k] < rows@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] places@[k])@.len() == ways@.len()
                && values_of(places@[k]) == values_of(rows@[picks@[k] as int].place),
        decreases picks@.len() - i,
    ))]
    while i < picks.len() {
        let own = &rows[picks[i]].place;
        let one = all_again(own);
        proof! { assert(values_of(one).len() == one@.len() && values_of(*own).len() == own@.len()); }
        places.push(one);
        i += 1;
    }
    let found = in_order(ways, &places);
    let mut out: Vec<&'a Entered> = Vec::with_capacity(found.len());
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= found@.len(),
            out@.len() == k,
            picks@.len() == rows@.len(),
            below(ints_of(found@), picks@.len() as int),
            forall|j: int| 0 <= j < picks@.len() ==> #[trigger] picks@[j] < rows@.len(),
            forall|j: int| 0 <= j < k ==> #[trigger] out@[j] == rows@[picks@[found@[j] as int] as int],
        decreases found@.len() - k,
    ))]
    while k < found.len() {
        proof! { assert(ints_of(found@)[k as int] == found@[k as int]); }
        out.push(rows[picks[found[k]]]);
        k += 1;
    }
    proof! {
        let all = turns_of(rows@);
        let items = at_numbers(all, numbers_of(picks@));
        let by = by_place(ways@, places_of(places@));
        assert forall|i: int| 0 <= i < items.len() implies (#[trigger] items[i]).place == places_of(places@)[i] by {
            assert(numbers_of(picks@)[i] == picks@[i]);
            assert(all[picks@[i] as int] == entry_of(*rows@[picks@[i] as int]));
            assert(values_of(places@[i]) == values_of(rows@[picks@[i] as int].place));
        }
        assert forall|e: Env, site: Site, order: Seq<By>|
            extends(e, given_by(*g)) && runs(order, ways@) implies #[trigger] one_order(
                e,
                site,
                given,
                order,
            ) == turns_of(out@) by {
            if g.env.pick is None {
                lemma_one_sorted(given, formal::by_event(e.came));
                lemma_one_sorted(given, formal::by_event(given_by(*g).came));
            }
            assert(sorted(given, formal::by_event(e.came)) == all);
            assert(picked(e, site, rows@.len()) == numbers_of(picks@));
            assert(shuffled(e, site, all) =~= items);
            assert forall|i: int, j: int| 0 <= i < items.len() && 0 <= j < items.len() implies
                entry_order(order)(items[i], items[j]) == #[trigger] by(i, j) by {
                lemma_stands(order, ways@, items[i].place, items[j].place, order.len());
            }
            lemma_sorted(items, entry_order(order), by, items.len());
            assert(items.take(items.len() as int) =~= items);
            assert forall|j: int| 0 <= j < out@.len() implies #[trigger] turns_of(out@)[j] == items[found@[j] as int] by {
                assert(ints_of(found@)[j] == found@[j]);
                assert(numbers_of(picks@)[found@[j] as int] == picks@[found@[j] as int]);
            }
            assert(turns_of(out@) =~= sorted(items, entry_order(order)));
        }
    }
    Ok(out)
}

/// All the different rows of the steps and of `until`, in the one order.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < tables@.len() ==> all_placed((#[trigger] tables@[i])@, ways@.len()),
        all_placed(until@, ways@.len()),
    ensures
        match r {
            Ok(r) => forall|e: Env, site: Site, order: Seq<By>|
                extends(e, given_by(*g)) && runs(order, ways@) ==> #[trigger] one_order(
                    e,
                    site,
                    formal::once_each(all_entries(tables@).flatten() + entries_of(until@)),
                    order,
                ) == turns_of(r@),
            Err(Ended::Lacks(what)) => lacking(*g, what),
            Err(_) => false,
        },
        r matches Ok(r) ==> all_among(r@, tables@, until@),
)]
pub(crate) fn broken<'a>(
    g: &Given<'_>,
    ways: &Vec<Way>,
    tables: &'a Vec<Vec<Entered>>,
    until: &'a Vec<Entered>,
) -> Result<Vec<&'a Entered>, Ended> {
    let mut out: Vec<&'a Entered> = Vec::new();
    let mut index = no_index();
    let mut i: usize = 0;
    proof_decl! { let ghost all = all_entries(tables@); }
    proof! {
        assert(all.take(0).len() == 0);
        assert(turns_of(out@) =~= formal::once_each(all.take(0).flatten()));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tables@.len(),
            all == all_entries(tables@),
            forall|i: int| 0 <= i < tables@.len() ==> all_placed((#[trigger] tables@[i])@, ways@.len()),
            refs_placed(out@, ways@.len()),
            turns_of(out@) == formal::once_each(all.take(i as int).flatten()),
            indexes(index, turns_of(out@)),
        decreases tables@.len() - i,
    ))]
    while i < tables.len() {
        proof_with! { Ghost(all.take(i as int).flatten()), Ghost(ways@.len()) }
        add_different(&mut out, &mut index, &tables[i]);
        proof! { lemma_flat_more(all, i as int); }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    proof_with! { Ghost(all.flatten()), Ghost(ways@.len()) }
    add_different(&mut out, &mut index, until);
    let r = in_one_order(g, ways, &out);
    proof! {
        if let Ok(ref r) = r {
            lemma_among(*g, ways@, tables@, until@, r@);
        }
    }
    r
}

verus! {

/// Whether every row of the steps and of `until` has its turn.
pub open(crate) spec fn all_among(
    broken: Seq<&Entered>,
    tables: Seq<Vec<Entered>>,
    until: Seq<Entered>,
) -> bool {
    &&& forall|i: int| 0 <= i < tables.len() ==> rows_among(broken, (#[trigger] tables[i])@)
    &&& rows_among(broken, until)
}

/// Whether each of these rows has its turn.
pub open(crate) spec fn rows_among(broken: Seq<&Entered>, rows: Seq<Entered>) -> bool {
    forall|k: int| 0 <= k < rows.len() ==> is_among(turns_of(broken), entry_of(#[trigger] rows[k]))
}

/// The one order of all rows has each of them.
#[verifier::spinoff_prover]
proof fn lemma_among(
    g: Given,
    ways: Seq<Way>,
    tables: Seq<Vec<Entered>>,
    until: Seq<Entered>,
    r: Seq<&Entered>,
)
    requires
        forall|e: Env, site: Site, order: Seq<By>|
            extends(e, given_by(g)) && runs(order, ways) ==> #[trigger] one_order(
                e,
                site,
                formal::once_each(all_entries(tables).flatten() + entries_of(until)),
                order,
            ) == turns_of(r),
    ensures
        all_among(r, tables, until),
{
    let steps = all_entries(tables);
    let all = steps.flatten() + entries_of(until);
    let e = lemma_some_env(g);
    let site: Site = arbitrary();
    let order = Seq::new(
        ways.len(),
        |i: int| By { term: arbitrary(), dir: ways[i].0, missing: ways[i].1 },
    );
    assert(runs(order, ways));
    lemma_all_among(e, site, all, formal::by_event(e.came), entry_order(order));
    assert(one_order(e, site, formal::once_each(all), order) == turns_of(r));
    assert forall|i: int| 0 <= i < tables.len() implies rows_among(r, (#[trigger] tables[i])@) by {
        assert forall|k: int| 0 <= k < tables[i]@.len() implies is_among(
            turns_of(r),
            entry_of(#[trigger] tables[i]@[k]),
        ) by {
            assert(steps[i] == entries_of(tables[i]@));
            assert(steps[i][k] == entry_of(tables[i]@[k]));
            let n = lemma_in_flat(steps, i, k);
            assert(all[n] == steps[i][k]);
        }
    }
    assert forall|k: int| 0 <= k < until.len() implies is_among(
        turns_of(r),
        entry_of(#[trigger] until[k]),
    ) by {
        assert(all[steps.flatten().len() + k] == entries_of(until)[k]);
    }
}

/// Where an item of one of some lists stands in all of them.
proof fn lemma_in_flat<T>(of: Seq<Seq<T>>, i: int, k: int) -> (n: int)
    requires
        0 <= i < of.len(),
        0 <= k < of[i].len(),
    ensures
        0 <= n < of.flatten().len(),
        of.flatten()[n] == of[i][k],
    decreases of.len(),
{
    let last = of.len() - 1;
    lemma_flat_more(of, last);
    assert(of.take(last + 1) =~= of);
    if i == last {
        of.take(last).flatten().len() + k
    } else {
        assert(of.take(last)[i] == of[i]);
        lemma_in_flat(of.take(last), i, k)
    }
}

/// The rows of each step.
pub open(crate) spec fn all_entries(of: Seq<Vec<Entered>>) -> Seq<Seq<Entry>> {
    of.map_values(|rows: Vec<Entered>| entries_of(rows@))
}

/// One table more puts its rows behind.
proof fn lemma_flat_more<T>(of: Seq<Seq<T>>, i: int)
    requires
        0 <= i < of.len(),
    ensures
        of.take(i + 1).flatten() == of.take(i).flatten() + of[i],
{
    assert(of.take(i + 1) =~= of.take(i).push(of[i]));
    of.take(i).lemma_flatten_push(of[i]);
}

} // verus!

/// Where the rows that have one event behind them stand, by its identity.
/// Without this each row is looked for among all the others, which takes the
/// square of their number.
#[verus_verify]
struct Index {
    /// The last row of each.
    at: StringHashMap<usize>,
    /// Whether every row with events behind it is in `at`; when not, it is
    /// empty and the rows are gone through.
    whole: bool,
}

verus! {

/// The row that one event stands behind.
spec fn of_event(id: Text) -> Who {
    Who::Events(Set::<Text>::empty().insert(id))
}

/// Two events give two rows.
proof fn lemma_of_event(a: Text, b: Text)
    ensures
        of_event(a) == of_event(b) <==> a == b,
        !(of_event(a) is Values),
{
    if of_event(a) == of_event(b) {
        assert(Set::<Text>::empty().insert(a).contains(a));
        assert(Set::<Text>::empty().insert(b).contains(a));
    }
}

/// Whether an index is of these rows.
spec fn indexes(x: Index, rows: Seq<Entry>) -> bool {
    &&& x.at.well_formed()
    &&& !x.whole ==> x.at@ == Map::<Text, usize>::empty()
    &&& forall|id: Text| #[trigger]
        x.at@.contains_key(id) ==> x.at@[id] < rows.len() && rows[x.at@[id] as int].who == of_event(
            id,
        ) && formal::turn(rows, of_event(id)) == x.at@[id]
    &&& x.whole ==> forall|k: int, id: Text|
        0 <= k < rows.len() && (#[trigger] rows[k]).who == #[trigger] of_event(id)
            ==> x.at@.contains_key(id)
}

} // verus!

/// The index of no rows.
#[verus_spec(r =>
    ensures
        indexes(r, Seq::empty()),
)]
fn no_index() -> Index {
    Index {
        at: StringHashMap::new(),
        whole: true,
    }
}

/// Adds the row that comes behind those of an index.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    with
        Ghost(rows): Ghost<Seq<Entry>>,
    requires
        indexes(*old(index), rows),
        n == rows.len(),
    ensures
        indexes(*final(index), rows.push(entry_of(*one))),
)]
fn note(index: &mut Index, one: &Entered, n: usize) {
    proof_decl! {
        let ghost now = rows.push(entry_of(*one));
        let ghost own = entry_of(*one).who;
    }
    proof! {
        assert(now.drop_last() =~= rows);
        assert(now.last() == entry_of(*one));
        assert forall|a: Text, b: Text| #[trigger] of_event(a) == #[trigger] of_event(b) implies a
            == b by { lemma_of_event(a, b); }
    }
    if let Some(id) = one.line.behind.only() {
        proof! {
            assert(Set::<Text>::empty().insert(id@).contains(id@));
            assert(own == of_event(id@));
        }
        if index.whole {
            index.at.insert(id.clone(), n);
            proof! {
                assert forall|i: Text| #[trigger] index.at@.contains_key(i) implies index.at@[i]
                    < now.len() && now[index.at@[i] as int].who == of_event(i) && formal::turn(
                    now,
                    of_event(i),
                ) == index.at@[i] by {
                    if i != id@ {
                        lemma_of_event(i, id@);
                    }
                }
                assert forall|k: int, i: Text|
                    0 <= k < now.len() && (#[trigger] now[k]).who == #[trigger] of_event(i)
                        implies index.at@.contains_key(i) by {
                    if k < rows.len() {
                        assert(now[k] == rows[k]);
                    }
                }
            }
        }
    } else if one.line.behind.is_empty() {
        proof! {
            assert(own is Values);
            assert forall|i: Text| #[trigger] of_event(i) != own by { lemma_of_event(i, i); }
            assert forall|i: Text| #[trigger] index.at@.contains_key(i) implies index.at@[i]
                < now.len() && now[index.at@[i] as int].who == of_event(i) && formal::turn(
                now,
                of_event(i),
            ) == index.at@[i] by {}
            assert(index.whole ==> forall|k: int, i: Text|
                0 <= k < now.len() && (#[trigger] now[k]).who == #[trigger] of_event(i)
                    ==> index.at@.contains_key(i)) by {
                assert forall|k: int, i: Text|
                    index.whole && 0 <= k < now.len() && (#[trigger] now[k]).who
                        == #[trigger] of_event(i) implies index.at@.contains_key(i) by {
                    assert(now[k] == rows[k]);
                }
            }
        }
    } else {
        index.at = StringHashMap::new();
        index.whole = false;
    }
}

/// A row's turn; none if it is not among them.
#[verus_spec(r =>
    requires
        indexes(*index, turns_of(broken@)),
    ensures
        r matches Some(r) ==> r < broken@.len() && turns_of(broken@)[r as int].who == entry_of(*one).who
            && formal::turn(turns_of(broken@), entry_of(*one).who) == r,
        r is None ==> !is_among(turns_of(broken@), entry_of(*one)),
)]
fn turn(index: &Index, broken: &Vec<&Entered>, one: &Entered) -> Option<usize> {
    proof_decl! { let ghost all = turns_of(broken@); }
    if index.whole {
        if let Some(id) = one.line.behind.only() {
            proof! {
                assert(Set::<Text>::empty().insert(id@).contains(id@));
                assert(entry_of(*one).who == of_event(id@));
            }
            return match index.at.get(id.as_str()) {
                Some(found) => Some(*found),
                None => {
                    proof! {
                        assert forall|k: int| 0 <= k < all.len() implies (#[trigger] all[k]).who
                            != entry_of(*one).who by {
                            if all[k].who == of_event(id@) {
                                assert(index.at@.contains_key(id@));
                            }
                        }
                    }
                    None
                }
            };
        }
    }
    let mut n = broken.len();
    proof! { assert(all.take(n as int) =~= all); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= broken@.len(),
            all == turns_of(broken@),
            formal::turn(all.take(n as int), entry_of(*one).who) == formal::turn(all, entry_of(*one).who),
            forall|k: int| n <= k < all.len() ==> (#[trigger] all[k]).who != entry_of(*one).who,
        decreases n,
    ))]
    while n > 0 {
        proof! {
            assert(all.take(n as int).last() == entry_of(*broken@[n - 1]));
            assert(all.take(n as int).drop_last() =~= all.take(n - 1));
        }
        if same_who(&broken[n - 1].line, &one.line) {
            return Some(n - 1);
        }
        n -= 1;
    }
    None
}

/// The index of some rows.
#[verus_spec(r =>
    ensures
        indexes(r, turns_of(broken@)),
)]
fn index_of(broken: &Vec<&Entered>) -> Index {
    let mut index = no_index();
    let mut k: usize = 0;
    proof_decl! { let ghost all = turns_of(broken@); }
    proof! { assert(all.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= broken@.len(),
            all == turns_of(broken@),
            indexes(index, all.take(k as int)),
        decreases broken@.len() - k,
    ))]
    while k < broken.len() {
        proof! { assert(all.take(k + 1) =~= all.take(k as int).push(entry_of(*broken@[k as int]))); }
        proof_with! { Ghost(all.take(k as int)) }
        note(&mut index, broken[k], k);
        k += 1;
    }
    proof! { assert(all.take(k as int) =~= all); }
    index
}

/// Rows with their turns.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(many): Ghost<nat>,
    requires
        all_placed(rows@, many),
        rows_among(broken@, rows@),
    ensures
        match r {
            Ok(r) => found_of(r@) == entries_of(rows@) && forall|i: int|
                0 <= i < r@.len() ==> has_turn(broken@, many, #[trigger] r@[i]),
            Err(_) => false,
        },
)]
pub(crate) fn with_turns<'a>(
    broken: &Vec<&'a Entered>,
    rows: &'a Vec<Entered>,
) -> Result<Vec<Met<'a>>, Ended> {
    let mut out: Vec<Met<'a>> = Vec::with_capacity(rows.len());
    let index = index_of(broken);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rows@.len(),
            out@.len() == i,
            indexes(index, turns_of(broken@)),
            all_placed(rows@, many),
            rows_among(broken@, rows@),
            forall|k: int| 0 <= k < i ==> has_turn(broken@, many, #[trigger] out@[k])
                && *out@[k].of == rows@[k],
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        // Every row is among them, so this never happens.
        let Some(turn) = turn(&index, broken, &rows[i]) else {
            return Err(Ended::Lacks(Lacks::Module));
        };
        out.push(Met { of: &rows[i], turn });
        i += 1;
    }
    proof! { assert(found_of(out@) =~= entries_of(rows@)); }
    Ok(out)
}

/// The rows a state machine reads: each once under each of its keys.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_sound(*h),
    ensures
        found_of(r@) == formal::once_by_key(steps_of(h.tables@).flatten()),
        all_met(*h, r@),
)]
fn once_by_key<'a>(h: &Hunt<'a>) -> Vec<Met<'a>> {
    let mut out: Vec<Met<'a>> = Vec::new();
    let mut i: usize = 0;
    proof_decl! { let ghost all = steps_of(h.tables@); }
    proof! {
        assert(all.take(0).len() == 0);
        assert(found_of(out@) =~= formal::once_by_key(all.take(0).flatten()));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= h.tables@.len(),
            is_sound(*h),
            all == steps_of(h.tables@),
            all_met(*h, out@),
            found_of(out@) == formal::once_by_key(all.take(i as int).flatten()),
        decreases h.tables@.len() - i,
    ))]
    while i < h.tables.len() {
        proof_with! { Ghost(all.take(i as int).flatten()) }
        add_by_key(h, &mut out, &h.tables[i]);
        proof! { lemma_flat_more(all, i as int); }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}

/// Adds the rows that are not there yet under their key.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    with
        Ghost(before): Ghost<Seq<Entry>>,
    requires
        found_of(old(out)@) == formal::once_by_key(before),
        all_met(*h, old(out)@),
        all_met(*h, rows@),
    ensures
        found_of(final(out)@) == formal::once_by_key(before + found_of(rows@)),
        all_met(*h, final(out)@),
)]
fn add_by_key<'a>(h: &Hunt<'a>, out: &mut Vec<Met<'a>>, rows: &Vec<Met<'a>>) {
    let mut i: usize = 0;
    proof_decl! { let ghost all = found_of(rows@); }
    proof! { assert(before + all.take(0) =~= before); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rows@.len(),
            all == found_of(rows@),
            all_met(*h, out@),
            all_met(*h, rows@),
            found_of(out@) == formal::once_by_key(before + all.take(i as int)),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let one = rows[i];
        proof_decl! { let ghost was = found_of(out@); }
        proof! {
            let some = before + all.take(i + 1);
            assert(some.drop_last() =~= before + all.take(i as int));
            assert(some.last() == met_of(one));
        }
        if !has_met(h, out, one) {
            out.push(one);
            proof! { assert(found_of(out@) =~= was.push(met_of(one))); }
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
}

/// Whether a row is among some under its key.
#[verus_spec(r =>
    requires
        all_met(*h, all@),
        is_met(*h, one),
    ensures
        r == exists|i: int|
            0 <= i < all@.len() && (#[trigger] found_of(all@)[i]).who == met_of(one).who
                && found_of(all@)[i].key == met_of(one).key,
)]
fn has_met(h: &Hunt<'_>, all: &Vec<Met<'_>>, one: Met<'_>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all_met(*h, all@),
            is_met(*h, one),
            forall|k: int| 0 <= k < i ==> !((#[trigger] found_of(all@)[k]).who == met_of(one).who
                && found_of(all@)[k].key == met_of(one).key),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof! { assert(found_of(all@)[i as int] == met_of(all@[i as int])); }
        if all[i].turn == one.turn && one_key(h, all[i], one) {
            return true;
        }
        i += 1;
    }
    false
}

verus! {

/// Items in order are as many.
proof fn lemma_sorted_len<T>(items: Seq<T>, by: spec_fn(T, T) -> Order)
    ensures
        sorted(items, by).len() == items.len(),
    decreases items.len(),
{
    if items.len() > 0 {
        lemma_sorted_len(items.drop_last(), by);
        lemma_placed_len(sorted(items.drop_last(), by), items.last(), by);
    }
}

/// One put in its place makes one more.
proof fn lemma_placed_len<T>(items: Seq<T>, x: T, by: spec_fn(T, T) -> Order)
    ensures
        placed(items, x, by).len() == items.len() + 1,
    decreases items.len(),
{
    if items.len() > 0 && by(items.last(), x) is After {
        lemma_placed_len(items.drop_last(), x, by);
    }
}

/// Items that stand as some numbers do are in their order.
proof fn lemma_by_size<T>(items: Seq<T>, by: spec_fn(T, T) -> Order, sizes: Seq<usize>)
    requires
        sizes.len() == items.len(),
        forall|i: int, j: int|
            0 <= i < items.len() && 0 <= j < items.len() ==> #[trigger] by(items[i], items[j])
                == numbers(sizes[i] as int, sizes[j] as int),
    ensures
        sorted(items, by) == sorted(first(items.len()), by_size(sizes)).map_values(
            |i: int| items[i],
        ),
{
    assert forall|i: int, j: int| 0 <= i < items.len() && 0 <= j < items.len() implies by(
        items[i],
        items[j],
    ) == #[trigger] by_size(sizes)(i, j) by {}
    lemma_sorted(items, by, by_size(sizes), items.len());
    assert(items.take(items.len() as int) =~= items);
}

} // verus!

verus! {

/// The rows that a state machine reads.
struct Reading<'a, 'h> {
    /// The search.
    h: &'h Hunt<'a>,
    /// The rows.
    rows: &'h Vec<Met<'a>>,
}

impl Stands for Reading<'_, '_> {
    closed spec fn by(&self) -> spec_fn(int, int) -> Order {
        |i: int, j: int|
            formal::in_turn(plain(*self.h))(found_of(self.rows@)[i], found_of(self.rows@)[j])
    }

    closed spec fn many(&self) -> nat {
        self.rows@.len()
    }

    closed spec fn whole(&self) -> bool {
        all_met(*self.h, self.rows@)
    }

    proof fn lemma_order(&self, i: int, j: int, k: int) {
        let (order, ways) = (plain(*self.h).seq.order, self.h.ways@);
        let all = found_of(self.rows@);
        let (a, b, c) = (all[i].place, all[j].place, all[k].place);
        assert(runs(order, ways));
        lemma_stands(order, ways, a, b, order.len());
        lemma_stands(order, ways, b, c, order.len());
        lemma_stands(order, ways, a, c, order.len());
        lemma_stands(order, ways, b, a, order.len());
        lemma_places_order(ways, a, b, c, ways.len());
    }

    fn stands(&self, i: usize, j: usize) -> Ordering {
        stands(self.h, StepTies::Pick, self.rows[i], self.rows[j])
    }
}

} // verus!

/// The rows a state machine reads, in the order it reads them.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_sound(*h),
    ensures
        all_met(*h, r@),
        found_of(r@) == sorted(
            formal::once_by_key(steps_of(h.tables@).flatten()),
            formal::in_turn(plain(*h)),
        ),
)]
pub(crate) fn read_once<'a>(h: &Hunt<'a>) -> Vec<Met<'a>> {
    let all = once_by_key(h);
    let reading = Reading { h, rows: &all };
    let found = numbers_in_order(&reading, all.len());
    let mut out: Vec<Met<'a>> = Vec::with_capacity(found.len());
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= found@.len(),
            out@.len() == k,
            below(ints_of(found@), all@.len() as int),
            all_met(*h, all@),
            all_met(*h, out@),
            forall|j: int| 0 <= j < k ==> #[trigger] out@[j] == all@[found@[j] as int],
        decreases found@.len() - k,
    ))]
    while k < found.len() {
        proof! { assert(ints_of(found@)[k as int] == found@[k as int]); }
        out.push(all[found[k]]);
        k += 1;
    }
    proof! {
        let items = found_of(all@);
        let by = formal::in_turn(plain(*h));
        lemma_sorted(items, by, reading.by(), items.len());
        assert(items.take(items.len() as int) =~= items);
        assert forall|j: int| 0 <= j < out@.len() implies #[trigger] found_of(out@)[j] == items[found@[j] as int] by {
            assert(ints_of(found@)[j] == found@[j]);
        }
        assert(found_of(out@) =~= sorted(items, by));
    }
    out
}

/// The rows of a step in the order in which the engine reads its copies of one.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(broken): Ghost<Seq<&Entered>>,
        Ghost(many): Ghost<nat>,
    requires
        forall|i: int| 0 <= i < rows@.len() ==> has_turn(broken, many, #[trigger] rows@[i]),
    ensures
        match r {
            Ok(r) => (forall|i: int| 0 <= i < r@.len() ==> has_turn(broken, many, #[trigger] r@[i]))
                && forall|e: Env, site: Site| extends(e, given_by(*g)) ==> #[trigger] shuffled(
                    e,
                    site,
                    found_of(rows@),
                ) == found_of(r@),
            Err(Ended::Lacks(what)) => lacking(*g, what),
            Err(_) => false,
        },
)]
pub(crate) fn as_picked<'a>(g: &Given<'_>, rows: &Vec<Met<'a>>) -> Result<Vec<Met<'a>>, Ended> {
    let picks = order(g, rows.len())?;
    let mut out: Vec<Met<'a>> = Vec::with_capacity(rows.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= picks@.len(),
            out@.len() == i,
            picks@.len() == rows@.len(),
            forall|k: int| 0 <= k < picks@.len() ==> #[trigger] picks@[k] < rows@.len(),
            forall|k: int| 0 <= k < rows@.len() ==> has_turn(broken, many, #[trigger] rows@[k]),
            forall|k: int| 0 <= k < i ==> #[trigger] out@[k] == rows@[picks@[k] as int],
        decreases picks@.len() - i,
    ))]
    while i < picks.len() {
        out.push(rows[picks[i]]);
        i += 1;
    }
    proof! {
        let all = found_of(rows@);
        assert forall|e: Env, site: Site| extends(e, given_by(*g)) implies #[trigger] shuffled(
            e,
            site,
            all,
        ) == found_of(out@) by {
            assert(picked(e, site, rows@.len()) == numbers_of(picks@));
            assert forall|k: int| 0 <= k < out@.len() implies #[trigger] shuffled(e, site, all)[k]
                == found_of(out@)[k] by {
                assert(numbers_of(picks@)[k] == picks@[k]);
            }
            assert(shuffled(e, site, all) =~= found_of(out@));
        }
    }
    Ok(out)
}
