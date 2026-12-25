//! "The engine breaks each tie once": one order of all the different rows of a
//! `sequence`, and each row's turn in it (specs/mir.md, "Sequences").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Site, picked, shuffled};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::sorted;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{By, as_keys, places};
#[cfg(verus_keep_ghost)]
use opentide_semantics::sequence::{self as formal, Entry};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Value as Means, key, keys, numbers};
use opentide_semantics::words::{Dir, Place};

use crate::aggregated::how_many;
#[cfg(verus_keep_ghost)]
use crate::among::{is_among, lemma_all_among};
use crate::entered::{Entered, same_who};
#[cfg(verus_keep_ghost)]
use crate::entered::{all_placed, entries_of, entry_of};
use crate::given::{Ended, Environment, Lacks};
#[cfg(verus_keep_ghost)]
use crate::given::{given_of, lacking, lemma_some_env};
#[cfg(verus_keep_ghost)]
use crate::grouping::ints_of;
use crate::hunt::{Hunt, Met, one_key};
#[cfg(verus_keep_ghost)]
use crate::hunt::{
    all_met, found_of, has_turn, is_met, is_sound, met_of, plain, steps_of, turns_of,
};
use crate::keyed::all_again;
#[cfg(verus_keep_ghost)]
use crate::picks::numbers_of;
use crate::picks::order;
#[cfg(verus_keep_ghost)]
use crate::sorting::{below, first};
use crate::standing::{Way, in_order};
#[cfg(verus_keep_ghost)]
use crate::standing::{by_place, lemma_sorted, lemma_stands, places_of, runs, stands};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{value_of, values_of};

verus! {

/// Some rows by their numbers.
spec fn at_numbers(of: Seq<Entry>, numbers: Seq<int>) -> Seq<Entry> {
    numbers.map_values(|i: int| of[i])
}

/// How two rows stand in an order.
pub open(crate) spec fn entry_order(order: Seq<By>) -> spec_fn(Entry, Entry) -> Order {
    |a: Entry, b: Entry| places(order, a.place, b.place, order.len())
}

/// How two rows stand by their turns.
pub open(crate) spec fn turn_order(broken: Seq<Entry>) -> spec_fn(Entry, Entry) -> Order {
    |a: Entry, b: Entry| numbers(formal::turn(broken, a.who), formal::turn(broken, b.who))
}

/// Whether all have a place of so many values.
pub open(crate) spec fn refs_placed(of: Seq<&Entered>, many: nat) -> bool {
    forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).place@.len() == many
}

} // verus!

/// Whether a row is among some.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < all@.len() && (#[trigger] turns_of(all@)[i]).who == entry_of(*one).who,
)]
fn has_who(all: &Vec<&Entered>, one: &Entered) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] turns_of(all@)[k]).who != entry_of(*one).who,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof! { assert(turns_of(all@)[i as int] == entry_of(*all@[i as int])); }
        if same_who(&all[i].line, &one.line) {
            return true;
        }
        i += 1;
    }
    false
}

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
    ensures
        turns_of(final(out)@) == formal::once_each(before + entries_of(rows@)),
        refs_placed(final(out)@, many),
)]
fn add_different<'a>(out: &mut Vec<&'a Entered>, rows: &'a Vec<Entered>) {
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
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        proof_decl! { let ghost was = turns_of(out@); }
        proof! {
            let some = before + all.take(i + 1);
            assert(some.drop_last() =~= before + all.take(i as int));
            assert(some.last() == entry_of(rows@[i as int]));
        }
        if !has_who(out, &rows[i]) {
            out.push(&rows[i]);
            proof! { assert(turns_of(out@) =~= was.push(entry_of(rows@[i as int]))); }
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
}

/// The different rows, in the one order.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        refs_placed(rows@, ways@.len()),
    ensures
        match r {
            Ok(r) => forall|e: Env, site: Site, order: Seq<By>|
                extends(e, given_of(*g)) && runs(order, ways@) ==> #[trigger] sorted(
                    shuffled(e, site, turns_of(rows@)),
                    entry_order(order),
                ) == turns_of(r@),
            Err(Ended::Lacks(what)) => lacking(*g, what),
            Err(_) => false,
        },
)]
fn in_one_order<'a>(
    g: &Environment,
    ways: &Vec<Way>,
    rows: &Vec<&'a Entered>,
) -> Result<Vec<&'a Entered>, Ended> {
    let picks = order(g, rows.len())?;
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
            extends(e, given_of(*g)) && runs(order, ways@) implies #[trigger] sorted(
                shuffled(e, site, all),
                entry_order(order),
            ) == turns_of(out@) by {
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
                extends(e, given_of(*g)) && runs(order, ways@) ==> #[trigger] sorted(
                    shuffled(
                        e,
                        site,
                        formal::once_each(all_entries(tables@).flatten() + entries_of(until@)),
                    ),
                    entry_order(order),
                ) == turns_of(r@),
            Err(Ended::Lacks(what)) => lacking(*g, what),
            Err(_) => false,
        },
        r matches Ok(r) ==> all_among(r@, tables@, until@),
)]
pub(crate) fn broken<'a>(
    g: &Environment,
    ways: &Vec<Way>,
    tables: &'a Vec<Vec<Entered>>,
    until: &'a Vec<Entered>,
) -> Result<Vec<&'a Entered>, Ended> {
    let mut out: Vec<&'a Entered> = Vec::new();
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
        decreases tables@.len() - i,
    ))]
    while i < tables.len() {
        proof_with! { Ghost(all.take(i as int).flatten()), Ghost(ways@.len()) }
        add_different(&mut out, &tables[i]);
        proof! { lemma_flat_more(all, i as int); }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    proof_with! { Ghost(all.flatten()), Ghost(ways@.len()) }
    add_different(&mut out, until);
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
    g: Environment,
    ways: Seq<Way>,
    tables: Seq<Vec<Entered>>,
    until: Seq<Entered>,
    r: Seq<&Entered>,
)
    requires
        forall|e: Env, site: Site, order: Seq<By>|
            extends(e, given_of(g)) && runs(order, ways) ==> #[trigger] sorted(
                shuffled(
                    e,
                    site,
                    formal::once_each(all_entries(tables).flatten() + entries_of(until)),
                ),
                entry_order(order),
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
    lemma_all_among(e, site, all, entry_order(order));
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
    assert forall|k: int| 0 <= k < until.len() implies is_among(turns_of(r), entry_of(#[trigger] until[k])) by {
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

/// A row's turn; none if it is not among them.
#[verus_spec(r =>
    ensures
        r matches Some(r) ==> r < broken@.len() && turns_of(broken@)[r as int].who == entry_of(*one).who
            && formal::turn(turns_of(broken@), entry_of(*one).who) == r,
        r is None ==> !is_among(turns_of(broken@), entry_of(*one)),
)]
fn turn(broken: &Vec<&Entered>, one: &Entered) -> Option<usize> {
    let mut n = broken.len();
    proof_decl! { let ghost all = turns_of(broken@); }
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
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rows@.len(),
            out@.len() == i,
            all_placed(rows@, many),
            rows_among(broken@, rows@),
            forall|k: int| 0 <= k < i ==> has_turn(broken@, many, #[trigger] out@[k])
                && *out@[k].of == rows@[k],
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        // Every row is among them, so this never happens.
        let Some(turn) = turn(broken, &rows[i]) else {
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

/// Two times stand as keys the way their numbers do.
proof fn lemma_by_number(a: int, b: int)
    ensures
        stands(
            seq![(Dir::Asc, Place::First)],
            as_keys(seq![Means::Time(a)]),
            as_keys(seq![Means::Time(b)]),
            1,
        ) == numbers(a, b),
{
    reveal_with_fuel(stands, 2);
    reveal_with_fuel(key, 2);
    reveal_with_fuel(keys, 2);
}

} // verus!

/// The rows a state machine reads, in the order it reads them.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_sound(*h),
    ensures
        match r {
            Ok(r) => all_met(*h, r@) && found_of(r@) == sorted(
                formal::once_by_key(steps_of(h.tables@).flatten()),
                turn_order(turns_of(h.broken@)),
            ),
            Err(why) => why == Ended::Lacks(Lacks::Range) || why == Ended::Lacks(Lacks::Module),
        },
)]
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
pub(crate) fn read_once<'a>(h: &Hunt<'a>) -> Result<Vec<Met<'a>>, Ended> {
    let all = once_by_key(h);
    let mut ways: Vec<Way> = Vec::with_capacity(1);
    ways.push((Dir::Asc, Place::First));
    let mut places: Vec<Vec<Value>> = Vec::with_capacity(all.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            places@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] places@[k])@.len() == 1
                && values_of(places@[k]) == seq![Means::Time(all@[k].turn as int)],
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let mut one = Vec::with_capacity(1);
        let Value::Int(turn) = how_many(all[i].turn)? else {
            return Err(Ended::Lacks(Lacks::Range));
        };
        one.push(Value::Time(turn));
        proof! { assert(values_of(one) =~= seq![Means::Time(all@[i as int].turn as int)]); }
        places.push(one);
        i += 1;
    }
    proof! { assert(ways@ =~= seq![(Dir::Asc, Place::First)]); }
    let found = in_order(&ways, &places);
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
        let by = by_place(ways@, places_of(places@));
        let broken = turns_of(h.broken@);
        assert forall|i: int, j: int| 0 <= i < items.len() && 0 <= j < items.len() implies
            turn_order(broken)(items[i], items[j]) == #[trigger] by(i, j) by {
            assert(items[i] == met_of(all@[i]) && items[j] == met_of(all@[j]));
            lemma_by_number(all@[i].turn as int, all@[j].turn as int);
        }
        lemma_sorted(items, turn_order(broken), by, items.len());
        assert(items.take(items.len() as int) =~= items);
        assert forall|j: int| 0 <= j < out@.len() implies #[trigger] found_of(out@)[j] == items[found@[j] as int] by {
            assert(ints_of(found@)[j] == found@[j]);
        }
        assert(found_of(out@) =~= sorted(items, turn_order(broken)));
    }
    Ok(out)
}
