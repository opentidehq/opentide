//! What a `sequence` finds that reads its rows once and in order, `pick` `pending`: its steps may
//! stand several times, be forbidden or ask something beside the rows before them, a row may have
//! several keys, and `until` may end what waits.
//!
//! What it finds is told key by key: the rows of one key, in the order the engine breaks ties in,
//! go through a machine that keeps at most one unfinished occurrence at each stage ([`gone_through`]).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use crate::told::lemma_each;
#[cfg(verus_keep_ghost)]
use crate::told::sequences::lemma_each_row_is;
#[cfg(verus_keep_ghost)]
use crate::told::windowed::{gathered, values_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Crumb, Env, Run, Scope, Stop, Table, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::sorted;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{By, KeyedBy, Reads, RowKey, as_keys, keys_of, places};
#[cfg(verus_keep_ghost)]
use opentide_semantics::sequence::{
    Entry, Found, Search, SequenceOf, Shared, Slot, Waiting, allowed, at_slot, before, copies,
    cut_off, entries, extends, fed, first_of, fits, has_settled, in_the_way, in_turn,
    none_forbidden, once_by_key, pending, rows_of, sequence, slots, turn, wanted_before, who,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one};
#[cfg(verus_keep_ghost)]
use order::lemma_shuffled_multiset;
#[cfg(verus_keep_ghost)]
use read::{lemma_read_turns, lemma_slot_steps, lemma_wanted};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub(crate) mod order;
#[cfg(verus_keep_ghost)]
mod read;
#[cfg(verus_keep_ghost)]
pub use order::{each_before, lemma_ends, lemma_ranked, ties_broken};
#[cfg(verus_keep_ghost)]
pub use read::{lemma_at_slot, lemma_keyed_entries, lemma_read_in_order, read_of};

verus! {

/// What the terms of a sequence read of a row, wherever they stand.
pub ghost struct Readings {
    /// The key of each step.
    pub keys: Seq<Seq<spec_fn(Record) -> Value>>,
    /// The key of `until`.
    pub until: Seq<spec_fn(Record) -> Value>,
    /// The order, whose first term is the time.
    pub order: Seq<spec_fn(Record) -> Value>,
    /// Whether a row of a step passes what is asked of it beside the rows found so far.
    pub passes: spec_fn(int, Entry, Found) -> bool,
}

/// Whether a sequence is one of those that are spoken of here.
pub open spec fn is_waiting(s: SequenceOf) -> bool {
    &&& s.steps.len() > 0
    &&& s.times.len() == s.steps.len()
    &&& forall|n: int| 0 <= n < s.steps.len() ==> #[trigger] s.times[n] >= 1
    &&& forall|n: int| 0 <= n < s.steps.len() ==> (#[trigger] s.steps[n]).within is None
    &&& exists|n: int| 0 <= n < s.steps.len() && !(#[trigger] s.steps[n]).forbid
    &&& s.in_order
    &&& !s.reuse
    &&& s.pick is Pending
    &&& !(s.ties is Together)
    &&& !(s.missing is Alone)
    &&& !(s.list is Every)
    &&& s.settled ==> !s.steps.last().forbid
    &&& s.order.len() > 0
}

/// Whether some terms read this of a row, wherever they stand.
pub open spec fn read_as(terms: Seq<Reads>, says: Seq<spec_fn(Record) -> Value>) -> bool {
    &&& terms.len() == says.len()
    &&& forall|j: int, at: Scope|
        0 <= j < terms.len() ==> #[trigger] (terms[j])(at) == Ok::<Value, Stop>((says[j])(at.row))
}

/// The slots of a sequence that a row fills, as numbers of its slots.
pub open spec fn wanted_of(s: SequenceOf) -> Seq<int> {
    let slots = slots(s, s.steps.len());
    Seq::new(slots.len(), |i: int| i).filter(|i: int| !slots[i].forbid)
}

/// Whether the terms of a sequence read this, where the rows of other sides are `of`: what is
/// asked of a row beside the rows before it names those by their steps.
pub open spec fn reads(s: SequenceOf, r: Readings, of: Map<Text, Record>) -> bool {
    &&& r.keys.len() == s.steps.len()
    &&& forall|n: int| 0 <= n < s.steps.len() ==> read_as(#[trigger] s.steps[n].by, r.keys[n])
    &&& s.until matches Some((_, by, _)) ==> read_as(by, r.until)
    &&& read_as(s.order.map_values(|b: By| b.term), r.order)
    &&& forall|x: Search, step: int, row: Entry, found: Found|
        x.seq == s && x.slots == slots(s, s.steps.len()) && x.wanted == wanted_of(s) && x.at.of
            == of && 0 <= step < s.steps.len() ==> #[trigger] fits(x, step, row, found) == Ok::<
            bool,
            Stop,
        >((r.passes)(step, row, found))
}

/// A row as the sequence reads it, under one of its keys.
pub open spec fn entry(r: Readings, table: Table, i: int, values: Seq<Value>) -> Entry {
    let t = table[i];
    let order = values_of(r.order, t.row);
    Entry {
        tuple: t,
        nth: i as nat,
        who: who(t),
        key: Shared::Is(as_keys(values)),
        at: one(order[0]),
        place: as_keys(order),
    }
}

/// The keys of a row: each a value for each term.
pub open spec fn keys_at(s: SequenceOf, says: Seq<spec_fn(Record) -> Value>, row: Record) -> Seq<
    RowKey,
> {
    keys_of(KeyedBy { terms: Seq::empty(), missing: s.missing, list: s.list }, values_of(says, row))
}

/// The rows of a table that are read, each once under each of its keys.
pub open spec fn entries_in(
    s: SequenceOf,
    r: Readings,
    table: Table,
    says: Seq<spec_fn(Record) -> Value>,
) -> Seq<Entry> {
    gathered(
        table.len(),
        |i: int| keys_at(s, says, table[i].row).map_values(|k: RowKey| entry(r, table, i, k->0)),
    )
}

/// Whether nothing forbidden is there, of the slots below `n`, where no question stops.
pub open spec fn none_there(x: Search, r: Readings, found: Found, n: nat) -> bool {
    forall|slot: int, i: int|
        #![trigger in_the_way(x, slot, found, x.tables[x.slots[slot].step][i])]
        0 <= slot < n && x.slots[slot].forbid && ({
            let left = wanted_before(x, slot, x.wanted.len());
            let at_an_end = left < 0 || left + 1 >= x.wanted.len();
            if at_an_end {
                found.len() == x.wanted.len()
            } else {
                left + 1 < found.len()
            }
        }) && 0 <= i < x.tables[x.slots[slot].step].len() ==> !(in_the_way(
            x,
            slot,
            found,
            x.tables[x.slots[slot].step][i],
        ) && (r.passes)(x.slots[slot].step, x.tables[x.slots[slot].step][i], found))
}

/// Whether nothing rules out a whole occurrence.
pub open spec fn stands_whole(x: Search, r: Readings, found: Found) -> bool {
    !cut_off(x, found) && none_there(x, r, found, x.slots.len())
}

/// What waits for its next row, for one key: at most one at each stage.
pub type Held = Map<int, Found>;

/// What one row does to what waits for its key, for the stages from `n - 1` down, and what it
/// completes.
pub open spec fn moved(x: Search, r: Readings, held: Held, row: Entry, n: nat) -> (Held, Seq<Found>)
    decreases n,
{
    if n == 0 {
        (held, Seq::empty())
    } else {
        let i = n - 1;
        let found = if i == 0 {
            Some(Seq::empty())
        } else if held.contains_key(i - 1) {
            Some(held[i - 1])
        } else {
            None
        };
        match (at_slot(x, row, i), found) {
            (Some(own), Some(found)) if extends(x, found, own) && (r.passes)(
                x.slots[x.wanted[i]].step,
                own,
                found,
            ) => {
                let grown = found.push(own);
                if n == x.wanted.len() {
                    let (held, more) = moved(x, r, held.remove(i - 1), row, i as nat);
                    (
                        held,
                        if stands_whole(x, r, grown) {
                            seq![grown] + more
                        } else {
                            more
                        },
                    )
                } else {
                    moved(x, r, held.remove(i - 1).insert(i, grown), row, i as nat)
                }
            },
            _ => moved(x, r, held, row, i as nat),
        }
    }
}

/// What waits for a key, and what is complete, after some rows of that key.
pub open spec fn gone_through(x: Search, r: Readings, rows: Seq<Entry>) -> (Held, Seq<Found>)
    decreases rows.len(),
{
    if rows.len() == 0 {
        (Map::empty(), Seq::empty())
    } else {
        let (held, done) = gone_through(x, r, rows.drop_last());
        let (held, more) = moved(x, r, held, rows.last(), x.wanted.len());
        (held, done + more)
    }
}

/// Whether some rows are others in an order of their own: the engine picks the order in which it
/// reads the rows of a step that has one of them several times.
pub open spec fn rearranged(rows: Seq<Entry>, of: Seq<Entry>) -> bool {
    rows.to_multiset() == of.to_multiset()
}

/// What a sequence is computed from, its terms read.
pub open spec fn is_search(x: Search, s: SequenceOf, r: Readings) -> bool {
    &&& x.seq == s
    &&& x.slots == slots(s, s.steps.len())
    &&& x.wanted == wanted_of(s)
    &&& x.tables.len() == s.steps.len()
    &&& forall|n: int|
        0 <= n < s.steps.len() ==> rearranged(
            #[trigger] x.tables[n],
            entries_in(s, r, s.steps[n].table, r.keys[n]),
        )
    &&& x.until == match s.until {
        Some((table, _, _)) => entries_in(s, r, table, r.until),
        None => Seq::empty(),
    }
}

/// All the rows of a search, of its steps and of `until`.
pub open spec fn all_of(x: Search) -> Seq<Entry> {
    x.tables.flatten() + x.until
}

/// The rows the machine reads, in their order: each once under each of its keys.
pub open spec fn read_in_order(x: Search) -> Seq<Entry> {
    sorted(once_by_key(x.tables.flatten()), in_turn(x))
}

/// Those of one key.
pub open spec fn of_key(rows: Seq<Entry>, k: Shared) -> Seq<Entry> {
    rows.filter(|e: Entry| e.key == k)
}

/// Whether the rows of a search stand in one order that keeps `order`: different rows at
/// different places, and one that is before another by `order` before it.
pub open spec fn is_ranked(x: Search) -> bool {
    let all = all_of(x);
    &&& forall|i: int, j: int|
        #![trigger all[i], all[j]]
        0 <= i < all.len() && 0 <= j < all.len() ==> {
            &&& turn(x.broken, all[i].who) == turn(x.broken, all[j].who) ==> all[i].who
                == all[j].who
            &&& places(x.seq.order, all[i].place, all[j].place, x.seq.order.len()) is Before
                ==> turn(x.broken, all[i].who) < turn(x.broken, all[j].who)
        }
}

/// Whether a row that several tables have is the same in each.
pub open spec fn rows_agree(x: Search) -> bool {
    forall|i: int, j: int|
        #![trigger all_of(x)[i], all_of(x)[j]]
        0 <= i < all_of(x).len() && 0 <= j < all_of(x).len() && all_of(x)[i].who == all_of(x)[j].who
            ==> all_of(x)[i].tuple == all_of(x)[j].tuple
}

// ---- what may rule out an occurrence ----
/// Nothing is gathered exactly when no number has anything.
proof fn lemma_gathered_none<T>(n: nat, of: spec_fn(int) -> Seq<T>)
    ensures
        gathered(n, of).len() == 0 <==> forall|g: int| 0 <= g < n ==> (#[trigger] of(g)).len() == 0,
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_gathered_none(m, of);
        assert(gathered(n, of) == gathered(m, of) + of(n - 1));
        if forall|g: int| 0 <= g < n ==> (#[trigger] of(g)).len() == 0 {
            assert forall|g: int| 0 <= g < m implies (#[trigger] of(g)).len() == 0 by {}
            assert(of(n - 1).len() == 0);
        }
        if gathered(n, of).len() == 0 {
            assert forall|g: int| 0 <= g < n implies (#[trigger] of(g)).len() == 0 by {
                if g < m {
                    assert(of(g).len() == 0);
                }
            }
        }
    }
}

/// Whether nothing forbidden is there never stops, and is what `none_there`
/// says.
proof fn lemma_none_forbidden(x: Search, s: SequenceOf, r: Readings, found: Found, n: nat)
    requires
        is_waiting(s),
        reads(s, r, x.at.of),
        is_search(x, s, r),
        n <= x.slots.len(),
    ensures
        none_forbidden(x, found, n) == Ok::<bool, Stop>(none_there(x, r, found, n)),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_none_forbidden(x, s, r, found, m);
        let slot = n - 1;
        lemma_slot_steps(s, s.steps.len());
        let step = x.slots[slot].step;
        assert(0 <= step < s.steps.len());
        let left = wanted_before(x, slot, x.wanted.len());
        let at_an_end = left < 0 || left + 1 >= x.wanted.len();
        let looked = x.slots[slot].forbid && if at_an_end {
            found.len() == x.wanted.len()
        } else {
            left + 1 < found.len()
        };
        let rows = x.tables[step];
        let f = |i: int|
            if !in_the_way(x, slot, found, rows[i]) {
                Ok(Seq::empty())
            } else {
                match fits(x, step, rows[i], found) {
                    Err(stop) => Err(stop),
                    Ok(true) => Ok(seq![i]),
                    Ok(false) => Ok(Seq::empty()),
                }
            };
        let of = |i: int|
            if in_the_way(x, slot, found, rows[i]) && (r.passes)(step, rows[i], found) {
                seq![i]
            } else {
                Seq::<int>::empty()
            };
        assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] f(i) matches Ok(y) && y
            =~= of(i)) by {
            assert(fits(x, step, rows[i], found) == Ok::<bool, Stop>(
                (r.passes)(step, rows[i], found),
            ));
        }
        lemma_each_row_is(rows.len(), f, of);
        lemma_gathered_none(rows.len(), of);
        let clear = forall|i: int|
            #![trigger in_the_way(x, slot, found, x.tables[x.slots[slot].step][i])]
            0 <= i < x.tables[x.slots[slot].step].len() ==> !(in_the_way(
                x,
                slot,
                found,
                x.tables[x.slots[slot].step][i],
            ) && (r.passes)(x.slots[slot].step, x.tables[x.slots[slot].step][i], found));
        assert(clear <==> gathered(rows.len(), of).len() == 0) by {
            if clear {
                assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] of(i)).len() == 0 by {
                    assert(!(in_the_way(x, slot, found, x.tables[x.slots[slot].step][i]) && (
                    r.passes)(x.slots[slot].step, x.tables[x.slots[slot].step][i], found)));
                }
            }
            if gathered(rows.len(), of).len() == 0 {
                assert forall|i: int| 0 <= i < rows.len() implies !(#[trigger] in_the_way(
                    x,
                    slot,
                    found,
                    rows[i],
                ) && (r.passes)(step, rows[i], found)) by {
                    assert(of(i).len() == 0);
                }
            }
        }
        if looked {
            assert(none_forbidden(x, found, n) == if none_there(x, r, found, m) {
                Ok::<bool, Stop>(gathered(rows.len(), of).len() == 0)
            } else {
                Ok::<bool, Stop>(false)
            });
        } else {
            assert(none_forbidden(x, found, n) == Ok::<bool, Stop>(none_there(x, r, found, m)));
        }
        lemma_none_there_step(x, r, found, n);
    }
}

/// What one more slot adds to `none_there`.
proof fn lemma_none_there_step(x: Search, r: Readings, found: Found, n: nat)
    requires
        n > 0,
    ensures
        ({
            let slot = n - 1;
            let left = wanted_before(x, slot, x.wanted.len());
            let at_an_end = left < 0 || left + 1 >= x.wanted.len();
            let looked = x.slots[slot].forbid && if at_an_end {
                found.len() == x.wanted.len()
            } else {
                left + 1 < found.len()
            };
            none_there(x, r, found, n) <==> none_there(x, r, found, (n - 1) as nat) && (looked
                ==> forall|i: int|
                #![trigger in_the_way(x, slot, found, x.tables[x.slots[slot].step][i])]
                0 <= i < x.tables[x.slots[slot].step].len() ==> !(in_the_way(
                    x,
                    slot,
                    found,
                    x.tables[x.slots[slot].step][i],
                ) && (r.passes)(x.slots[slot].step, x.tables[x.slots[slot].step][i], found)))
        }),
{
}

/// The last slot is forbidden as the last step is.
proof fn lemma_last_slot(s: SequenceOf)
    requires
        is_waiting(s),
    ensures
        slots(s, s.steps.len()).len() > 0,
        slots(s, s.steps.len()).last().forbid == s.steps.last().forbid,
{
    let n = s.steps.len();
    let count = if s.steps[n - 1].forbid {
        1
    } else {
        s.times[n - 1]
    };
    let last = Seq::new(count, |k: int| Slot { step: n - 1, forbid: s.steps[n - 1].forbid });
    assert(slots(s, n) == slots(s, (n - 1) as nat) + last);
    assert(s.times[n - 1] >= 1);
    assert(slots(s, n).last() == last[count - 1]);
}

/// Whether an occurrence is allowed never stops.
proof fn lemma_allowed(x: Search, s: SequenceOf, r: Readings, found: Found)
    requires
        is_waiting(s),
        reads(s, r, x.at.of),
        is_search(x, s, r),
    ensures
        allowed(x, found) == Ok::<bool, Stop>(stands_whole(x, r, found)),
{
    lemma_last_slot(s);
    assert(has_settled(x, found));
    lemma_none_forbidden(x, s, r, found, x.slots.len());
}

// ---- the machine, key by key ----
/// What waits for a key is what a map of all keys has for it.
pub open spec fn agrees(waiting: Waiting, k: Shared, held: Held) -> bool {
    &&& forall|i: int| #[trigger] held.contains_key(i) ==> waiting.contains_key((k, i))
    &&& forall|i: int| #[trigger]
        waiting.contains_key((k, i)) ==> held.contains_key(i) && held[i] == waiting[(k, i)]
}

/// Whether the rows found are all of one key.
pub open spec fn one_key(found: Found, k: Shared) -> bool {
    forall|j: int| 0 <= j < found.len() ==> (#[trigger] found[j]).key == k
}

/// Each occurrence that waits has a row for each stage up to its own, all of its
/// key.
pub open spec fn waits_well(waiting: Waiting) -> bool {
    forall|k: Shared, i: int| #[trigger]
        waiting.contains_key((k, i)) ==> i >= 0 && waiting[(k, i)].len() == i + 1 && one_key(
            waiting[(k, i)],
            k,
        )
}

/// Whether what waits for the other keys is as it was.
pub open spec fn others_kept(before: Waiting, after: Waiting, k: Shared) -> bool {
    forall|other: Shared, i: int|
        #![trigger after.contains_key((other, i))]
        #![trigger before.contains_key((other, i))]
        other != k ==> after.contains_key((other, i)) == before.contains_key((other, i)) && (
        before.contains_key((other, i)) ==> after[(other, i)] == before[(other, i)])
}

/// An occurrence that a row completes.
pub open spec fn completed(x: Search, found: Found, row: Entry) -> bool {
    &&& found.len() == x.wanted.len()
    &&& one_key(found, row.key)
    &&& found.last().who == row.who
}

/// The machine reads of a row only which row it is and its key.
proof fn lemma_fed_alike(x: Search, waiting: Waiting, a: Entry, b: Entry, n: nat)
    requires
        a.who == b.who,
        a.key == b.key,
    ensures
        fed(x, waiting, a, n) == fed(x, waiting, b, n),
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        let table = x.tables[x.slots[x.wanted[i]].step];
        lemma_first_alike(table, a, b);
        lemma_fed_alike(x, waiting, a, b, i as nat);
        assert(at_slot(x, a, i) == at_slot(x, b, i));
    }
}

/// So does the choice of a step's row.
proof fn lemma_first_alike(rows: Seq<Entry>, a: Entry, b: Entry)
    requires
        a.who == b.who,
        a.key == b.key,
    ensures
        first_of(rows, a) == first_of(rows, b),
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_first_alike(rows.skip(1), a, b);
    }
}

/// A row changes only what waits for its key, and changes that as `moved` does.
proof fn lemma_fed(
    x: Search,
    s: SequenceOf,
    r: Readings,
    waiting: Waiting,
    row: Entry,
    held: Held,
    n: nat,
)
    requires
        is_waiting(s),
        reads(s, r, x.at.of),
        is_search(x, s, r),
        n <= x.wanted.len(),
        waits_well(waiting),
        agrees(waiting, row.key, held),
    ensures
        fed(x, waiting, row, n) matches Ok((after, more)) && {
            &&& more == moved(x, r, held, row, n).1
            &&& agrees(after, row.key, moved(x, r, held, row, n).0)
            &&& waits_well(after)
            &&& others_kept(waiting, after, row.key)
            &&& forall|j: int| 0 <= j < more.len() ==> completed(x, #[trigger] more[j], row)
        },
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        let from = (row.key, i - 1);
        let found = if i == 0 {
            Some(Seq::<Entry>::empty())
        } else if waiting.contains_key(from) {
            Some(waiting[from])
        } else {
            None
        };
        let kept = if i == 0 {
            Some(Seq::<Entry>::empty())
        } else if held.contains_key(i - 1) {
            Some(held[i - 1])
        } else {
            None
        };
        assert(found == kept);
        lemma_wanted(s);
        let step = x.slots[x.wanted[i]].step;
        assert(0 <= step < s.steps.len());
        lemma_at_slot(x, s, r, row, i);
        match (at_slot(x, row, i), found) {
            (Some(own), Some(found)) if extends(x, found, own) => {
                assert(fits(x, step, own, found) == Ok::<bool, Stop>((r.passes)(step, own, found)));
                if (r.passes)(step, own, found) {
                    let grown = found.push(own);
                    assert(found.len() == i && one_key(found, row.key)) by {
                        if i > 0 {
                            assert(waiting.contains_key((row.key, i - 1)));
                        }
                    }
                    assert(one_key(grown, row.key)) by {
                        assert forall|j: int| 0 <= j < grown.len() implies (#[trigger] grown[j]).key
                            == row.key by {
                            if j < i {
                                assert(grown[j] == found[j]);
                            }
                        }
                    }
                    let less = waiting.remove(from);
                    let less_held = held.remove(i - 1);
                    lemma_removed(waiting, row.key, held, i - 1);
                    if n == x.wanted.len() {
                        lemma_allowed(x, s, r, grown);
                        lemma_fed(x, s, r, less, row, less_held, i as nat);
                        lemma_fed_alike(x, less, own, row, i as nat);
                        let (after, more) = fed(x, less, row, i as nat)->Ok_0;
                        lemma_kept_on(waiting, less, after, row.key, i - 1);
                        let out = if stands_whole(x, r, grown) {
                            seq![grown] + more
                        } else {
                            more
                        };
                        assert(fed(x, waiting, row, n) == Ok::<(Waiting, Seq<Found>), Stop>(
                            (after, out),
                        ));
                        assert(moved(x, r, held, row, n).1 =~= out);
                        assert(moved(x, r, held, row, n).0 == moved(
                            x,
                            r,
                            less_held,
                            row,
                            i as nat,
                        ).0);
                        if stands_whole(x, r, grown) {
                            assert(completed(x, grown, row));
                            let all = seq![grown] + more;
                            assert forall|j: int| 0 <= j < all.len() implies completed(
                                x,
                                #[trigger] all[j],
                                row,
                            ) by {
                                if j > 0 {
                                    assert(all[j] == more[j - 1]);
                                }
                            }
                        }
                    } else {
                        let next = less.insert((row.key, i), grown);
                        lemma_inserted(less, row.key, less_held, i, grown);
                        lemma_fed(x, s, r, next, row, less_held.insert(i, grown), i as nat);
                        lemma_fed_alike(x, next, own, row, i as nat);
                        let (after, more) = fed(x, next, row, i as nat)->Ok_0;
                        lemma_kept_on(waiting, next, after, row.key, i - 1);
                        assert(fed(x, waiting, row, n) == Ok::<(Waiting, Seq<Found>), Stop>(
                            (after, more),
                        )) by {
                            assert(Seq::<Found>::empty() + more =~= more);
                        }
                        assert(moved(x, r, held, row, n) == moved(
                            x,
                            r,
                            less_held.insert(i, grown),
                            row,
                            i as nat,
                        ));
                    }
                } else {
                    lemma_fed(x, s, r, waiting, row, held, i as nat);
                    lemma_fed_alike(x, waiting, own, row, i as nat);
                    assert(fed(x, waiting, row, n) == fed(x, waiting, row, i as nat));
                    assert(moved(x, r, held, row, n) == moved(x, r, held, row, i as nat));
                }
            },
            _ => {
                lemma_fed(x, s, r, waiting, row, held, i as nat);
                assert(fed(x, waiting, row, n) == fed(x, waiting, row, i as nat));
                assert(moved(x, r, held, row, n) == moved(x, r, held, row, i as nat));
            },
        }
    }
}

/// Taking one occurrence out of those that wait.
proof fn lemma_removed(waiting: Waiting, k: Shared, held: Held, i: int)
    requires
        waits_well(waiting),
        agrees(waiting, k, held),
    ensures
        waits_well(waiting.remove((k, i))),
        agrees(waiting.remove((k, i)), k, held.remove(i)),
        others_kept(waiting, waiting.remove((k, i)), k),
{
}

/// Putting one there.
proof fn lemma_inserted(waiting: Waiting, k: Shared, held: Held, i: int, grown: Found)
    requires
        waits_well(waiting),
        agrees(waiting, k, held),
        i >= 0,
        grown.len() == i + 1,
        one_key(grown, k),
    ensures
        waits_well(waiting.insert((k, i), grown)),
        agrees(waiting.insert((k, i), grown), k, held.insert(i, grown)),
        others_kept(waiting, waiting.insert((k, i), grown), k),
{
}

/// What is kept of the other keys, twice over.
proof fn lemma_kept_on(a: Waiting, b: Waiting, c: Waiting, k: Shared, i: int)
    requires
        others_kept(a, b, k) || b == a.remove((k, i)) || exists|j: int, of: Found|
            b == #[trigger] a.remove((k, i)).insert((k, j), of),
        others_kept(b, c, k),
    ensures
        others_kept(a, c, k),
{
    assert(others_kept(a, b, k));
}

// ---- all the rows ----
/// Whether an occurrence has a row for each wanted slot, all of one key.
pub open spec fn whole(x: Search, found: Found) -> bool {
    &&& found.len() == x.wanted.len()
    &&& found.len() > 0
    &&& one_key(found, found[0].key)
}

/// Whether the turns of some rows do not go down.
pub open spec fn turns_go_up(x: Search, rows: Seq<Entry>) -> bool {
    forall|i: int, j: int|
        #![trigger rows[i], rows[j]]
        0 <= i < j < rows.len() ==> turn(x.broken, rows[i].who) <= turn(x.broken, rows[j].who)
}

/// Those of some occurrences that are of one key.
pub open spec fn found_of(found: Seq<Found>, k: Shared) -> Seq<Found> {
    found.filter(|f: Found| f[0].key == k)
}

/// What one more row adds to what is found for a key.
proof fn lemma_one_more(
    x: Search,
    r: Readings,
    front: Seq<Entry>,
    row: Entry,
    done: Seq<Found>,
    more: Seq<Found>,
    k: Shared,
)
    requires
        found_of(done, k) == gone_through(x, r, of_key(front, k)).1,
        more == moved(x, r, gone_through(x, r, of_key(front, row.key)).0, row, x.wanted.len()).1,
        forall|j: int|
            0 <= j < more.len() ==> (#[trigger] more[j]).len() > 0 && more[j][0].key == row.key,
    ensures
        found_of(done + more, k) == gone_through(x, r, of_key(front.push(row), k)).1,
        k != row.key ==> of_key(front.push(row), k) == of_key(front, k),
        k == row.key ==> gone_through(x, r, of_key(front.push(row), k)).0 == moved(
            x,
            r,
            gone_through(x, r, of_key(front, k)).0,
            row,
            x.wanted.len(),
        ).0,
{
    let of_k = |e: Entry| e.key == k;
    let found_k = |f: Found| f[0].key == k;
    front.lemma_filter_push(row, of_k);
    Seq::filter_distributes_over_add(done, more, found_k);
    lemma_filter_same_key(more, row.key, k);
    if k == row.key {
        let one = of_key(front, k);
        let rows = of_key(front.push(row), k);
        assert(rows == one.push(row));
        assert(rows.drop_last() =~= one);
        assert(found_of(done + more, k) =~= gone_through(x, r, rows).1);
    } else {
        assert(of_key(front.push(row), k) == of_key(front, k));
        assert(found_of(done + more, k) =~= found_of(done, k));
    }
}

/// Of occurrences of one key, a key takes all or none.
proof fn lemma_filter_same_key(of: Seq<Found>, own: Shared, k: Shared)
    requires
        forall|j: int| 0 <= j < of.len() ==> (#[trigger] of[j])[0].key == own,
    ensures
        found_of(of, k) == if k == own {
            of
        } else {
            Seq::<Found>::empty()
        },
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let front = of.drop_last();
        assert forall|j: int| 0 <= j < front.len() implies (#[trigger] front[j])[0].key == own by {
            assert(front[j] == of[j]);
        }
        lemma_filter_same_key(front, own, k);
        assert(of.last() == of[of.len() - 1]);
        assert(front.push(of.last()) =~= of);
    }
}

/// The machine of all keys never stops, and has for each key what the machine
/// of that key has.
proof fn lemma_pending(x: Search, s: SequenceOf, r: Readings, rows: Seq<Entry>)
    requires
        is_waiting(s),
        reads(s, r, x.at.of),
        is_search(x, s, r),
    ensures
        pending(x, rows) matches Ok((waiting, done)) && {
            &&& waits_well(waiting)
            &&& forall|k: Shared| #[trigger]
                agrees(waiting, k, gone_through(x, r, of_key(rows, k)).0)
            &&& forall|k: Shared| #[trigger]
                found_of(done, k) == gone_through(x, r, of_key(rows, k)).1
            &&& forall|i: int| 0 <= i < done.len() ==> whole(x, #[trigger] done[i])
        },
    decreases rows.len(),
{
    lemma_wanted(s);
    assert(x.wanted.len() > 0);
    if rows.len() == 0 {
        assert forall|k: Shared| #[trigger]
            agrees(Map::empty(), k, gone_through(x, r, of_key(rows, k)).0) by {
            lemma_of_no_rows(x, r, rows, k);
        }
        assert forall|k: Shared| #[trigger]
            found_of(Seq::empty(), k) == gone_through(x, r, of_key(rows, k)).1 by {
            lemma_of_no_rows(x, r, rows, k);
        }
    } else {
        let (front, row) = (rows.drop_last(), rows.last());
        assert(front.push(row) =~= rows);
        lemma_pending(x, s, r, front);
        let (waiting, done) = pending(x, front)->Ok_0;
        let held = gone_through(x, r, of_key(front, row.key)).0;
        assert(agrees(waiting, row.key, held));
        lemma_fed(x, s, r, waiting, row, held, x.wanted.len());
        let (after, more) = fed(x, waiting, row, x.wanted.len())->Ok_0;
        assert forall|j: int| 0 <= j < more.len() implies whole(x, #[trigger] more[j])
            && more[j][0].key == row.key by {
            assert(completed(x, more[j], row));
            assert(more[j][0].key == row.key);
        }
        assert forall|k: Shared| #[trigger]
            found_of(done + more, k) == gone_through(x, r, of_key(rows, k)).1 by {
            assert(found_of(done, k) == gone_through(x, r, of_key(front, k)).1);
            lemma_one_more(x, r, front, row, done, more, k);
        }
        assert forall|k: Shared| #[trigger]
            agrees(after, k, gone_through(x, r, of_key(rows, k)).0) by {
            assert(found_of(done, k) == gone_through(x, r, of_key(front, k)).1);
            lemma_one_more(x, r, front, row, done, more, k);
            if k != row.key {
                assert(agrees(waiting, k, gone_through(x, r, of_key(front, k)).0));
                lemma_agrees_kept(
                    waiting,
                    after,
                    row.key,
                    k,
                    gone_through(x, r, of_key(front, k)).0,
                );
            }
        }
        let all = done + more;
        assert forall|i: int| 0 <= i < all.len() implies whole(x, #[trigger] all[i]) by {
            if i < done.len() {
                assert(all[i] == done[i]);
            } else {
                assert(all[i] == more[i - done.len()]);
            }
        }
    }
}

/// With no row, nothing waits and nothing is found.
proof fn lemma_of_no_rows(x: Search, r: Readings, rows: Seq<Entry>, k: Shared)
    requires
        rows.len() == 0,
    ensures
        gone_through(x, r, of_key(rows, k)).0 == Map::<int, Found>::empty(),
        gone_through(x, r, of_key(rows, k)).1 == Seq::<Found>::empty(),
        found_of(Seq::empty(), k) == Seq::<Found>::empty(),
{
    reveal(Seq::filter);
    assert(of_key(rows, k).len() == 0);
}

/// What waits for another key is as it was.
proof fn lemma_agrees_kept(before: Waiting, after: Waiting, own: Shared, k: Shared, held: Held)
    requires
        others_kept(before, after, own),
        agrees(before, k, held),
        k != own,
    ensures
        agrees(after, k, held),
{
    assert forall|i: int| #[trigger] held.contains_key(i) implies after.contains_key((k, i)) by {
        assert(before.contains_key((k, i)));
    }
    assert forall|i: int| #[trigger] after.contains_key((k, i)) implies held.contains_key(i)
        && held[i] == after[(k, i)] by {
        assert(before.contains_key((k, i)));
    }
}

/// What is found is in the order of the rows that completed it.
proof fn lemma_pending_turns(x: Search, s: SequenceOf, r: Readings, rows: Seq<Entry>)
    requires
        is_waiting(s),
        reads(s, r, x.at.of),
        is_search(x, s, r),
        turns_go_up(x, rows),
    ensures
        pending(x, rows) matches Ok((_, done)) && {
            &&& forall|i: int|
                0 <= i < done.len() ==> rows.len() > 0 && turn(
                    x.broken,
                    (#[trigger] done[i]).last().who,
                ) <= turn(x.broken, rows.last().who)
            &&& forall|i: int, j: int|
                0 <= i < j < done.len() ==> turn(x.broken, (#[trigger] done[i]).last().who) <= turn(
                    x.broken,
                    (#[trigger] done[j]).last().who,
                )
        },
    decreases rows.len(),
{
    lemma_wanted(s);
    if rows.len() > 0 {
        let (front, row) = (rows.drop_last(), rows.last());
        assert(turns_go_up(x, front)) by {
            assert forall|i: int, j: int| 0 <= i < j < front.len() implies turn(
                x.broken,
                (#[trigger] front[i]).who,
            ) <= turn(x.broken, (#[trigger] front[j]).who) by {
                assert(front[i] == rows[i] && front[j] == rows[j]);
            }
        }
        lemma_pending_turns(x, s, r, front);
        lemma_pending(x, s, r, front);
        let (waiting, done) = pending(x, front)->Ok_0;
        let held = gone_through(x, r, of_key(front, row.key)).0;
        assert(agrees(waiting, row.key, held));
        lemma_fed(x, s, r, waiting, row, held, x.wanted.len());
        let (after, more) = fed(x, waiting, row, x.wanted.len())->Ok_0;
        let all = done + more;
        assert forall|i: int| 0 <= i < done.len() implies turn(
            x.broken,
            (#[trigger] done[i]).last().who,
        ) <= turn(x.broken, row.who) by {
            assert(front.len() > 0);
            assert(front.last() == rows[rows.len() - 2]);
            assert(row == rows[rows.len() - 1]);
        }
        assert forall|i: int| 0 <= i < all.len() implies turn(
            x.broken,
            (#[trigger] all[i]).last().who,
        ) <= turn(x.broken, row.who) by {
            if i < done.len() {
                assert(all[i] == done[i]);
            } else {
                assert(all[i] == more[i - done.len()]);
                assert(completed(x, more[i - done.len()], row));
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < all.len() implies turn(
            x.broken,
            (#[trigger] all[i]).last().who,
        ) <= turn(x.broken, (#[trigger] all[j]).last().who) by {
            if j < done.len() {
                assert(all[i] == done[i] && all[j] == done[j]);
            } else {
                assert(all[j] == more[j - done.len()]);
                assert(completed(x, more[j - done.len()], row));
                assert(turn(x.broken, all[i].last().who) <= turn(x.broken, row.who));
            }
        }
    }
}

// ---- the sequence ----
/// What the definition computes of a waiting sequence, its terms read.
proof fn lemma_search(e: Env, s: SequenceOf, r: Readings, run: Run, at: Scope) -> (res: (
    Search,
    Seq<Seq<Entry>>,
))
    requires
        is_waiting(s),
        reads(s, r, at.of),
    ensures
        ({
            let (x, tables) = res;
            &&& x.at.of == at.of
            &&& is_search(x, s, r)
            &&& tables.len() == x.tables.len()
            &&& forall|n: int|
                0 <= n < tables.len() ==> rearranged(x.tables[n], #[trigger] tables[n])
            &&& x.broken == ties_broken(
                e,
                at.site.at(Crumb::Part(2)),
                x.seq.order,
                tables.flatten() + x.until,
            )
            &&& sequence(e, s, run, at) == match pending(x, read_in_order(x)) {
                Err(stop) => Err::<Table, Stop>(stop),
                Ok((_, found)) => Ok(rows_of(x, found, s.steps.len())),
            }
        }),
{
    let n = s.steps.len();
    let read = |i: int| entries(s, s.steps[i].table, s.steps[i].by, at.part(0).part(i as nat));
    let tables = Seq::new(n, |i: int| entries_in(s, r, s.steps[i].table, r.keys[i]));
    assert forall|i: int| 0 <= i < n implies #[trigger] read(i) == Ok::<Seq<Entry>, Stop>(
        tables[i],
    ) by {
        assert(read_as(s.steps[i].by, r.keys[i]));
        lemma_keyed_entries(
            s,
            r,
            s.steps[i].table,
            s.steps[i].by,
            r.keys[i],
            at.part(0).part(i as nat),
        );
    }
    assert(each(n, read) == Ok::<Seq<Seq<Entry>>, Stop>(tables)) by {
        lemma_each(n, read);
        assert forall|i: int| 0 <= i < n implies (#[trigger] read(i)) is Ok by {}
        let of = each(n, read)->Ok_0;
        assert(of =~= tables) by {
            assert forall|i: int| 0 <= i < n implies #[trigger] of[i] == tables[i] by {
                assert(read(i) == Ok::<Seq<Entry>, Stop>(of[i]));
            }
        }
    }
    let until = match s.until {
        Some((table, _, _)) => entries_in(s, r, table, r.until),
        None => Seq::<Entry>::empty(),
    };
    let read_until = match s.until {
        Some((table, by, _)) => entries(s, table, by, at.part(1)),
        None => Ok(Seq::empty()),
    };
    assert(read_until == Ok::<Seq<Entry>, Stop>(until)) by {
        if let Some((table, by, _)) = s.until {
            lemma_keyed_entries(s, r, table, by, r.until, at.part(1));
        }
    }
    let all_slots = slots(s, n);
    let mixed = copies(e, at.site.at(Crumb::Part(5)), tables);
    let x = Search {
        seq: s,
        slots: all_slots,
        wanted: Seq::new(all_slots.len(), |i: int| i).filter(|i: int| !all_slots[i].forbid),
        tables: mixed,
        until,
        broken: ties_broken(e, at.site.at(Crumb::Part(2)), s.order, tables.flatten() + until),
        run,
        at: at.part(3),
    };
    assert forall|i: int| 0 <= i < tables.len() implies rearranged(
        x.tables[i],
        #[trigger] tables[i],
    ) by {
        lemma_shuffled_multiset(e, at.site.at(Crumb::Part(5)).at(Crumb::Part(i as nat)), tables[i]);
    }
    assert(is_search(x, s, r)) by {
        assert forall|i: int| 0 <= i < n implies rearranged(
            #[trigger] x.tables[i],
            entries_in(s, r, s.steps[i].table, r.keys[i]),
        ) by {
            assert(rearranged(x.tables[i], tables[i]));
        }
    }
    assert(sequence(e, s, run, at) == match pending(x, read_in_order(x)) {
        Err(stop) => Err::<Table, Stop>(stop),
        Ok((_, found)) => Ok(rows_of(x, found, s.steps.len())),
    }) by {
        reveal(sequence);
        broadcast use opentide_semantics::lineage::each_same;

    }
    (x, tables)
}

/// A waiting sequence never stops. What it finds for each key is what the
/// machine of that key finds among the rows of the key, in the order in which
/// they are read.
pub proof fn lemma_waiting_sequence(
    e: Env,
    s: SequenceOf,
    r: Readings,
    run: Run,
    at: Scope,
) -> (res: (Search, Seq<Found>))
    requires
        is_waiting(s),
        reads(s, r, at.of),
    ensures
        ({
            let (x, found) = res;
            &&& is_search(x, s, r)
            &&& x.at.of == at.of
            &&& sequence(e, s, run, at) == Ok::<Table, Stop>(rows_of(x, found, s.steps.len()))
            &&& forall|k: Shared| #[trigger]
                found_of(found, k) == gone_through(x, r, of_key(read_in_order(x), k)).1
            &&& forall|i: int| 0 <= i < found.len() ==> whole(x, #[trigger] found[i])
            &&& rows_agree(x) ==> is_ranked(x)
            &&& is_ranked(x) ==> forall|i: int, j: int|
                0 <= i < j < found.len() ==> turn(x.broken, (#[trigger] found[i]).last().who)
                    <= turn(x.broken, (#[trigger] found[j]).last().who)
        }),
{
    let (x, tables) = lemma_search(e, s, r, run, at);
    let read = read_in_order(x);
    lemma_pending(x, s, r, read);
    let found = pending(x, read)->Ok_0.1;
    if rows_agree(x) {
        lemma_ranked(x, s, r, e, at.site.at(Crumb::Part(2)), tables);
    }
    if is_ranked(x) {
        lemma_read_turns(x);
        assert(turns_go_up(x, read)) by {
            assert forall|i: int, j: int| 0 <= i < j < read.len() implies turn(
                x.broken,
                (#[trigger] read[i]).who,
            ) <= turn(x.broken, (#[trigger] read[j]).who) by {}
        }
        lemma_pending_turns(x, s, r, read);
    }
    (x, found)
}

} // verus!
