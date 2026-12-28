//! What a `sequence` finds that reads its rows once and in order, `pick` `pending`: its steps may
//! stand several times, be forbidden or ask something beside the rows before them, a row may have
//! several keys, and `until` may end what waits.
//!
//! What it finds is told key by key: the rows of one key, in the order the engine breaks ties in,
//! go through a machine that keeps at most one unfinished occurrence at each stage ([`gone_through`]).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Crumb, Env, Run, Scope, Site, Stop, Table, each, each_row, is_order, picked, shuffled,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::sorted;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{
    By, KeyedBy, Reads, RowKey, as_keys, keys_of, place_of, places, read_all, row_keys,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::sequence::{
    Entry, Found, Search, SequenceOf, Shared, Slot, at_slot, by_event, cut_off, extends, fits, in_the_way, in_turn, once_each, before, end_of, stands, Waiting, allowed, copies, fed, has_settled, none_forbidden, pending, rows_of, sequence,
    entries, first_of, lemma_first_of, once_by_key, slots, turn, wanted_before, who,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Key, Order, Record, Text, Value, key, lemma_one_is_settled, lemma_one_is_the_same_key, one,
    turned,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::stood::lemma_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::StepTies;
#[cfg(verus_keep_ghost)]
use super::rows::{chained, lemma_places_order, lemma_sorted_order};
#[cfg(verus_keep_ghost)]
use super::sequences::lemma_each_row_is;
#[cfg(verus_keep_ghost)]
use super::windowed::{gathered, values_of};
#[cfg(verus_keep_ghost)]
use super::{lemma_each, lemma_is_order};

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
pub open spec fn read_as(
    terms: Seq<Reads>,
    says: Seq<spec_fn(Record) -> Value>,
) -> bool {
    &&& terms.len() == says.len()
    &&& forall|j: int, at: Scope|
        0 <= j < terms.len() ==> #[trigger] (terms[j])(at) == Ok::<Value, Stop>((says[j])(at.row))
}

/// The slots of a sequence that a row fills, as numbers of its slots.
pub open spec fn wanted_of(s: SequenceOf) -> Seq<int> {
    let slots = slots(s, s.steps.len());
    Seq::new(slots.len(), |i: int| i).filter(|i: int| !slots[i].forbid)
}

/// Whether the terms of a sequence read this.
pub open spec fn reads(s: SequenceOf, r: Readings) -> bool {
    &&& r.keys.len() == s.steps.len()
    &&& forall|n: int| 0 <= n < s.steps.len() ==> read_as(#[trigger] s.steps[n].by, r.keys[n])
    &&& s.until matches Some((_, by, _)) ==> read_as(by, r.until)
    &&& read_as(s.order.map_values(|b: By| b.term), r.order)
    &&& forall|x: Search, step: int, row: Entry, found: Found|
        x.seq == s && x.slots == slots(s, s.steps.len()) && x.wanted == wanted_of(s) && 0 <= step
            < s.steps.len() ==> #[trigger] fits(x, step, row, found) == Ok::<bool, Stop>(
            (r.passes)(step, row, found),
        )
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

// ---- the rows of a table ----
/// Terms that are read together give what is read of the row.
proof fn lemma_read_as(terms: Seq<Reads>, says: Seq<spec_fn(Record) -> Value>, at: Scope)
    requires
        read_as(terms, says),
    ensures
        read_all(terms, at) == Ok::<Seq<Value>, Stop>(values_of(says, at.row)),
{
    let f = |i: int| (terms[i])(at.part(i as nat));
    lemma_each(terms.len(), f);
    assert forall|i: int| 0 <= i < terms.len() implies #[trigger] f(i) == Ok::<Value, Stop>(
        (says[i])(at.row),
    ) by {
        let here = at.part(i as nat);
        assert((terms[i])(here) == Ok::<Value, Stop>((says[i])(here.row)));
    }
    assert forall|i: int| 0 <= i < terms.len() implies (#[trigger] f(i)) is Ok by {}
    let read = each(terms.len(), f)->Ok_0;
    assert(read =~= values_of(says, at.row)) by {
        assert forall|i: int| 0 <= i < terms.len() implies #[trigger] read[i] == values_of(
            says,
            at.row,
        )[i] by {
            assert(f(i) == Ok::<Value, Stop>(read[i]));
        }
    }
}

/// The rows of a table under their keys, as the machine reads them.
pub proof fn lemma_keyed_entries(
    s: SequenceOf,
    r: Readings,
    table: Table,
    by: Seq<Reads>,
    says: Seq<spec_fn(Record) -> Value>,
    at: Scope,
)
    requires
        is_waiting(s),
        reads(s, r),
        read_as(by, says),
    ensures
        entries(s, table, by, at) == Ok::<Seq<Entry>, Stop>(entries_in(s, r, table, says)),
{
    let of = |i: int|
        keys_at(s, says, table[i].row).map_values(|k: RowKey| entry(r, table, i, k->0));
    let keyed = KeyedBy { terms: by, missing: s.missing, list: s.list };
    let order = s.order.map_values(|b: By| b.term);
    let f = |i: int|
        {
            let t = table[i];
            let here = |n: nat| at.part(n).on(i as nat, t.row);
            match (
                row_keys(keyed, here(0)),
                place_of(s.order, here(1)),
                if s.order.len() > 0 {
                    (s.order[0].term)(here(2))
                } else {
                    Ok(Value::Missing)
                },
            ) {
                (Err(stop), _, _) => Err(stop),
                (_, Err(stop), _) => Err(stop),
                (_, _, Err(stop)) => Err(stop),
                (Ok(keys), Ok(place), Ok(time)) => Ok(
                    keys.map_values(
                        |k: RowKey|
                            Entry {
                                tuple: t,
                                nth: i as nat,
                                who: who(t),
                                key: match k {
                                    Some(values) => Shared::Is(as_keys(values)),
                                    None => Shared::Alone(who(t)),
                                },
                                at: one(time),
                                place,
                            },
                    ),
                ),
            }
        };
    assert forall|i: int| 0 <= i < table.len() implies (#[trigger] f(i) matches Ok(x) && x =~= of(
        i,
    )) by {
        let t = table[i];
        let here = |n: nat| at.part(n).on(i as nat, t.row);
        lemma_read_as(by, says, here(0));
        lemma_read_as(order, r.order, here(1));
        assert(r.order.len() == s.order.len());
        assert((order[0])(here(2)) == Ok::<Value, Stop>((r.order[0])(here(2).row)));
        let keys = keys_at(s, says, t.row);
        assert(row_keys(keyed, here(0)) == Ok::<Seq<RowKey>, Stop>(keys));
        lemma_keys_are_values(s, says, t.row);
    }
    lemma_each_row_is(table.len(), f, of);
    assert(entries(s, table, by, at) == each_row(table.len(), f));
}

/// Where a missing key does not stand alone, every key is one of values.
proof fn lemma_keys_are_values(s: SequenceOf, says: Seq<spec_fn(Record) -> Value>, row: Record)
    requires
        is_waiting(s),
    ensures
        forall|j: int|
            0 <= j < keys_at(s, says, row).len() ==> (#[trigger] keys_at(s, says, row)[j]) is Some,
{
}

// ---- the slots and the rows of a search ----
/// Each slot is of one of the steps, and forbidden as its step is.
proof fn lemma_slot_steps(s: SequenceOf, n: nat)
    requires
        n <= s.steps.len(),
        s.times.len() == s.steps.len(),
    ensures
        forall|i: int|
            0 <= i < slots(s, n).len() ==> 0 <= (#[trigger] slots(s, n)[i]).step < n && slots(
                s,
                n,
            )[i].forbid == s.steps[slots(s, n)[i].step].forbid,
    decreases n,
{
    if n > 0 {
        lemma_slot_steps(s, (n - 1) as nat);
    }
}

/// Some slot is wanted, and each wanted one is a slot that is not forbidden.
proof fn lemma_wanted(s: SequenceOf)
    requires
        is_waiting(s),
    ensures
        wanted_of(s).len() > 0,
        forall|n: int|
            0 <= n < wanted_of(s).len() ==> {
                let slot = #[trigger] wanted_of(s)[n];
                &&& 0 <= slot < slots(s, s.steps.len()).len()
                &&& !slots(s, s.steps.len())[slot].forbid
                &&& 0 <= slots(s, s.steps.len())[slot].step < s.steps.len()
            },
{
    let all = slots(s, s.steps.len());
    let numbers = Seq::new(all.len(), |i: int| i);
    let p = |i: int| !all[i].forbid;
    lemma_slot_steps(s, s.steps.len());
    assert(wanted_of(s) == numbers.filter(p));
    assert forall|n: int| 0 <= n < wanted_of(s).len() implies {
        let slot = #[trigger] wanted_of(s)[n];
        &&& 0 <= slot < all.len()
        &&& !all[slot].forbid
        &&& 0 <= all[slot].step < s.steps.len()
    } by {
        let slot = wanted_of(s)[n];
        numbers.lemma_filter_pred(p, n);
        assert(numbers.filter(p).contains(slot));
        numbers.lemma_filter_contains_rev(p, slot);
        let i = choose|i: int| 0 <= i < numbers.len() && numbers[i] == slot;
        assert(numbers[i] == i);
    }
    let step = choose|n: int| 0 <= n < s.steps.len() && !(#[trigger] s.steps[n]).forbid;
    lemma_slot_of(s, s.steps.len(), step);
    let slot = choose|i: int| 0 <= i < all.len() && (#[trigger] all[i]).step == step;
    assert(numbers[slot] == slot && p(slot));
    numbers.lemma_filter_contains(p, slot);
}

/// A step that stands at least once has a slot.
proof fn lemma_slot_of(s: SequenceOf, n: nat, step: int)
    requires
        is_waiting(s),
        0 <= step < n <= s.steps.len(),
    ensures
        exists|i: int| 0 <= i < slots(s, n).len() && (#[trigger] slots(s, n)[i]).step == step,
    decreases n,
{
    let m = (n - 1) as nat;
    let count = if s.steps[n - 1].forbid {
        1
    } else {
        s.times[n - 1]
    };
    let last = Seq::new(count, |k: int| Slot { step: n - 1, forbid: s.steps[n - 1].forbid });
    assert(slots(s, n) == slots(s, m) + last);
    assert(s.times[n - 1] >= 1);
    if step == n - 1 {
        assert(slots(s, n)[slots(s, m).len() as int].step == step);
    } else {
        lemma_slot_of(s, m, step);
        let i = choose|i: int| 0 <= i < slots(s, m).len() && (#[trigger] slots(s, m)[i]).step == step;
        assert(slots(s, n)[i] == slots(s, m)[i]);
    }
}

/// What is gathered is what some number has.
proof fn lemma_gathered_has<T>(n: nat, of: spec_fn(int) -> Seq<T>, x: T)
    ensures
        gathered(n, of).contains(x) <==> exists|g: int| 0 <= g < n && #[trigger] of(g).contains(x),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_gathered_has(m, of, x);
        let (before, last) = (gathered(m, of), of(n - 1));
        assert(gathered(n, of) == before + last);
        lemma_in_either(before, last, x);
        if gathered(n, of).contains(x) && !last.contains(x) {
            let g = choose|g: int| 0 <= g < m && #[trigger] of(g).contains(x);
            assert(of(g).contains(x));
        }
        if exists|g: int| 0 <= g < n && #[trigger] of(g).contains(x) {
            let g = choose|g: int| 0 <= g < n && #[trigger] of(g).contains(x);
            if g < m {
                assert(of(g).contains(x));
            }
        }
    }
}

/// What two sequences have after each other is what one of them has.
proof fn lemma_in_either<T>(a: Seq<T>, b: Seq<T>, x: T)
    ensures
        (a + b).contains(x) <==> a.contains(x) || b.contains(x),
{
    if a.contains(x) {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
        assert((a + b)[i] == x);
    }
    if b.contains(x) {
        let i = choose|i: int| 0 <= i < b.len() && b[i] == x;
        assert((a + b)[a.len() + i] == x);
    }
}

/// What the tables have together is what one of them has.
proof fn lemma_flatten_has<T>(tables: Seq<Seq<T>>, x: T)
    ensures
        tables.flatten().contains(x) <==> exists|n: int|
            0 <= n < tables.len() && (#[trigger] tables[n]).contains(x),
    decreases tables.len(),
{
    if tables.len() > 0 {
        let rest = tables.drop_first();
        lemma_flatten_has(rest, x);
        assert(tables.flatten() == tables.first() + rest.flatten());
        lemma_in_either(tables.first(), rest.flatten(), x);
        if rest.flatten().contains(x) {
            let n = choose|n: int| 0 <= n < rest.len() && (#[trigger] rest[n]).contains(x);
            assert(tables[n + 1] == rest[n]);
        }
        if exists|n: int| 0 <= n < tables.len() && (#[trigger] tables[n]).contains(x) {
            let n = choose|n: int| 0 <= n < tables.len() && (#[trigger] tables[n]).contains(x);
            if n > 0 {
                assert(rest[n - 1] == tables[n]);
            }
        }
    }
}

/// Rows in an order of their own are the same rows.
proof fn lemma_rearranged_has(rows: Seq<Entry>, of: Seq<Entry>, x: Entry)
    requires
        rearranged(rows, of),
    ensures
        rows.contains(x) <==> of.contains(x),
{
    vstd::seq_lib::to_multiset_contains(rows, x);
    vstd::seq_lib::to_multiset_contains(of, x);
}

/// Whether a row has the time and the place that its values give it.
pub open spec fn read_of(r: Readings, e: Entry) -> bool {
    &&& e.at == one(values_of(r.order, e.tuple.row)[0])
    &&& e.place == as_keys(values_of(r.order, e.tuple.row))
}

/// A row of a table that is read is one that its values make.
proof fn lemma_entry_read(
    s: SequenceOf,
    r: Readings,
    table: Table,
    says: Seq<spec_fn(Record) -> Value>,
    x: Entry,
)
    requires
        entries_in(s, r, table, says).contains(x),
    ensures
        read_of(r, x),
{
    let of = |i: int|
        keys_at(s, says, table[i].row).map_values(|k: RowKey| entry(r, table, i, k->0));
    assert(entries_in(s, r, table, says) == gathered(table.len(), of));
    lemma_gathered_has(table.len(), of, x);
    let i = choose|i: int| 0 <= i < table.len() && #[trigger] of(i).contains(x);
    let k = choose|k: int| 0 <= k < of(i).len() && #[trigger] of(i)[k] == x;
}

/// So is each row of a search.
proof fn lemma_all_read(x: Search, s: SequenceOf, r: Readings, row: Entry)
    requires
        is_search(x, s, r),
        all_of(x).contains(row),
    ensures
        read_of(r, row),
{
    lemma_in_either(x.tables.flatten(), x.until, row);
    if x.tables.flatten().contains(row) {
        lemma_flatten_has(x.tables, row);
        let n = choose|n: int| 0 <= n < x.tables.len() && (#[trigger] x.tables[n]).contains(row);
        let of = entries_in(s, r, s.steps[n].table, r.keys[n]);
        assert(rearranged(x.tables[n], of));
        lemma_rearranged_has(x.tables[n], of, row);
        lemma_entry_read(s, r, s.steps[n].table, r.keys[n], row);
    } else {
        let (table, _, _) = s.until->0;
        lemma_entry_read(s, r, table, r.until, row);
    }
}

/// Rows that are the same row have the same values, time and place.
proof fn lemma_same_row(x: Search, s: SequenceOf, r: Readings, a: Entry, b: Entry)
    requires
        is_search(x, s, r),
        rows_agree(x),
        all_of(x).contains(a),
        all_of(x).contains(b),
        a.who == b.who,
    ensures
        a.tuple == b.tuple,
        a.at == b.at,
        a.place == b.place,
{
    let all = all_of(x);
    let i = choose|i: int| 0 <= i < all.len() && all[i] == a;
    let j = choose|j: int| 0 <= j < all.len() && all[j] == b;
    assert(all[i].who == all[j].who);
    lemma_all_read(x, s, r, a);
    lemma_all_read(x, s, r, b);
}

/// A row that some rows have under its key is the first such of them.
proof fn lemma_first_found(rows: Seq<Entry>, row: Entry, k: int)
    requires
        0 <= k < rows.len(),
        rows[k].who == row.who,
        rows[k].key == row.key,
    ensures
        first_of(rows, row) is Some,
    decreases rows.len(),
{
    if rows[0].who != row.who || rows[0].key != row.key {
        assert(rows.skip(1)[k - 1] == rows[k]);
        lemma_first_found(rows.skip(1), row, k - 1);
    }
}

/// The step of a wanted slot has a row under a key exactly when its table has
/// one, and it is that row.
pub proof fn lemma_at_slot(x: Search, s: SequenceOf, r: Readings, row: Entry, n: int)
    requires
        is_waiting(s),
        is_search(x, s, r),
        0 <= n < x.wanted.len(),
    ensures
        0 <= x.slots[x.wanted[n]].step < x.tables.len(),
        ({
            let table = x.tables[x.slots[x.wanted[n]].step];
            &&& at_slot(x, row, n) is Some <==> exists|k: int|
                0 <= k < table.len() && (#[trigger] table[k]).who == row.who && table[k].key
                    == row.key
            &&& at_slot(x, row, n) matches Some(own) ==> {
                &&& own.who == row.who
                &&& own.key == row.key
                &&& table.contains(own)
                &&& all_of(x).contains(own)
                &&& rows_agree(x) && all_of(x).contains(row) ==> own.tuple == row.tuple && own.at
                    == row.at && own.place == row.place
            }
        }),
{
    lemma_wanted(s);
    let step = x.slots[x.wanted[n]].step;
    let table = x.tables[step];
    lemma_first_of(table, row);
    if exists|k: int|
        0 <= k < table.len() && (#[trigger] table[k]).who == row.who && table[k].key == row.key {
        let k = choose|k: int|
            0 <= k < table.len() && (#[trigger] table[k]).who == row.who && table[k].key == row.key;
        lemma_first_found(table, row, k);
    }
    if let Some(own) = at_slot(x, row, n) {
        assert(table.contains(own));
        lemma_flatten_has(x.tables, own);
        lemma_in_either(x.tables.flatten(), x.until, own);
        if rows_agree(x) && all_of(x).contains(row) {
            lemma_same_row(x, s, r, own, row);
        }
    }
}

// ---- the rows in the order in which they are read ----
/// Sorting rows that differ, by an order, gives the same rows with none after a
/// later one.
proof fn lemma_sorted_apart<T>(items: Seq<T>, by: spec_fn(T, T) -> Order)
    requires
        forall|a: T, b: T| #[trigger] by(b, a) == turned(by(a, b)),
        forall|a: T, b: T, c: T|
            !(#[trigger] by(a, b) is After) && !(#[trigger] by(b, c) is After) ==> !(by(
                a,
                c,
            ) is After),
        items.no_duplicates(),
    ensures
        sorted(items, by).len() == items.len(),
        sorted(items, by).no_duplicates(),
        forall|x: T| #[trigger] sorted(items, by).contains(x) <==> items.contains(x),
        forall|i: int, j: int|
            0 <= i < j < items.len() ==> !(by(
                #[trigger] sorted(items, by)[i],
                #[trigger] sorted(items, by)[j],
            ) is After),
{
    let of = |t: T| items.index_of(t);
    assert forall|i: int| 0 <= i < items.len() implies of(#[trigger] items[i]) == i by {
        assert(items.contains(items[i]));
    }
    assert forall|i: int, j: int| 0 <= i < j < items.len() implies of(#[trigger] items[i]) != of(
        #[trigger] items[j],
    ) by {}
    lemma_sorted_order(items, by, of);
    let out = sorted(items, by);
    assert forall|i: int, j: int| 0 <= i < out.len() && 0 <= j < out.len() && i != j implies out[i]
        != out[j] by {
        if i < j {
            assert(of(out[i]) != of(out[j]));
        } else {
            assert(of(out[j]) != of(out[i]));
        }
    }
    out.unique_seq_to_set();
    items.unique_seq_to_set();
    assert(out.to_set().subset_of(items.to_set())) by {
        assert forall|x: T| #[trigger] out.to_set().contains(x) implies items.to_set().contains(
            x,
        ) by {
            let i = choose|i: int| 0 <= i < out.len() && out[i] == x;
            assert(items.contains(out[i]));
        }
    }
    vstd::set_lib::lemma_subset_equality(out.to_set(), items.to_set());
    assert forall|x: T| #[trigger] out.contains(x) <==> items.contains(x) by {
        assert(out.to_set().contains(x) <==> items.to_set().contains(x));
    }
}

/// How places stand is an order.
proof fn lemma_places_turn(x: Search)
    ensures
        forall|a: Seq<Key>, b: Seq<Key>|
            #[trigger] places(x.seq.order, b, a, x.seq.order.len()) == turned(
                places(x.seq.order, a, b, x.seq.order.len()),
            ),
        forall|a: Seq<Key>, b: Seq<Key>, c: Seq<Key>|
            chained(
                #[trigger] places(x.seq.order, a, b, x.seq.order.len()),
                #[trigger] places(x.seq.order, b, c, x.seq.order.len()),
                places(x.seq.order, a, c, x.seq.order.len()),
            ),
{
    let order = x.seq.order;
    assert forall|a: Seq<Key>, b: Seq<Key>| #[trigger]
        places(order, b, a, order.len()) == turned(places(order, a, b, order.len())) by {
        lemma_places_order(order, a, b, b, order.len());
    }
    assert forall|a: Seq<Key>, b: Seq<Key>, c: Seq<Key>|
        chained(
            #[trigger] places(order, a, b, order.len()),
            #[trigger] places(order, b, c, order.len()),
            places(order, a, c, order.len()),
        ) by {
        lemma_places_order(order, a, b, c, order.len());
    }
}

/// The order in which the rows are read is one a sort can go by.
proof fn lemma_in_turn(x: Search)
    ensures
        forall|a: Entry, b: Entry| #[trigger] in_turn(x)(b, a) == turned(in_turn(x)(a, b)),
        forall|a: Entry, b: Entry, c: Entry|
            !(#[trigger] in_turn(x)(a, b) is After) && !(#[trigger] in_turn(x)(b, c) is After)
                ==> !(in_turn(x)(a, c) is After),
{
    lemma_places_turn(x);
    let (order, n) = (x.seq.order, x.seq.order.len());
    assert forall|a: Entry, b: Entry| #[trigger] in_turn(x)(b, a) == turned(in_turn(x)(a, b)) by {
        assert(places(order, b.place, a.place, n) == turned(places(order, a.place, b.place, n)));
    }
    assert forall|a: Entry, b: Entry, c: Entry|
        !(#[trigger] in_turn(x)(a, b) is After) && !(#[trigger] in_turn(x)(b, c) is After) implies !(
    in_turn(x)(a, c) is After) by {
        assert(chained(
            places(order, a.place, b.place, n),
            places(order, b.place, c.place, n),
            places(order, a.place, c.place, n),
        ));
    }
}

/// What `once_by_key` keeps is of the rows, no two alike.
proof fn lemma_once_from(rows: Seq<Entry>)
    ensures
        forall|i: int|
            0 <= i < once_by_key(rows).len() ==> rows.contains(#[trigger] once_by_key(rows)[i]),
        forall|i: int, j: int|
            0 <= i < j < once_by_key(rows).len() ==> !((#[trigger] once_by_key(rows)[i]).who == (
            #[trigger] once_by_key(rows)[j]).who && once_by_key(rows)[i].key == once_by_key(
                rows,
            )[j].key),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let (front, last) = (rows.drop_last(), rows.last());
        lemma_once_from(front);
        let before = once_by_key(front);
        let out = once_by_key(rows);
        let known = exists|i: int|
            0 <= i < before.len() && (#[trigger] before[i]).who == last.who && before[i].key
                == last.key;
        assert(out == if known {
            before
        } else {
            before.push(last)
        });
        assert forall|i: int| 0 <= i < out.len() implies rows.contains(#[trigger] out[i]) by {
            if i < before.len() {
                assert(front.contains(before[i]));
                let g = choose|g: int| 0 <= g < front.len() && front[g] == before[i];
                assert(rows[g] == out[i]);
            } else {
                assert(rows[rows.len() - 1] == out[i]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < out.len() implies !((#[trigger] out[i]).who == (
        #[trigger] out[j]).who && out[i].key == out[j].key) by {
            if j < before.len() {
                assert(out[i] == before[i] && out[j] == before[j]);
            } else {
                assert(out[i] == before[i] && out[j] == last);
            }
        }
    }
}

/// Each row has one alike that is kept.
proof fn lemma_once_has(rows: Seq<Entry>, g: int)
    requires
        0 <= g < rows.len(),
    ensures
        exists|i: int|
            0 <= i < once_by_key(rows).len() && (#[trigger] once_by_key(rows)[i]).who == rows[g].who
                && once_by_key(rows)[i].key == rows[g].key,
    decreases rows.len(),
{
    let (front, last) = (rows.drop_last(), rows.last());
    let before = once_by_key(front);
    let out = once_by_key(rows);
    let known = exists|i: int|
        0 <= i < before.len() && (#[trigger] before[i]).who == last.who && before[i].key
            == last.key;
    assert(out == if known {
        before
    } else {
        before.push(last)
    });
    if g < front.len() {
        assert(front[g] == rows[g]);
        lemma_once_has(front, g);
        let i = choose|i: int|
            0 <= i < before.len() && (#[trigger] before[i]).who == front[g].who && before[i].key
                == front[g].key;
        assert(out[i] == before[i]);
    } else if known {
        let i = choose|i: int|
            0 <= i < before.len() && (#[trigger] before[i]).who == last.who && before[i].key
                == last.key;
        assert(out[i] == before[i]);
    } else {
        assert(out[before.len() as int] == last);
    }
}

/// What `once_by_key` keeps stands nowhere twice.
proof fn lemma_once_apart(rows: Seq<Entry>)
    ensures
        once_by_key(rows).no_duplicates(),
{
    lemma_once_from(rows);
    let once = once_by_key(rows);
    assert forall|i: int, j: int|
        0 <= i < once.len() && 0 <= j < once.len() && i != j implies once[i] != once[j] by {
        if i < j {
            assert(!(once[i].who == once[j].who && once[i].key == once[j].key));
        } else {
            assert(!(once[j].who == once[i].who && once[j].key == once[i].key));
        }
    }
}

/// The rows the machine reads are those kept, sorted.
proof fn lemma_read_sorted(x: Search)
    ensures
        read_in_order(x).no_duplicates(),
        forall|e: Entry| #[trigger]
            read_in_order(x).contains(e) <==> once_by_key(x.tables.flatten()).contains(e),
        forall|i: int, j: int|
            0 <= i < j < read_in_order(x).len() ==> !(in_turn(x)(
                #[trigger] read_in_order(x)[i],
                #[trigger] read_in_order(x)[j],
            ) is After),
{
    let once = once_by_key(x.tables.flatten());
    lemma_once_apart(x.tables.flatten());
    lemma_in_turn(x);
    lemma_sorted_apart(once, in_turn(x));
}

/// Each row that the machine reads is one of the tables'.
proof fn lemma_read_from(x: Search)
    ensures
        forall|i: int|
            0 <= i < read_in_order(x).len() ==> x.tables.flatten().contains(
                #[trigger] read_in_order(x)[i],
            ),
{
    let flat = x.tables.flatten();
    let once = once_by_key(flat);
    let read = read_in_order(x);
    lemma_read_sorted(x);
    lemma_once_from(flat);
    assert forall|i: int| 0 <= i < read.len() implies flat.contains(#[trigger] read[i]) by {
        assert(read.contains(read[i]));
        let g = choose|g: int| 0 <= g < once.len() && once[g] == read[i];
        assert(flat.contains(once[g]));
    }
}

/// Each row of the tables is read under its key.
proof fn lemma_read_has(x: Search, e: Entry)
    requires
        x.tables.flatten().contains(e),
    ensures
        exists|i: int|
            0 <= i < read_in_order(x).len() && (#[trigger] read_in_order(x)[i]).who == e.who
                && read_in_order(x)[i].key == e.key,
{
    let flat = x.tables.flatten();
    let once = once_by_key(flat);
    let read = read_in_order(x);
    let g = choose|g: int| 0 <= g < flat.len() && flat[g] == e;
    lemma_once_has(flat, g);
    let h = choose|h: int|
        0 <= h < once.len() && (#[trigger] once[h]).who == flat[g].who && once[h].key
            == flat[g].key;
    lemma_read_sorted(x);
    assert(once.contains(once[h]));
    assert(read.contains(once[h]));
    let i = choose|i: int| 0 <= i < read.len() && read[i] == once[h];
    assert(read[i].who == e.who);
}

/// No two that are read are alike.
proof fn lemma_read_once(x: Search)
    ensures
        forall|i: int, j: int|
            0 <= i < j < read_in_order(x).len() ==> !((#[trigger] read_in_order(x)[i]).who == (
            #[trigger] read_in_order(x)[j]).who && read_in_order(x)[i].key == read_in_order(
                x,
            )[j].key),
{
    let flat = x.tables.flatten();
    let once = once_by_key(flat);
    let read = read_in_order(x);
    lemma_read_sorted(x);
    lemma_once_from(flat);
    assert forall|i: int, j: int| 0 <= i < j < read.len() implies !((#[trigger] read[i]).who == (
    #[trigger] read[j]).who && read[i].key == read[j].key) by {
        assert(read.contains(read[i]) && read.contains(read[j]));
        let g = choose|g: int| 0 <= g < once.len() && once[g] == read[i];
        let h = choose|h: int| 0 <= h < once.len() && once[h] == read[j];
        assert(read[i] != read[j]);
        if g < h {
            assert(!(once[g].who == once[h].who && once[g].key == once[h].key));
        } else {
            assert(!(once[h].who == once[g].who && once[h].key == once[g].key));
        }
    }
}

/// Where the rows are ranked, one that is read no later than another has no
/// higher turn, and only the same row has the same.
proof fn lemma_ranked_pair(x: Search, a: Entry, b: Entry)
    requires
        is_ranked(x),
        x.tables.flatten().contains(a),
        x.tables.flatten().contains(b),
        !(in_turn(x)(a, b) is After),
    ensures
        turn(x.broken, a.who) <= turn(x.broken, b.who),
        turn(x.broken, a.who) == turn(x.broken, b.who) ==> a.who == b.who,
{
    lemma_in_either(x.tables.flatten(), x.until, a);
    lemma_in_either(x.tables.flatten(), x.until, b);
    let all = all_of(x);
    let i = choose|i: int| 0 <= i < all.len() && all[i] == a;
    let j = choose|j: int| 0 <= j < all.len() && all[j] == b;
    assert(turn(x.broken, all[i].who) == turn(x.broken, all[j].who) ==> all[i].who == all[j].who);
    assert(places(x.seq.order, all[i].place, all[j].place, x.seq.order.len()) is Before ==> turn(
        x.broken,
        all[i].who,
    ) < turn(x.broken, all[j].who));
}

/// The turns of the rows that are read do not go down.
proof fn lemma_read_turns(x: Search)
    requires
        is_ranked(x),
    ensures
        forall|i: int, j: int|
            0 <= i < j < read_in_order(x).len() ==> turn(
                x.broken,
                (#[trigger] read_in_order(x)[i]).who,
            ) <= turn(x.broken, (#[trigger] read_in_order(x)[j]).who),
{
    let read = read_in_order(x);
    lemma_read_from(x);
    lemma_read_sorted(x);
    assert forall|i: int, j: int| 0 <= i < j < read.len() implies turn(
        x.broken,
        (#[trigger] read[i]).who,
    ) <= turn(x.broken, (#[trigger] read[j]).who) by {
        lemma_ranked_pair(x, read[i], read[j]);
    }
}

/// Those of one key go up.
proof fn lemma_key_turns(x: Search, k: Shared)
    requires
        is_ranked(x),
    ensures
        forall|i: int, j: int|
            0 <= i < j < of_key(read_in_order(x), k).len() ==> turn(
                x.broken,
                (#[trigger] of_key(read_in_order(x), k)[i]).who,
            ) < turn(x.broken, (#[trigger] of_key(read_in_order(x), k)[j]).who),
{
    let read = read_in_order(x);
    lemma_read_from(x);
    lemma_read_once(x);
    lemma_read_sorted(x);
    let apart = |a: Entry, b: Entry| turn(x.broken, a.who) < turn(x.broken, b.who);
    let of_k = |e: Entry| e.key == k;
    assert forall|g: int, h: int|
        0 <= g < h < read.len() && of_k(#[trigger] read[g]) && of_k(#[trigger] read[h]) implies apart(
        read[g],
        read[h],
    ) by {
        lemma_ranked_pair(x, read[g], read[h]);
        assert(!(read[g].who == read[h].who && read[g].key == read[h].key));
    }
    lemma_filter_pairs(read, of_k, apart);
    let one = of_key(read, k);
    assert(one == read.filter(of_k));
    assert forall|i: int, j: int| 0 <= i < j < one.len() implies turn(
        x.broken,
        (#[trigger] one[i]).who,
    ) < turn(x.broken, (#[trigger] one[j]).who) by {
        assert(apart(one[i], one[j]));
    }
}

/// The rows the machine reads: each is one of the tables', each row has its own
/// there under each of its keys, once, and their turns do not go down; those of
/// one key go up.
pub proof fn lemma_read_in_order(x: Search)
    ensures
        forall|i: int|
            0 <= i < read_in_order(x).len() ==> x.tables.flatten().contains(
                #[trigger] read_in_order(x)[i],
            ),
        forall|e: Entry|
            #[trigger] x.tables.flatten().contains(e) ==> exists|i: int|
                0 <= i < read_in_order(x).len() && (#[trigger] read_in_order(x)[i]).who == e.who
                    && read_in_order(x)[i].key == e.key,
        forall|i: int, j: int|
            0 <= i < j < read_in_order(x).len() ==> !((#[trigger] read_in_order(x)[i]).who == (
            #[trigger] read_in_order(x)[j]).who && read_in_order(x)[i].key == read_in_order(
                x,
            )[j].key),
        is_ranked(x) ==> forall|i: int, j: int|
            0 <= i < j < read_in_order(x).len() ==> turn(
                x.broken,
                (#[trigger] read_in_order(x)[i]).who,
            ) <= turn(x.broken, (#[trigger] read_in_order(x)[j]).who),
        is_ranked(x) ==> forall|k: Shared, i: int, j: int|
            0 <= i < j < of_key(read_in_order(x), k).len() ==> turn(
                x.broken,
                (#[trigger] of_key(read_in_order(x), k)[i]).who,
            ) < turn(x.broken, (#[trigger] of_key(read_in_order(x), k)[j]).who),
{
    lemma_read_from(x);
    lemma_read_once(x);
    assert forall|e: Entry| #[trigger] x.tables.flatten().contains(e) implies exists|i: int|
        0 <= i < read_in_order(x).len() && (#[trigger] read_in_order(x)[i]).who == e.who
            && read_in_order(x)[i].key == e.key by {
        lemma_read_has(x, e);
    }
    if is_ranked(x) {
        lemma_read_turns(x);
        assert forall|k: Shared, i: int, j: int|
            0 <= i < j < of_key(read_in_order(x), k).len() implies turn(
            x.broken,
            (#[trigger] of_key(read_in_order(x), k)[i]).who,
        ) < turn(x.broken, (#[trigger] of_key(read_in_order(x), k)[j]).who) by {
            lemma_key_turns(x, k);
        }
    }
}

/// What holds between any two that pass, in their order, holds between any two
/// of those that pass.
proof fn lemma_filter_pairs<T>(of: Seq<T>, p: spec_fn(T) -> bool, holds: spec_fn(T, T) -> bool)
    requires
        forall|g: int, h: int|
            0 <= g < h < of.len() && p(#[trigger] of[g]) && p(#[trigger] of[h]) ==> holds(
                of[g],
                of[h],
            ),
    ensures
        forall|i: int, j: int|
            0 <= i < j < of.filter(p).len() ==> holds(
                #[trigger] of.filter(p)[i],
                #[trigger] of.filter(p)[j],
            ),
        forall|i: int|
            0 <= i < of.filter(p).len() ==> of.contains(#[trigger] of.filter(p)[i]) && p(
                of.filter(p)[i],
            ),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let (front, last) = (of.drop_last(), of.last());
        assert forall|g: int, h: int|
            0 <= g < h < front.len() && p(#[trigger] front[g]) && p(
                #[trigger] front[h],
            ) implies holds(front[g], front[h]) by {
            assert(front[g] == of[g] && front[h] == of[h]);
        }
        lemma_filter_pairs(front, p, holds);
        let before = front.filter(p);
        let out = of.filter(p);
        assert(out == if p(last) {
            before.push(last)
        } else {
            before
        });
        assert forall|i: int| 0 <= i < out.len() implies of.contains(#[trigger] out[i]) && p(
            out[i],
        ) by {
            if i < before.len() {
                assert(out[i] == before[i]);
                assert(front.contains(before[i]));
                let g = choose|g: int| 0 <= g < front.len() && front[g] == before[i];
                assert(of[g] == out[i]);
            } else {
                assert(of[of.len() - 1] == out[i]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < out.len() implies holds(
            #[trigger] out[i],
            #[trigger] out[j],
        ) by {
            if j < before.len() {
                assert(out[i] == before[i] && out[j] == before[j]);
            } else {
                assert(out[i] == before[i] && out[j] == last);
                assert(front.contains(before[i]) && p(before[i]));
                let g = choose|g: int| 0 <= g < front.len() && front[g] == before[i];
                assert(of[g] == before[i] && of[of.len() - 1] == last);
            }
        }
    }
}

// ---- the one order of all rows ----
/// Each different row once, as the engine broke the ties.
pub open spec fn ties_broken(e: Env, site: Site, order: Seq<By>, all: Seq<Entry>) -> Seq<Entry> {
    sorted(
        shuffled(e, site, sorted(once_each(all), by_event(e.came))),
        |a: Entry, b: Entry| places(order, a.place, b.place, order.len()),
    )
}

/// The same items in another order, mapped, are the same ones mapped.
proof fn lemma_map_multiset<A, B>(a: Seq<A>, b: Seq<A>, f: spec_fn(A) -> B)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        a.map_values(f).to_multiset() == b.map_values(f).to_multiset(),
    decreases a.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;

    assert(a.len() == a.to_multiset().len() && b.len() == b.to_multiset().len());
    if a.len() == 0 {
        assert(a.map_values(f) =~= b.map_values(f));
    } else {
        let x = a.last();
        assert(a.contains(x)) by {
            assert(a[a.len() - 1] == x);
        }
        assert(b.to_multiset().count(x) > 0);
        let j = choose|j: int| 0 <= j < b.len() && b[j] == x;
        let (less, other) = (a.drop_last(), b.remove(j));
        assert(less =~= a.remove(a.len() - 1));
        assert(less.to_multiset() == a.to_multiset().remove(x));
        assert(other.to_multiset() == b.to_multiset().remove(x));
        lemma_map_multiset(less, other, f);
        let (ma, mb) = (a.map_values(f), b.map_values(f));
        assert(ma =~= less.map_values(f).push(f(x)));
        assert(other.map_values(f) =~= mb.remove(j));
        assert(mb[j] == f(x));
        assert(mb.remove(j).to_multiset() == mb.to_multiset().remove(f(x)));
        assert(ma.to_multiset() == less.map_values(f).to_multiset().insert(f(x)));
        assert(mb.contains(f(x)));
        assert(mb.to_multiset().count(f(x)) > 0);
        assert(ma.to_multiset() =~= mb.to_multiset());
    }
}

/// The order that the engine picks has each item as often as it stood.
proof fn lemma_shuffled_multiset<T>(e: Env, site: Site, items: Seq<T>)
    ensures
        shuffled(e, site, items).to_multiset() == items.to_multiset(),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    let n = items.len();
    let order = picked(e, site, n);
    let ids = Seq::new(n, |i: int| i);
    assert(is_order(ids, n));
    assert(is_order(order, n));
    lemma_is_order(order, n);
    lemma_is_order(ids, n);
    order.lemma_multiset_has_no_duplicates();
    ids.lemma_multiset_has_no_duplicates();
    assert(order.to_multiset() =~= ids.to_multiset()) by {
        assert forall|i: int| #[trigger]
            order.to_multiset().count(i) == ids.to_multiset().count(i) by {
            vstd::seq_lib::to_multiset_contains(order, i);
            vstd::seq_lib::to_multiset_contains(ids, i);
            assert(order.contains(i) <==> ids.contains(i));
        }
    }
    let at = |i: int| items[i];
    lemma_map_multiset(order, ids, at);
    assert(ids.map_values(at) =~= items);
    assert(shuffled(e, site, items) =~= order.map_values(at));
}

/// So one that held nothing twice holds nothing twice, and the same items.
proof fn lemma_shuffled_apart<T>(e: Env, site: Site, items: Seq<T>)
    requires
        items.no_duplicates(),
    ensures
        shuffled(e, site, items).no_duplicates(),
        forall|x: T| #[trigger] shuffled(e, site, items).contains(x) <==> items.contains(x),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    let out = shuffled(e, site, items);
    lemma_shuffled_multiset(e, site, items);
    items.lemma_multiset_has_no_duplicates();
    assert forall|x: T| out.to_multiset().contains(x) implies out.to_multiset().count(x) == 1 by {}
    out.lemma_multiset_has_no_duplicates_conv();
    assert forall|x: T| #[trigger] out.contains(x) <==> items.contains(x) by {
        vstd::seq_lib::to_multiset_contains(out, x);
        vstd::seq_lib::to_multiset_contains(items, x);
    }
}

/// What `once_each` keeps is of the rows, no two the same row.
proof fn lemma_once_each(rows: Seq<Entry>)
    ensures
        forall|i: int|
            0 <= i < once_each(rows).len() ==> rows.contains(#[trigger] once_each(rows)[i]),
        forall|i: int, j: int|
            0 <= i < j < once_each(rows).len() ==> (#[trigger] once_each(rows)[i]).who != (
            #[trigger] once_each(rows)[j]).who,
    decreases rows.len(),
{
    if rows.len() > 0 {
        let (front, last) = (rows.drop_last(), rows.last());
        lemma_once_each(front);
        let before = once_each(front);
        let out = once_each(rows);
        let known = exists|i: int| 0 <= i < before.len() && (#[trigger] before[i]).who == last.who;
        assert(out == if known {
            before
        } else {
            before.push(last)
        });
        assert forall|i: int| 0 <= i < out.len() implies rows.contains(#[trigger] out[i]) by {
            if i < before.len() {
                assert(front.contains(before[i]));
                let g = choose|g: int| 0 <= g < front.len() && front[g] == before[i];
                assert(rows[g] == out[i]);
            } else {
                assert(rows[rows.len() - 1] == out[i]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < out.len() implies (#[trigger] out[i]).who != (
        #[trigger] out[j]).who by {
            if j < before.len() {
                assert(out[i] == before[i] && out[j] == before[j]);
            } else {
                assert(out[i] == before[i] && out[j] == last);
            }
        }
    }
}

/// Each row has one of the same kept.
proof fn lemma_once_each_has(rows: Seq<Entry>, g: int)
    requires
        0 <= g < rows.len(),
    ensures
        exists|i: int|
            0 <= i < once_each(rows).len() && (#[trigger] once_each(rows)[i]).who == rows[g].who,
    decreases rows.len(),
{
    let (front, last) = (rows.drop_last(), rows.last());
    let before = once_each(front);
    let out = once_each(rows);
    let known = exists|i: int| 0 <= i < before.len() && (#[trigger] before[i]).who == last.who;
    assert(out == if known {
        before
    } else {
        before.push(last)
    });
    if g < front.len() {
        assert(front[g] == rows[g]);
        lemma_once_each_has(front, g);
        let i = choose|i: int| 0 <= i < before.len() && (#[trigger] before[i]).who == front[g].who;
        assert(out[i] == before[i]);
    } else if known {
        let i = choose|i: int| 0 <= i < before.len() && (#[trigger] before[i]).who == last.who;
        assert(out[i] == before[i]);
    } else {
        assert(out[before.len() as int] == last);
    }
}

/// How events order rows is an order.
proof fn lemma_by_event(came: Seq<Text>)
    ensures
        forall|a: Entry, b: Entry| #[trigger] by_event(came)(b, a) == turned(by_event(came)(a, b)),
        forall|a: Entry, b: Entry, c: Entry|
            !(#[trigger] by_event(came)(a, b) is After) && !(#[trigger] by_event(came)(
                b,
                c,
            ) is After) ==> !(by_event(came)(a, c) is After),
{
}

/// The rows as the ties are broken: no row twice, only rows that were there,
/// and none before one that it stands after.
proof fn lemma_broken(e: Env, site: Site, x: Search, all: Seq<Entry>)
    ensures
        ties_broken(e, site, x.seq.order, all).no_duplicates(),
        forall|b: Entry| #[trigger]
            ties_broken(e, site, x.seq.order, all).contains(b) <==> once_each(all).contains(b),
        forall|i: int, j: int|
            0 <= i < j < ties_broken(e, site, x.seq.order, all).len() ==> !(places(
                x.seq.order,
                (#[trigger] ties_broken(e, site, x.seq.order, all)[i]).place,
                (#[trigger] ties_broken(e, site, x.seq.order, all)[j]).place,
                x.seq.order.len(),
            ) is After),
{
    let order = x.seq.order;
    let once = once_each(all);
    lemma_once_each(all);
    assert(once.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < once.len() && 0 <= j < once.len() && i != j implies once[i] != once[j] by {
            if i < j {
                assert(once[i].who != once[j].who);
            } else {
                assert(once[j].who != once[i].who);
            }
        }
    }
    lemma_by_event(e.came);
    lemma_sorted_apart(once, by_event(e.came));
    let first = sorted(once, by_event(e.came));
    lemma_shuffled_apart(e, site, first);
    let mixed = shuffled(e, site, first);
    let by = |a: Entry, b: Entry| places(order, a.place, b.place, order.len());
    lemma_places_turn(x);
    assert forall|a: Entry, b: Entry| #[trigger] by(b, a) == turned(by(a, b)) by {
        assert(places(order, b.place, a.place, order.len()) == turned(
            places(order, a.place, b.place, order.len()),
        ));
    }
    assert forall|a: Entry, b: Entry, c: Entry|
        !(#[trigger] by(a, b) is After) && !(#[trigger] by(b, c) is After) implies !(by(a, c)
        is After) by {
        assert(chained(
            places(order, a.place, b.place, order.len()),
            places(order, b.place, c.place, order.len()),
            places(order, a.place, c.place, order.len()),
        ));
    }
    lemma_sorted_apart(mixed, by);
    let out = sorted(mixed, by);
    assert(ties_broken(e, site, order, all) == out);
    assert forall|i: int, j: int| 0 <= i < j < out.len() implies !(places(
        order,
        (#[trigger] out[i]).place,
        (#[trigger] out[j]).place,
        order.len(),
    ) is After) by {
        assert(!(by(out[i], out[j]) is After));
    }
}

/// Where each row stands once, its turn is its place among them.
proof fn lemma_turn(broken: Seq<Entry>, k: int)
    requires
        0 <= k < broken.len(),
        forall|i: int, j: int|
            0 <= i < j < broken.len() ==> (#[trigger] broken[i]).who != (#[trigger] broken[j]).who,
    ensures
        turn(broken, broken[k].who) == k,
    decreases broken.len(),
{
    if k < broken.len() - 1 {
        let less = broken.drop_last();
        assert(broken[k].who != broken[broken.len() - 1].who);
        assert forall|i: int, j: int| 0 <= i < j < less.len() implies (#[trigger] less[i]).who != (
        #[trigger] less[j]).who by {
            assert(less[i] == broken[i] && less[j] == broken[j]);
        }
        lemma_turn(less, k);
    }
}

/// The rows of a search are those of the tables as they were before the engine
/// picked an order for each.
proof fn lemma_same_rows(x: Search, tables: Seq<Seq<Entry>>, row: Entry)
    requires
        tables.len() == x.tables.len(),
        forall|n: int|
            0 <= n < tables.len() ==> rearranged(x.tables[n], #[trigger] tables[n]),
    ensures
        all_of(x).contains(row) <==> (tables.flatten() + x.until).contains(row),
{
    lemma_in_either(x.tables.flatten(), x.until, row);
    lemma_in_either(tables.flatten(), x.until, row);
    lemma_flatten_has(x.tables, row);
    lemma_flatten_has(tables, row);
    assert forall|n: int| 0 <= n < tables.len() implies (#[trigger] x.tables[n]).contains(row)
        == tables[n].contains(row) by {
        lemma_rearranged_has(x.tables[n], tables[n], row);
    }
    if x.tables.flatten().contains(row) {
        let n = choose|n: int| 0 <= n < x.tables.len() && (#[trigger] x.tables[n]).contains(row);
        assert(tables[n].contains(row));
    }
    if tables.flatten().contains(row) {
        let n = choose|n: int| 0 <= n < tables.len() && (#[trigger] tables[n]).contains(row);
        assert(x.tables[n].contains(row));
    }
}

/// Where a row of the search stands among the rows as the ties are broken.
proof fn lemma_stands_at(
    x: Search,
    s: SequenceOf,
    r: Readings,
    e: Env,
    site: Site,
    tables: Seq<Seq<Entry>>,
    a: Entry,
) -> (k: int)
    requires
        is_search(x, s, r),
        rows_agree(x),
        tables.len() == x.tables.len(),
        forall|n: int|
            0 <= n < tables.len() ==> rearranged(x.tables[n], #[trigger] tables[n]),
        x.broken == ties_broken(e, site, x.seq.order, tables.flatten() + x.until),
        all_of(x).contains(a),
    ensures
        0 <= k < x.broken.len(),
        turn(x.broken, a.who) == k,
        x.broken[k].who == a.who,
        x.broken[k].place == a.place,
{
    let all = tables.flatten() + x.until;
    let once = once_each(all);
    let broken = x.broken;
    lemma_once_each(all);
    lemma_broken(e, site, x, all);
    lemma_same_rows(x, tables, a);
    let g = choose|g: int| 0 <= g < all.len() && all[g] == a;
    lemma_once_each_has(all, g);
    let h = choose|h: int| 0 <= h < once.len() && (#[trigger] once[h]).who == all[g].who;
    assert(once.contains(once[h]));
    assert(broken.contains(once[h]));
    let k = choose|k: int| 0 <= k < broken.len() && broken[k] == once[h];
    assert forall|i: int, j: int| 0 <= i < j < broken.len() implies (#[trigger] broken[i]).who != (
    #[trigger] broken[j]).who by {
        assert(broken.contains(broken[i]) && broken.contains(broken[j]));
        let p = choose|p: int| 0 <= p < once.len() && once[p] == broken[i];
        let q = choose|q: int| 0 <= q < once.len() && once[q] == broken[j];
        assert(broken[i] != broken[j]);
        if p < q {
            assert(once[p].who != once[q].who);
        } else {
            assert(once[q].who != once[p].who);
        }
    }
    lemma_turn(broken, k);
    assert(all.contains(once[h]));
    lemma_same_rows(x, tables, once[h]);
    lemma_same_row(x, s, r, once[h], a);
    k
}

/// The ties as the engine breaks them make one order of the rows that keeps
/// `order`.
pub proof fn lemma_ranked(
    x: Search,
    s: SequenceOf,
    r: Readings,
    e: Env,
    site: Site,
    tables: Seq<Seq<Entry>>,
)
    requires
        is_search(x, s, r),
        rows_agree(x),
        tables.len() == x.tables.len(),
        forall|n: int|
            0 <= n < tables.len() ==> rearranged(x.tables[n], #[trigger] tables[n]),
        x.broken == ties_broken(e, site, x.seq.order, tables.flatten() + x.until),
    ensures
        is_ranked(x),
{
    let all = all_of(x);
    let order = x.seq.order;
    assert forall|i: int, j: int| 0 <= i < all.len() && 0 <= j < all.len() implies {
        &&& turn(x.broken, (#[trigger] all[i]).who) == turn(x.broken, (#[trigger] all[j]).who)
            ==> all[i].who == all[j].who
        &&& places(order, all[i].place, all[j].place, order.len()) is Before ==> turn(
            x.broken,
            all[i].who,
        ) < turn(x.broken, all[j].who)
    } by {
        assert(all.contains(all[i]) && all.contains(all[j]));
        let a = lemma_stands_at(x, s, r, e, site, tables, all[i]);
        let b = lemma_stands_at(x, s, r, e, site, tables, all[j]);
        lemma_places_turn(x);
        let (p, q) = (all[i].place, all[j].place);
        assert(places(order, q, p, order.len()) == turned(places(order, p, q, order.len())));
        if places(order, p, q, order.len()) is Before && a >= b {
            if a == b {
                assert(p == q);
                assert(places(order, p, p, order.len()) == turned(
                    places(order, p, p, order.len()),
                ));
            } else {
                lemma_broken(e, site, x, tables.flatten() + x.until);
                assert(!(places(order, x.broken[b].place, x.broken[a].place, order.len()) is After));
            }
        }
    }
}

// ---- the first and the last row of an occurrence ----
/// Places that are tied are the same.
proof fn lemma_tied_places(order: Seq<By>, a: Seq<Key>, b: Seq<Key>, n: nat)
    requires
        places(order, a, b, n) is Tied,
        n <= order.len(),
    ensures
        forall|i: int| 0 <= i < n ==> #[trigger] a[i] == b[i],
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        lemma_tied_places(order, a, b, i as nat);
        lemma_keys(a[i], b[i]);
    }
}

/// Each row is before the next one.
pub open spec fn each_before(x: Search, found: Found) -> bool {
    forall|i: int, j: int|
        #![trigger found[i], found[j]]
        0 <= i && j == i + 1 && j < found.len() ==> before(x, x.seq.ties, found[i], found[j])
}

/// Then each is before every later one.
proof fn lemma_each_earlier(x: Search, found: Found, i: int, j: int)
    requires
        each_before(x, found),
        !x.seq.reuse,
        !(x.seq.ties is Together),
        0 <= i < j < found.len(),
    ensures
        stands(x, x.seq.ties, found[i], found[j]) is Before,
    decreases j - i,
{
    let h = j - 1;
    assert(before(x, x.seq.ties, found[h], found[j]));
    if i < j - 1 {
        lemma_each_earlier(x, found, i, j - 1);
        lemma_places_turn(x);
        let order = x.seq.order;
        assert(chained(
            places(order, found[i].place, found[j - 1].place, order.len()),
            places(order, found[j - 1].place, found[j].place, order.len()),
            places(order, found[i].place, found[j].place, order.len()),
        ));
    }
}

/// How a later row stands to an earlier one, under any way to treat ties.
proof fn lemma_later(x: Search, ties: StepTies, a: Entry, b: Entry)
    requires
        stands(x, x.seq.ties, a, b) is Before,
        !(x.seq.ties is Together),
    ensures
        !(stands(x, ties, b, a) is Before),
        ties is Pick || !(x.seq.ties is Pick) ==> stands(x, ties, b, a) is After,
        !(stands(x, ties, b, a) is After) ==> places(
            x.seq.order,
            a.place,
            b.place,
            x.seq.order.len(),
        ) is Tied,
{
    lemma_places_turn(x);
    let order = x.seq.order;
    assert(places(order, b.place, a.place, order.len()) == turned(
        places(order, a.place, b.place, order.len()),
    ));
}

/// Rows at one place stand alike to any other.
proof fn lemma_same_place(x: Search, ties: StepTies, a: Entry, b: Entry, other: Entry)
    requires
        !(ties is Pick),
        a.place == b.place,
    ensures
        stands(x, ties, other, a) == stands(x, ties, other, b),
{
}

/// Where each row of an occurrence is before the next, its first row is the
/// first of them under every way to treat ties.
proof fn lemma_first_end(x: Search, found: Found, ties: StepTies)
    requires
        !x.seq.reuse,
        !(x.seq.ties is Together),
        found.len() > 0,
        each_before(x, found),
    ensures
        end_of(x, ties, found, false) == found[0],
    decreases found.len(),
{
    let n = found.len();
    if n > 1 {
        let front = found.drop_last();
        assert(each_before(x, front)) by {
            assert forall|i: int, j: int|
                0 <= i && j == i + 1 && j < front.len() implies before(
                x,
                x.seq.ties,
                #[trigger] front[i],
                #[trigger] front[j],
            ) by {
                assert(front[i] == found[i] && front[j] == found[j]);
            }
        }
        lemma_first_end(x, front, ties);
        assert(front[0] == found[0]);
        lemma_each_earlier(x, found, 0, n - 1);
        lemma_later(x, ties, found[0], found.last());
    }
}

/// Its last row is the last of them where the ties are broken as the rows were
/// taken, and otherwise one at the same place.
proof fn lemma_last_end(x: Search, found: Found, ties: StepTies)
    requires
        !x.seq.reuse,
        !(x.seq.ties is Together),
        found.len() > 0,
        each_before(x, found),
        forall|i: int|
            0 <= i < found.len() ==> (#[trigger] found[i]).place.len() == x.seq.order.len(),
    ensures
        ties is Pick || !(x.seq.ties is Pick) ==> end_of(x, ties, found, true) == found.last(),
        found.contains(end_of(x, ties, found, true)),
        end_of(x, ties, found, true).place == found.last().place,
    decreases found.len(),
{
    let n = found.len();
    let last = found.last();
    assert(found[n - 1] == last);
    if n == 1 {
        assert(found[0] == last);
    } else {
        let front = found.drop_last();
        assert(each_before(x, front)) by {
            assert forall|i: int, j: int|
                0 <= i && j == i + 1 && j < front.len() implies before(
                x,
                x.seq.ties,
                #[trigger] front[i],
                #[trigger] front[j],
            ) by {
                assert(front[i] == found[i] && front[j] == found[j]);
            }
        }
        assert forall|i: int| 0 <= i < front.len() implies (#[trigger] front[i]).place.len()
            == x.seq.order.len() by {
            assert(front[i] == found[i]);
        }
        lemma_last_end(x, front, ties);
        let best = end_of(x, ties, front, true);
        let g = choose|g: int| 0 <= g < front.len() && front[g] == best;
        assert(found[g] == best);
        let near_last = found[n - 2];
        assert(front.last() == near_last);
        lemma_each_earlier(x, found, n - 2, n - 1);
        lemma_later(x, ties, near_last, last);
        if !(ties is Pick) {
            lemma_same_place(x, ties, best, near_last, last);
        }
        assert(end_of(x, ties, found, true) == if stands(x, ties, last, best) is After {
            last
        } else {
            best
        });
        if !(stands(x, ties, last, best) is After) {
            let order = x.seq.order;
            lemma_tied_places(order, near_last.place, last.place, order.len());
            assert(near_last.place =~= last.place);
        }
    }
}

/// Where each row of an occurrence is before the next, its first and last rows
/// are its ends; a step that does not break ties as the rows were taken has a
/// last row at the same place.
pub proof fn lemma_ends(x: Search, s: SequenceOf, r: Readings, found: Found, ties: StepTies)
    requires
        is_waiting(s),
        reads(s, r),
        is_search(x, s, r),
        found.len() > 0,
        each_before(x, found),
        forall|i: int| 0 <= i < found.len() ==> all_of(x).contains(#[trigger] found[i]),
    ensures
        end_of(x, ties, found, false) == found[0],
        ties is Pick || !(x.seq.ties is Pick) ==> end_of(x, ties, found, true) == found.last(),
        found.contains(end_of(x, ties, found, true)),
        end_of(x, ties, found, true).place == found.last().place,
        key(end_of(x, ties, found, true).at) == key(found.last().at),
        found.last().at is Time ==> end_of(x, ties, found, true).at == found.last().at,
{
    assert forall|i: int| 0 <= i < found.len() implies (#[trigger] found[i]).place.len()
        == x.seq.order.len() by {
        lemma_all_read(x, s, r, found[i]);
        assert(r.order.len() == s.order.len());
    }
    lemma_first_end(x, found, ties);
    lemma_last_end(x, found, ties);
    let best = end_of(x, ties, found, true);
    let g = choose|g: int| 0 <= g < found.len() && found[g] == best;
    lemma_all_read(x, s, r, found[g]);
    assert(found[found.len() - 1] == found.last());
    lemma_all_read(x, s, r, found.last());
    lemma_same_time(r, best, found.last());
}

/// Rows at the same place have the same time, as keys; a time is that very one.
proof fn lemma_same_time(r: Readings, a: Entry, b: Entry)
    requires
        read_of(r, a),
        read_of(r, b),
        a.place == b.place,
        r.order.len() > 0,
    ensures
        key(a.at) == key(b.at),
        b.at is Time ==> a.at == b.at,
{
    let (va, vb) = (values_of(r.order, a.tuple.row)[0], values_of(r.order, b.tuple.row)[0]);
    assert(a.place[0] == key(va) && b.place[0] == key(vb));
    lemma_one_is_the_same_key(va);
    lemma_one_is_the_same_key(vb);
    lemma_one_is_settled(va);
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
proof fn lemma_none_forbidden(
    x: Search,
    s: SequenceOf,
    r: Readings,
    found: Found,
    n: nat,
)
    requires
        is_waiting(s),
        reads(s, r),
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
        assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] f(i) matches Ok(y) && y =~= of(
            i,
        )) by {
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
        reads(s, r),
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
        reads(s, r),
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
        more == moved(
            x,
            r,
            gone_through(x, r, of_key(front, row.key)).0,
            row,
            x.wanted.len(),
        ).1,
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
        reads(s, r),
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
        assert forall|j: int| 0 <= j < more.len() implies whole(x, #[trigger] more[j]) && more[j][0].key
            == row.key by {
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
                lemma_agrees_kept(waiting, after, row.key, k, gone_through(x, r, of_key(front, k)).0);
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
        reads(s, r),
        is_search(x, s, r),
        turns_go_up(x, rows),
    ensures
        pending(x, rows) matches Ok((_, done)) && {
            &&& forall|i: int|
                0 <= i < done.len() ==> rows.len() > 0 && turn(x.broken, (#[trigger] done[i]).last().who)
                    <= turn(x.broken, rows.last().who)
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
        assert forall|i: int| 0 <= i < all.len() implies turn(x.broken, (#[trigger] all[i]).last().who)
            <= turn(x.broken, row.who) by {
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
        reads(s, r),
    ensures
        ({
            let (x, tables) = res;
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
        reads(s, r),
    ensures
        ({
            let (x, found) = res;
            &&& is_search(x, s, r)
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