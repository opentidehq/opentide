//! What a `sequence` finds that reads its rows once and in order, `pick` `pending`: its steps may
//! stand several times, be forbidden or ask something beside the rows before them, a row may have
//! several keys, and `until` may end what waits.
//!
//! What it finds is told key by key: the rows of one key, in the order the engine breaks ties in,
//! go through a machine that keeps at most one unfinished occurrence at each stage ([`gone_through`]).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table, each, each_row};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::sorted;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{
    KeyedBy, Reads, RowKey, as_keys, keys_of, place_of, places, read_all, row_keys,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::sequence::{
    Entry, Found, Search, SequenceOf, Shared, at_slot, cut_off, extends, fits, in_the_way, in_turn,
    entries, once_by_key, slots, turn, wanted_before, who,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::sequences::lemma_each_row_is;
#[cfg(verus_keep_ghost)]
use super::windowed::{gathered, values_of};
#[cfg(verus_keep_ghost)]
use super::lemma_each;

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
    &&& read_as(s.order.map_values(|b: opentide_semantics::keys::By| b.term), r.order)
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
    let order = s.order.map_values(|b: opentide_semantics::keys::By| b.term);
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

} // verus!