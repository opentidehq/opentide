//! The rows of the node are events of the log: those that the query's steps and `until` read, each
//! under the keys it is read under.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::Sequence;
use opentide_semantics::keys::as_keys;
use opentide_semantics::sequence::{Entry, Search, SequenceOf, Shared, Who, who};
use opentide_semantics::value::{Key as Joined, Record, Value};
use vstd::prelude::*;

use super::event_of;
use crate::eql::meaning::steps::Log;
use crate::eql::mirrors::{
    are_apart, has_read, is_read_at_all, is_read_by, is_read_by_until, mirrors, picked, stages,
};
use crate::told::pending::{
    Readings, all_of, entries_in, entry, is_search, is_waiting, keys_at, read_of, rows_agree,
};
use crate::told::windowed::gathered;

verus! {

// ---- what two sequences have ----
/// What two sequences have after each other is what one of them has.
pub proof fn lemma_in_both<T>(a: Seq<T>, b: Seq<T>, x: T)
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
pub proof fn lemma_in_one<T>(tables: Seq<Seq<T>>, x: T)
    ensures
        tables.flatten().contains(x) <==> exists|n: int|
            0 <= n < tables.len() && (#[trigger] tables[n]).contains(x),
    decreases tables.len(),
{
    if tables.len() > 0 {
        let rest = tables.drop_first();
        lemma_in_one(rest, x);
        assert(tables.flatten() == tables.first() + rest.flatten());
        lemma_in_both(tables.first(), rest.flatten(), x);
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

/// What is gathered is what some number has.
proof fn lemma_in_gathered<T>(n: nat, of: spec_fn(int) -> Seq<T>, x: T)
    ensures
        gathered(n, of).contains(x) <==> exists|g: int| 0 <= g < n && #[trigger] of(g).contains(x),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_in_gathered(m, of, x);
        let (before, last) = (gathered(m, of), of(n - 1));
        assert(gathered(n, of) == before + last);
        lemma_in_both(before, last, x);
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

// ---- the rows of one table ----
/// What a row of a table that the node reads is: an event that is read, under a key it is read
/// under, with the time and the place its values give it.
pub open spec fn is_row_of(
    log: Log,
    r: Readings,
    row: Entry,
    reads: spec_fn(int, Seq<Joined>) -> bool,
    i: int,
) -> bool {
    &&& 0 <= i < log.events.len()
    &&& row.tuple == log.events[i]
    &&& row.who == who(row.tuple)
    &&& read_of(r, row)
    &&& row.key matches Shared::Is(key) && reads(i, key)
}

/// Each row that is read of such a table is one of those.
proof fn lemma_read_row(
    log: Log,
    s: SequenceOf,
    r: Readings,
    table: Seq<opentide_semantics::env::Tuple>,
    says: Seq<spec_fn(Record) -> Value>,
    reads: spec_fn(int, Seq<Joined>) -> bool,
    row: Entry,
) -> (i: int)
    requires
        has_read(log, s, table, says, reads),
        is_waiting(s),
        entries_in(s, r, table, says).contains(row),
    ensures
        is_row_of(log, r, row, reads, i),
{
    let holds = choose|holds: spec_fn(int) -> bool|
        {
            &&& table == #[trigger] picked(log.events, holds)
            &&& forall|i: int, key: Seq<Joined>|
                0 <= i < log.events.len() ==> (#[trigger] reads(i, key) <==> holds(i)
                    && crate::eql::mirrors::is_under(s, says, log.events[i].row, key))
        };
    let of = |t: int|
        keys_at(s, says, table[t].row).map_values(|k: Option<Seq<Value>>| entry(r, table, t, k->0));
    assert(entries_in(s, r, table, says) == gathered(table.len(), of));
    lemma_in_gathered(table.len(), of, row);
    let t = choose|t: int| 0 <= t < table.len() && #[trigger] of(t).contains(row);
    let j = choose|j: int| 0 <= j < of(t).len() && #[trigger] of(t)[j] == row;
    let numbers = Seq::new(log.events.len(), |i: int| i);
    let ids = numbers.filter(holds);
    assert(table == ids.map_values(|i: int| log.events[i]));
    let i = ids[t];
    numbers.lemma_filter_pred(holds, t);
    assert(ids.contains(i));
    numbers.lemma_filter_contains_rev(holds, i);
    let h = choose|h: int| 0 <= h < numbers.len() && numbers[h] == i;
    assert(table[t] == log.events[i]);
    let keys = keys_at(s, says, table[t].row);
    lemma_keys_are_some(s, says, table[t].row);
    assert(keys[j] is Some);
    let values = keys[j]->0;
    assert(row == entry(r, table, t, values));
    let key = as_keys(values);
    assert(keys_at(s, says, log.events[i].row)[j] == Some(values));
    assert(crate::eql::mirrors::is_under(s, says, log.events[i].row, key));
    assert(reads(i, key));
    i
}

/// And each event that such a table reads under a key is a row of it under that key.
proof fn lemma_has_row(
    log: Log,
    s: SequenceOf,
    r: Readings,
    table: Seq<opentide_semantics::env::Tuple>,
    says: Seq<spec_fn(Record) -> Value>,
    reads: spec_fn(int, Seq<Joined>) -> bool,
    i: int,
    key: Seq<Joined>,
) -> (row: Entry)
    requires
        has_read(log, s, table, says, reads),
        is_waiting(s),
        0 <= i < log.events.len(),
        reads(i, key),
    ensures
        entries_in(s, r, table, says).contains(row),
        row.tuple == log.events[i],
        row.key == Shared::Is(key),
{
    let holds = choose|holds: spec_fn(int) -> bool|
        {
            &&& table == #[trigger] picked(log.events, holds)
            &&& forall|i: int, key: Seq<Joined>|
                0 <= i < log.events.len() ==> (#[trigger] reads(i, key) <==> holds(i)
                    && crate::eql::mirrors::is_under(s, says, log.events[i].row, key))
        };
    assert(holds(i) && crate::eql::mirrors::is_under(s, says, log.events[i].row, key));
    let keys = keys_at(s, says, log.events[i].row);
    let j = choose|j: int|
        0 <= j < keys.len() && (#[trigger] keys[j] matches Some(values) && as_keys(values) == key);
    let values = keys[j]->0;
    let numbers = Seq::new(log.events.len(), |i: int| i);
    let ids = numbers.filter(holds);
    assert(table == ids.map_values(|i: int| log.events[i]));
    assert(numbers[i] == i);
    numbers.lemma_filter_contains(holds, i);
    let t = choose|t: int| 0 <= t < ids.len() && ids[t] == i;
    assert(table[t] == log.events[i]);
    let of = |t: int|
        keys_at(s, says, table[t].row).map_values(|k: Option<Seq<Value>>| entry(r, table, t, k->0));
    assert(entries_in(s, r, table, says) == gathered(table.len(), of));
    let row = entry(r, table, t, values);
    assert(of(t)[j] == row);
    assert(of(t).contains(row));
    lemma_in_gathered(table.len(), of, row);
    row
}

/// Where a missing key does not stand alone, every key of a row is one of values.
proof fn lemma_keys_are_some(s: SequenceOf, says: Seq<spec_fn(Record) -> Value>, row: Record)
    requires
        is_waiting(s),
    ensures
        forall|j: int|
            0 <= j < keys_at(s, says, row).len() ==> (#[trigger] keys_at(s, says, row)[j]) is Some,
{
}

// ---- the rows of a search ----
/// A row of the table of a step is an event that the step reads.
pub proof fn lemma_table_row(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    n: int,
    row: Entry,
) -> (i: int)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        is_search(x, s, r),
        0 <= n < stages(q).len(),
        x.tables[n].contains(row),
    ensures
        is_row_of(log, r, row, |i: int, key: Seq<Joined>| is_read_by(log, q, n, i, key), i),
        row.key matches Shared::Is(key) && is_read_by(log, q, n, i, key),
{
    let step = s.steps[n];
    let of = entries_in(s, r, step.table, r.keys[n]);
    assert(crate::told::pending::rearranged(x.tables[n], of));
    vstd::seq_lib::to_multiset_contains(x.tables[n], row);
    vstd::seq_lib::to_multiset_contains(of, row);
    lemma_read_row(
        log,
        s,
        r,
        step.table,
        r.keys[n],
        |i: int, key: Seq<Joined>| is_read_by(log, q, n, i, key),
        row,
    )
}

/// An event that a step reads under a key is a row of the step's table under that key.
pub proof fn lemma_table_has(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    n: int,
    i: int,
    key: Seq<Joined>,
) -> (row: Entry)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        is_search(x, s, r),
        0 <= n < stages(q).len(),
        0 <= i < log.events.len(),
        is_read_by(log, q, n, i, key),
    ensures
        x.tables[n].contains(row),
        x.tables.flatten().contains(row),
        all_of(x).contains(row),
        row.tuple == log.events[i],
        row.key == Shared::Is(key),
{
    let step = s.steps[n];
    let of = entries_in(s, r, step.table, r.keys[n]);
    let row = lemma_has_row(
        log,
        s,
        r,
        step.table,
        r.keys[n],
        |i: int, key: Seq<Joined>| is_read_by(log, q, n, i, key),
        i,
        key,
    );
    assert(crate::told::pending::rearranged(x.tables[n], of));
    vstd::seq_lib::to_multiset_contains(x.tables[n], row);
    vstd::seq_lib::to_multiset_contains(of, row);
    lemma_in_one(x.tables, row);
    lemma_in_both(x.tables.flatten(), x.until, row);
    row
}

/// A row of `until` is an event that `until` reads.
pub proof fn lemma_until_row(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    row: Entry,
) -> (i: int)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        is_search(x, s, r),
        x.until.contains(row),
    ensures
        q.until is Some,
        is_row_of(
            log,
            r,
            row,
            |i: int, key: Seq<Joined>| is_read_by_until(log, q, q.until->0, i, key),
            i,
        ),
        row.key matches Shared::Is(key) && is_read_by_until(log, q, q.until->0, i, key),
{
    let (table, _, _) = s.until->0;
    lemma_read_row(
        log,
        s,
        r,
        table,
        r.until,
        |i: int, key: Seq<Joined>| is_read_by_until(log, q, q.until->0, i, key),
        row,
    )
}

/// An event that `until` reads under a key is a row of `until` under that key.
pub proof fn lemma_until_has(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    i: int,
    key: Seq<Joined>,
) -> (row: Entry)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        is_search(x, s, r),
        q.until is Some,
        0 <= i < log.events.len(),
        is_read_by_until(log, q, q.until->0, i, key),
    ensures
        x.until.contains(row),
        all_of(x).contains(row),
        row.tuple == log.events[i],
        row.key == Shared::Is(key),
{
    let (table, _, _) = s.until->0;
    let row = lemma_has_row(
        log,
        s,
        r,
        table,
        r.until,
        |i: int, key: Seq<Joined>| is_read_by_until(log, q, q.until->0, i, key),
        i,
        key,
    );
    lemma_in_both(x.tables.flatten(), x.until, row);
    row
}

/// A row of a search is an event that is read.
proof fn lemma_of_search(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    row: Entry,
) -> (i: int)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        is_search(x, s, r),
        all_of(x).contains(row),
    ensures
        0 <= i < log.events.len(),
        row.tuple == log.events[i],
        row.who == who(row.tuple),
        read_of(r, row),
        row.key is Is,
        is_read_at_all(log, q, i),
{
    lemma_in_both(x.tables.flatten(), x.until, row);
    if x.tables.flatten().contains(row) {
        lemma_in_one(x.tables, row);
        let n = choose|n: int| 0 <= n < x.tables.len() && (#[trigger] x.tables[n]).contains(row);
        let i = lemma_table_row(log, q, s, r, x, n, row);
        assert(is_read_by(log, q, n, i, row.key->Is_0));
        i
    } else {
        let i = lemma_until_row(log, q, s, r, x, row);
        assert(is_read_by_until(log, q, q.until->0, i, row.key->Is_0));
        i
    }
}

/// Of events that are apart, a row is one.
pub proof fn lemma_event_of(log: Log, row: Entry, i: int)
    requires
        are_apart(log),
        0 <= i < log.events.len(),
        row.tuple == log.events[i],
    ensures
        event_of(log, row) == i,
{
    let j = event_of(log, row);
    assert(0 <= j < log.events.len() && log.events[j] == row.tuple);
    if i < j {
        assert(log.events[i].behind != log.events[j].behind);
    } else if j < i {
        assert(log.events[j].behind != log.events[i].behind);
    }
}

/// A row of a search is its event, which is read, with what that event's values give it.
pub proof fn lemma_search_row(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    row: Entry,
)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        is_search(x, s, r),
        are_apart(log),
        all_of(x).contains(row),
    ensures
        0 <= event_of(log, row) < log.events.len(),
        row.tuple == log.events[event_of(log, row)],
        row.who == Who::Events(row.tuple.behind),
        read_of(r, row),
        row.key is Is,
        is_read_at_all(log, q, event_of(log, row)),
{
    let i = lemma_of_search(log, q, s, r, x, row);
    lemma_event_of(log, row, i);
    assert(log.events[i].behind != Set::<opentide_semantics::value::Text>::empty());
}

/// A row that several tables have is the same in each: it is one event.
pub proof fn lemma_rows_agree(log: Log, q: Sequence, s: SequenceOf, r: Readings, x: Search)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        is_search(x, s, r),
        are_apart(log),
    ensures
        rows_agree(x),
{
    let all = all_of(x);
    assert forall|i: int, j: int|
        0 <= i < all.len() && 0 <= j < all.len() && (#[trigger] all[i]).who == (
        #[trigger] all[j]).who implies all[i].tuple == all[j].tuple by {
        let (a, b) = (all[i], all[j]);
        assert(all.contains(a) && all.contains(b));
        lemma_search_row(log, q, s, r, x, a);
        lemma_search_row(log, q, s, r, x, b);
        let (m, n) = (event_of(log, a), event_of(log, b));
        if m < n {
            assert(log.events[m].behind != log.events[n].behind);
        } else if n < m {
            assert(log.events[n].behind != log.events[m].behind);
        }
    }
}

} // verus!
