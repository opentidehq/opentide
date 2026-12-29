//! Key by key, the machine of the node keeps step with the machine of the meaning.
//!
//! The two differ in three ways. An `until` empties what waits in the meaning, while the node goes
//! on and drops the whole occurrence at the end: so the node may hold a stage that the meaning no
//! longer has, one that an `until` has passed since its first row. The node rules out what is
//! missing as an occurrence ends, the meaning at the end of all. And the node reads the rows of
//! one key, the meaning every event.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::Sequence;
use opentide_semantics::sequence::{Entry, Found, Search, SequenceOf, Shared};
use opentide_semantics::value::{Key as Joined, Value};
use vstd::prelude::*;

use super::advance::lemma_advanced;
use super::keys::is_key_of;
use super::rank::lemma_place_of;
use super::rows::{lemma_in_both, lemma_search_row};
use super::waits::{lemma_finished, lemma_waits};
use super::{at_of, event_of, events_of, is_set};
use crate::eql::meaning::sequences::{is_start, is_until, positive, run, stepped};
use crate::eql::meaning::steps::Log;
use crate::told::pending::{
    Held, Readings, all_of, each_before, gone_through, lemma_read_in_order, none_there, of_key,
    read_in_order,
};

verus! {

/// The rows of a key that the node has read when the meaning has read the first `n` places.
pub open spec fn rows_to(log: Log, x: Search, rank: Seq<int>, k: Shared, n: int) -> Seq<Entry> {
    of_key(read_in_order(x), k).filter(|row: Entry| at_of(log, rank, row) < n)
}

/// Whether an `until` of the key stands from the first of some rows to before the place `n`.
pub open spec fn is_doomed(
    log: Log,
    q: Sequence,
    rank: Seq<int>,
    values: Seq<Value>,
    found: Found,
    n: int,
) -> bool {
    exists|u: int|
        at_of(log, rank, found[0]) <= u < n && #[trigger] is_until(log, q, rank, values, u)
}

/// Whether some rows are an occurrence of a key as far as it goes: rows of the key, of events
/// before the place `n`, each before the next.
pub open spec fn is_begun(
    log: Log,
    x: Search,
    rank: Seq<int>,
    k: Shared,
    found: Found,
    n: int,
) -> bool {
    &&& found.len() > 0
    &&& each_before(x, found)
    &&& forall|m: int|
        0 <= m < found.len() ==> {
            &&& all_of(x).contains(#[trigger] found[m])
            &&& found[m].key == k
            &&& at_of(log, rank, found[m]) < n
        }
}

/// What waits, after `n` places. What waits at a stage began with an event of the first step.
/// At each stage but the last: what the meaning holds, the node
/// holds; and what the node holds is what the meaning holds, or an `until` has passed it and the
/// meaning holds nothing there. A higher stage began before a lower one, so what an `until` has
/// passed never stands above what it has not.
pub open spec fn tracks(
    log: Log,
    q: Sequence,
    x: Search,
    rank: Seq<int>,
    values: Seq<Value>,
    k: Shared,
    held: Held,
    waiting: Seq<Option<Seq<int>>>,
    n: int,
) -> bool {
    &&& waiting.len() == positive(q).len() - 1
    &&& forall|j: int| #[trigger]
        held.contains_key(j) ==> {
            &&& 0 <= j < positive(q).len() - 1
            &&& held[j].len() == j + 1
            &&& is_begun(log, x, rank, k, held[j], n)
            &&& is_start(log, q, event_of(log, held[j][0]))
        }
    &&& forall|j: int|
        0 <= j < waiting.len() ==> match #[trigger] waiting[j] {
            Some(events) => held.contains_key(j) && events == events_of(log, held[j]) && !is_doomed(
                log,
                q,
                rank,
                values,
                held[j],
                n,
            ),
            None => held.contains_key(j) ==> is_doomed(log, q, rank, values, held[j], n),
        }
    &&& forall|i: int, j: int|
        i < j && #[trigger] held.contains_key(i) && #[trigger] held.contains_key(j) ==> at_of(
            log,
            rank,
            held[j][0],
        ) < at_of(log, rank, held[i][0])
}

/// What is finished, after `n` places: `ended` are the occurrences that no `until` cuts. The
/// meaning has found all of them, and the node those that no missing event rules out.
pub open spec fn tracks_found(
    log: Log,
    q: Sequence,
    x: Search,
    r: Readings,
    rank: Seq<int>,
    k: Shared,
    ended: Seq<Found>,
    done: Seq<Found>,
    found: Seq<Seq<int>>,
    n: int,
) -> bool {
    &&& found == ended.map_values(|f: Found| events_of(log, f))
    &&& done == ended.filter(|f: Found| none_there(x, r, f, x.slots.len()))
    &&& forall|a: int|
        0 <= a < ended.len() ==> (#[trigger] ended[a]).len() == positive(q).len() && is_begun(
            log,
            x,
            rank,
            k,
            ended[a],
            n,
        )
    &&& forall|a: int, b: int|
        0 <= a < b < ended.len() ==> at_of(log, rank, (#[trigger] ended[a]).last()) < at_of(
            log,
            rank,
            (#[trigger] ended[b]).last(),
        )
}

/// The two machines after `n` places.
pub proof fn lemma_run(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    key: Seq<Joined>,
    values: Seq<Value>,
    n: nat,
) -> (ended: Seq<Found>)
    requires
        is_set(log, q, s, r, x, rank),
        is_key_of(log, q, key, values),
        n <= rank.len(),
    ensures
        ({
            let (held, done) = gone_through(x, r, rows_to(log, x, rank, Shared::Is(key), n as int));
            let machine = run(log, q, rank, values, n);
            &&& tracks(log, q, x, rank, values, Shared::Is(key), held, machine.waiting, n as int)
            &&& tracks_found(
                log,
                q,
                x,
                r,
                rank,
                Shared::Is(key),
                ended,
                done,
                machine.found,
                n as int,
            )
        }),
    decreases n,
{
    let k = Shared::Is(key);
    let count = positive(q).len();
    assert(!crate::eql::meaning::sequences::is_refused(log, q));
    if n == 0 {
        lemma_no_rows_yet(log, q, s, r, x, rank, k);
        let ended = Seq::<Found>::empty();
        assert(run(log, q, rank, values, 0).found =~= ended.map_values(
            |f: Found| events_of(log, f),
        ));
        lemma_filter_none(ended, |f: Found| none_there(x, r, f, x.slots.len()));
        ended
    } else {
        let m = n - 1;
        let ended = lemma_run(log, q, s, r, x, rank, key, values, m as nat);
        let (held, done) = gone_through(x, r, rows_to(log, x, rank, k, m as int));
        let machine = run(log, q, rank, values, m as nat);
        let gets = lemma_advanced(log, q, s, r, x, rank, key, values, machine.waiting, m as int);
        let (after, done_after) = gone_through(x, r, rows_to(log, x, rank, k, m + 1));
        lemma_waits(
            log,
            q,
            s,
            r,
            x,
            rank,
            values,
            k,
            held,
            done,
            after,
            done_after,
            gets,
            machine,
            m as int,
        );
        assert(m + 1 == n as int);
        assert(run(log, q, rank, values, n) == stepped(log, q, rank, values, machine, m as int));
        lemma_finished(
            log,
            q,
            s,
            r,
            x,
            rank,
            key,
            values,
            held,
            done,
            after,
            done_after,
            gets,
            machine,
            ended,
            m as int,
        )
    }
}

/// Before the first place no row has been read.
proof fn lemma_no_rows_yet(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    k: Shared,
)
    requires
        is_set(log, q, s, r, x, rank),
    ensures
        gone_through(x, r, rows_to(log, x, rank, k, 0)) == (
            Map::<int, Found>::empty(),
            Seq::<Found>::empty(),
        ),
{
    let rows = of_key(read_in_order(x), k);
    assert forall|i: int| 0 <= i < rows.len() implies !(at_of(log, rank, #[trigger] rows[i])
        < 0) by {
        assert(rows.contains(rows[i]));
        lemma_read_row(log, q, s, r, x, rank, k, rows[i]);
    }
    lemma_filter_none(rows, |row: Entry| at_of(log, rank, row) < 0);
}

/// A filter that none passes keeps none.
proof fn lemma_filter_none<T>(of: Seq<T>, keep: spec_fn(T) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> !keep(#[trigger] of[i]),
    ensures
        of.filter(keep) == Seq::<T>::empty(),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        assert forall|i: int| 0 <= i < of.drop_last().len() implies !keep(
            #[trigger] of.drop_last()[i],
        ) by {
            assert(of.drop_last()[i] == of[i]);
        }
        lemma_filter_none(of.drop_last(), keep);
        assert(!keep(of[of.len() - 1]));
    }
}

/// After all places the node has read all rows of the key.
pub proof fn lemma_rows_to_all(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    k: Shared,
)
    requires
        is_set(log, q, s, r, x, rank),
    ensures
        rows_to(log, x, rank, k, rank.len() as int) == of_key(read_in_order(x), k),
{
    let rows = of_key(read_in_order(x), k);
    assert forall|i: int| 0 <= i < rows.len() implies at_of(log, rank, #[trigger] rows[i])
        < rank.len() by {
        lemma_read_row(log, q, s, r, x, rank, k, rows[i]);
    }
    lemma_keeps_all(rows, |row: Entry| at_of(log, rank, row) < rank.len() as int);
}

/// A row that is read for a key is a row of the search, of an event that has its place.
pub proof fn lemma_read_row(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    k: Shared,
    row: Entry,
)
    requires
        is_set(log, q, s, r, x, rank),
        of_key(read_in_order(x), k).contains(row),
    ensures
        all_of(x).contains(row),
        row.key == k,
        0 <= at_of(log, rank, row) < rank.len(),
        rank[at_of(log, rank, row)] == event_of(log, row),
        0 <= event_of(log, row) < log.events.len(),
        row.tuple == log.events[event_of(log, row)],
{
    let all = read_in_order(x);
    all.lemma_filter_contains_rev(|e: Entry| e.key == k, row);
    let i = choose|i: int| 0 <= i < all.len() && all[i] == row;
    lemma_read_in_order(x);
    assert(x.tables.flatten().contains(all[i]));
    lemma_in_both(x.tables.flatten(), x.until, row);
    lemma_search_row(log, q, s, r, x, row);
    lemma_place_of(log, rank, event_of(log, row));
}

/// Where rows stand at places that go up, reading one place more adds the row that stands
/// there, if one does.
pub proof fn lemma_one_place_more(of: Seq<Entry>, at: spec_fn(Entry) -> int, n: int)
    requires
        forall|i: int, j: int|
            0 <= i < j < of.len() ==> at(#[trigger] of[i]) < at(#[trigger] of[j]),
    ensures
        forall|row: Entry|
            #![trigger of.contains(row)]
            of.contains(row) && at(row) == n ==> of.filter(|e: Entry| at(e) < n + 1) == of.filter(
                |e: Entry| at(e) < n,
            ).push(row),
        (forall|row: Entry| #[trigger] of.contains(row) ==> at(row) != n) ==> of.filter(
            |e: Entry| at(e) < n + 1,
        ) == of.filter(|e: Entry| at(e) < n),
    decreases of.len(),
{
    let below = |e: Entry| at(e) < n;
    let upto = |e: Entry| at(e) < n + 1;
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        let last = of.last();
        assert(of == rest.push(last));
        assert forall|i: int, j: int| 0 <= i < j < rest.len() implies at(#[trigger] rest[i]) < at(
            #[trigger] rest[j],
        ) by {
            assert(rest[i] == of[i] && rest[j] == of[j]);
        }
        lemma_one_place_more(rest, at, n);
        assert forall|i: int| 0 <= i < rest.len() implies at(#[trigger] rest[i]) < at(last) by {
            assert(rest[i] == of[i] && last == of[of.len() - 1]);
        }
        assert forall|row: Entry| #[trigger] of.contains(row) && row != last implies rest.contains(
            row,
        ) && at(row) < at(last) by {
            let i = choose|i: int| 0 <= i < of.len() && of[i] == row;
            assert(rest[i] == row);
        }
        assert forall|row: Entry| #[trigger] rest.contains(row) implies of.contains(row) by {
            let i = choose|i: int| 0 <= i < rest.len() && rest[i] == row;
            assert(of[i] == row);
        }
        assert(of.contains(last)) by {
            assert(of[of.len() - 1] == last);
        }
        if at(last) <= n {
            assert forall|i: int| 0 <= i < rest.len() implies below(#[trigger] rest[i]) && upto(
                rest[i],
            ) by {}
            lemma_keeps_all(rest, below);
            lemma_keeps_all(rest, upto);
        }
        assert forall|row: Entry|
            #![trigger of.contains(row)]
            of.contains(row) && at(row) == n implies of.filter(upto) == of.filter(below).push(
            row,
        ) by {
            if row != last {
                assert(rest.contains(row));
                assert(at(last) > n);
            }
        }
    }
}

/// A filter that every one passes keeps them all.
proof fn lemma_keeps_all<T>(of: Seq<T>, keep: spec_fn(T) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> keep(#[trigger] of[i]),
    ensures
        of.filter(keep) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        assert forall|i: int| 0 <= i < of.drop_last().len() implies keep(
            #[trigger] of.drop_last()[i],
        ) by {
            assert(of.drop_last()[i] == of[i]);
        }
        lemma_keeps_all(of.drop_last(), keep);
        assert(keep(of[of.len() - 1]));
        assert(of.drop_last().push(of.last()) == of);
    }
}

} // verus!
