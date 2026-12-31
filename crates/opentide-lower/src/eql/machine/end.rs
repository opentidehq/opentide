//! At the end of an occurrence, the node finds nothing forbidden exactly where the meaning's missing
//! events rule nothing out.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::Sequence;
use opentide_semantics::keys::places;
use opentide_semantics::sequence::{
    Entry, Found, Search, SequenceOf, Shared, in_the_way, near, wanted_before,
};
use opentide_semantics::value::{Key as Joined, Value};
use opentide_semantics::words::{Edge, StepTies};
use vstd::prelude::*;

use super::keys::{is_key_of, lemma_key_of_step};
use super::rank::lemma_apart;
use super::rows::{lemma_event_of, lemma_in_both, lemma_in_one, lemma_table_has, lemma_table_row};
use super::slots::{lemma_event_alike, lemma_forbidden_slot, lemma_missing_step, lemma_positive};
use super::state::is_begun;
use super::step::{lemma_far, lemma_increasing, lemma_later, lemma_row_event};
use super::{at_of, event_of, events_of, is_set};
use crate::eql::meaning::sequences::{
    at_time, comes_before, has_leading, has_trailing, is_between, is_leading, is_missed,
    is_ruled_out, is_timed, is_trailing, positive, positives_before, span_of, steps,
};
use crate::eql::meaning::steps::{Log, time_of};
use crate::eql::mirrors::{is_beside, is_not_said, rows_before, stages};
use crate::told::pending::{Readings, all_of, each_before, lemma_ends, none_there};

verus! {

/// Whether a time is where a missing event is looked for, with `before` steps with an event
/// before it: before the first event and within `maxspan` of the last, after the last and
/// within it of the first, or between the two beside it.
spec fn lies(log: Log, q: Sequence, events: Seq<int>, before: int, at: int) -> bool {
    if before == 0 {
        &&& q.within matches Some(within) && at_time(log, events.last()) - span_of(within)->0 <= at
        &&& at < at_time(log, events[0])
    } else if before == events.len() {
        &&& at_time(log, events.last()) < at
        &&& q.within matches Some(within) && at <= at_time(log, events[0]) + span_of(within)->0
    } else {
        at_time(log, events[before - 1]) < at < at_time(log, events[before])
    }
}

/// The missing events rule out an occurrence just where one of them is where it is looked for.
proof fn lemma_ruled_by_one(log: Log, q: Sequence, values: Seq<Value>, events: Seq<int>)
    requires
        !is_not_said(log, q),
        events.len() == positive(q).len(),
        events.len() > 0,
        forall|at: int|
            0 <= at < steps(q).len() && (#[trigger] steps(q)[at]).missing ==> 0 <= positives_before(
                q,
                at,
            ) <= events.len(),
    ensures
        is_ruled_out(log, q, values, events) <==> exists|at: int, j: int| #[trigger]
            is_missed(log, q, at, values, j) && lies(
                log,
                q,
                events,
                positives_before(q, at),
                at_time(log, j),
            ),
{
    assert(!(has_leading(q) && has_trailing(q)));
    if is_ruled_out(log, q, values, events) {
        if is_between(log, q, values, events) {
        } else if exists|j: int| #[trigger] is_leading(log, q, values, events, j) {
            let j = choose|j: int| #[trigger] is_leading(log, q, values, events, j);
            let at = choose|at: int| #[trigger]
                is_missed(log, q, at, values, j) && positives_before(q, at) == 0;
            assert(lies(log, q, events, positives_before(q, at), at_time(log, j)));
        } else {
            let j = choose|j: int| #[trigger] is_trailing(log, q, values, events, j);
            let at = choose|at: int| #[trigger]
                is_missed(log, q, at, values, j) && positives_before(q, at) == positive(q).len();
            assert(lies(log, q, events, positives_before(q, at), at_time(log, j)));
        }
    }
    if exists|at: int, j: int| #[trigger]
        is_missed(log, q, at, values, j) && lies(
            log,
            q,
            events,
            positives_before(q, at),
            at_time(log, j),
        ) {
        let (at, j) = choose|at: int, j: int| #[trigger]
            is_missed(log, q, at, values, j) && lies(
                log,
                q,
                events,
                positives_before(q, at),
                at_time(log, j),
            );
        let k = positives_before(q, at);
        assert(steps(q)[at].missing);
        if k == 0 {
            assert(is_leading(log, q, values, events, j));
        } else if k == events.len() {
            assert(is_trailing(log, q, values, events, j));
        } else {
            assert(is_between(log, q, values, events));
        }
    }
}

/// Whole occurrences of a key go up in time.
proof fn lemma_times(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    found: Found,
    a: int,
    b: int,
)
    requires
        is_set(log, q, s, r, x, rank),
        each_before(x, found),
        forall|m: int| 0 <= m < found.len() ==> all_of(x).contains(#[trigger] found[m]),
        0 <= a <= b < found.len(),
    ensures
        at_time(log, event_of(log, found[a])) <= at_time(log, event_of(log, found[b])),
{
    lemma_increasing(log, q, s, r, x, rank, found, a, b);
    assert(all_of(x).contains(found[a]) && all_of(x).contains(found[b]));
    lemma_row_event(log, q, s, r, x, rank, found[a]);
    lemma_row_event(log, q, s, r, x, rank, found[b]);
    lemma_later(log, rank, at_of(log, rank, found[a]), at_of(log, rank, found[b]));
}

/// Whether a row of a forbidden step stands beside a whole occurrence, with `before_it` rows
/// before its place.
spec fn is_there(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    found: Found,
    slot: int,
    row: Entry,
    before_it: int,
) -> bool {
    &&& is_set(log, q, s, r, x, rank)
    &&& found.len() == positive(q).len()
    &&& found.len() > 0
    &&& each_before(x, found)
    &&& forall|m: int| 0 <= m < found.len() ==> all_of(x).contains(#[trigger] found[m])
    &&& 0 <= slot < x.slots.len()
    &&& x.slots[slot].forbid
    &&& 0 <= x.slots[slot].step < stages(q).len()
    &&& stages(q)[x.slots[slot].step].missing
    &&& before_it == rows_before(q, x.slots[slot].step)
    &&& before_it == wanted_before(x, slot, x.wanted.len()) + 1
    &&& 0 <= before_it <= found.len()
    &&& q.within matches Some(within) && span_of(within) is Some
    &&& all_of(x).contains(row)
    &&& row.key == found[0].key
}

/// A row of a forbidden step is in the way of an occurrence, and passes, just where its event
/// is where the missing event is looked for.
proof fn lemma_in_the_way(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    found: Found,
    slot: int,
    row: Entry,
    before_it: int,
)
    requires
        is_there(log, q, s, r, x, rank, found, slot, row, before_it),
    ensures
        in_the_way(x, slot, found, row) && (r.passes)(x.slots[slot].step, row, found) <==> lies(
            log,
            q,
            events_of(log, found),
            before_it,
            at_time(log, event_of(log, row)),
        ),
{
    lemma_passes_beside(log, q, s, r, x, rank, found, slot, row, before_it);
    if lies(log, q, events_of(log, found), before_it, at_time(log, event_of(log, row))) {
        lemma_lies_apart(log, q, s, r, x, rank, found, row, before_it);
    }
    lemma_way_timed(log, q, s, r, x, rank, found, row);
    if 0 < before_it < found.len() {
        lemma_way_between(log, q, s, r, x, rank, found, slot, row, before_it);
    } else {
        lemma_way_outside(log, q, s, r, x, rank, found, slot, row, before_it);
    }
}

/// The rows of an occurrence and one beside them have a time, and the first is no later than the
/// last.
proof fn lemma_way_timed(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    found: Found,
    row: Entry,
)
    requires
        is_set(log, q, s, r, x, rank),
        found.len() > 0,
        each_before(x, found),
        forall|m: int| 0 <= m < found.len() ==> all_of(x).contains(#[trigger] found[m]),
        all_of(x).contains(row),
    ensures
        is_timed(log, event_of(log, row)),
        forall|m: int| 0 <= m < found.len() ==> is_timed(log, event_of(log, #[trigger] found[m])),
        at_time(log, event_of(log, found[0])) <= at_time(
            log,
            event_of(log, found[found.len() - 1]),
        ),
{
    lemma_row_event(log, q, s, r, x, rank, row);
    assert forall|m: int| 0 <= m < found.len() implies is_timed(
        log,
        event_of(log, #[trigger] found[m]),
    ) by {
        assert(all_of(x).contains(found[m]));
        lemma_row_event(log, q, s, r, x, rank, found[m]);
    }
    lemma_times(log, q, s, r, x, rank, found, 0, found.len() - 1);
}

/// Such a row passes where it is at another time than the rows on both sides of its place, if
/// a tiebreaker could part them.
#[verifier::spinoff_prover]
proof fn lemma_passes_beside(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    found: Found,
    slot: int,
    row: Entry,
    before_it: int,
)
    requires
        is_there(log, q, s, r, x, rank, found, slot, row, before_it),
    ensures
        (r.passes)(x.slots[slot].step, row, found) <==> (log.tiebreaker is Some ==> {
            &&& 0 < before_it ==> at_time(log, event_of(log, row)) != at_time(
                log,
                event_of(log, found[before_it - 1]),
            )
            &&& before_it < found.len() ==> at_time(log, event_of(log, row)) != at_time(
                log,
                event_of(log, found[before_it]),
            )
        }),
{
    lemma_positive(log, q, s, r);
    lemma_row_event(log, q, s, r, x, rank, row);
    assert(time_of(log, row.tuple.row) == Some(at_time(log, event_of(log, row))));
    assert forall|m: int| 0 <= m < found.len() implies time_of(log, (#[trigger] found[m]).tuple.row)
        == Some(at_time(log, event_of(log, found[m]))) by {
        assert(all_of(x).contains(found[m]));
        lemma_row_event(log, q, s, r, x, rank, found[m]);
    }
    assert((r.passes)(x.slots[slot].step, row, found) <==> (log.tiebreaker is Some ==> is_beside(
        log,
        before_it,
        row,
        found,
    )));
}

/// Between two rows of the occurrence it is in the way where it comes after the one and before
/// the other.
#[verifier::spinoff_prover]
proof fn lemma_way_between(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    found: Found,
    slot: int,
    row: Entry,
    before_it: int,
)
    requires
        is_there(log, q, s, r, x, rank, found, slot, row, before_it),
        0 < before_it < found.len(),
    ensures
        in_the_way(x, slot, found, row) <==> {
            &&& forall|m: int| 0 <= m < found.len() ==> (#[trigger] found[m]).who != row.who
            &&& comes_before(log, event_of(log, found[before_it - 1]), event_of(log, row))
            &&& comes_before(log, event_of(log, row), event_of(log, found[before_it]))
        },
{
    lemma_positive(log, q, s, r);
    let (one, other) = (found[before_it - 1], found[before_it]);
    assert(all_of(x).contains(one) && all_of(x).contains(other));
    assert(x.seq.steps[x.slots[slot].step].ties == Some(StepTies::Apart));
    lemma_apart(log, q, s, r, x, one, row);
    lemma_apart(log, q, s, r, x, row, other);
}

/// Before the first or after the last it is in the way where it is so by the order, and no
/// farther than `maxspan` from the other end.
#[verifier::spinoff_prover]
proof fn lemma_way_outside(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    found: Found,
    slot: int,
    row: Entry,
    before_it: int,
)
    requires
        is_there(log, q, s, r, x, rank, found, slot, row, before_it),
        before_it == 0 || before_it == found.len(),
    ensures
        in_the_way(x, slot, found, row) <==> {
            let t = at_time(log, event_of(log, row));
            let span = span_of(q.within->0)->0;
            let last = found[found.len() - 1];
            &&& forall|m: int| 0 <= m < found.len() ==> (#[trigger] found[m]).who != row.who
            &&& if before_it == 0 {
                &&& comes_before(log, event_of(log, row), event_of(log, found[0]))
                &&& -span <= t - at_time(log, event_of(log, last)) <= span
            } else {
                &&& comes_before(log, event_of(log, last), event_of(log, row))
                &&& -span <= t - at_time(log, event_of(log, found[0])) <= span
            }
        },
{
    let count = found.len() as int;
    let span = span_of(q.within->0)->0;
    let t = at_time(log, event_of(log, row));
    let (first, last) = (found[0], found[count - 1]);
    lemma_positive(log, q, s, r);
    assert(all_of(x).contains(first) && all_of(x).contains(last));
    lemma_row_event(log, q, s, r, x, rank, row);
    lemma_row_event(log, q, s, r, x, rank, first);
    lemma_row_event(log, q, s, r, x, rank, last);
    assert(x.seq.steps[x.slots[slot].step].ties == Some(StepTies::Apart));
    assert(x.seq.within == Some(Value::Duration(span)));
    assert(x.seq.edge == Some(Edge::Stays));
    lemma_ends(x, s, r, found, StepTies::Apart);
    lemma_apart(log, q, s, r, x, row, first);
    lemma_apart(log, q, s, r, x, last, row);
    assert(opentide_semantics::sequence::before(x, StepTies::Apart, last, row)
        == opentide_semantics::sequence::before(
        x,
        StepTies::Apart,
        opentide_semantics::sequence::end_of(x, StepTies::Apart, found, true),
        row,
    )) by {
        reveal_with_fuel(places, 1);
    }
    lemma_far(at_time(log, event_of(log, last)), t, span);
    lemma_far(at_time(log, event_of(log, first)), t, span);
}

/// What lies in the way is of no other place than the occurrence's.
#[verifier::spinoff_prover]
proof fn lemma_lies_apart(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    found: Found,
    row: Entry,
    before_it: int,
)
    requires
        is_set(log, q, s, r, x, rank),
        found.len() > 0,
        each_before(x, found),
        forall|m: int| 0 <= m < found.len() ==> all_of(x).contains(#[trigger] found[m]),
        0 <= before_it <= found.len(),
        all_of(x).contains(row),
        lies(log, q, events_of(log, found), before_it, at_time(log, event_of(log, row))),
    ensures
        forall|m: int| 0 <= m < found.len() ==> (#[trigger] found[m]).who != row.who,
{
    let count = found.len() as int;
    let events = events_of(log, found);
    let k = before_it;
    let t = at_time(log, event_of(log, row));
    lemma_row_event(log, q, s, r, x, rank, row);
    assert forall|m: int| 0 <= m < count implies (#[trigger] found[m]).who != row.who by {
        assert(all_of(x).contains(found[m]));
        lemma_row_event(log, q, s, r, x, rank, found[m]);
        lemma_times(log, q, s, r, x, rank, found, 0, m);
        lemma_times(log, q, s, r, x, rank, found, m, count - 1);
        if 0 < k < count {
            if m < k {
                lemma_times(log, q, s, r, x, rank, found, m, k - 1);
            } else {
                lemma_times(log, q, s, r, x, rank, found, k, m);
            }
        }
        assert(events[m] == event_of(log, found[m]));
        assert(at_time(log, event_of(log, found[m])) != t);
        super::step::lemma_same_place(log, q, s, r, x, rank, found[m], row);
    }
}

/// What the two rule out of a whole occurrence.
pub proof fn lemma_ruled(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    key: Seq<Joined>,
    values: Seq<Value>,
    found: Found,
)
    requires
        is_set(log, q, s, r, x, rank),
        is_key_of(log, q, key, values),
        found.len() == positive(q).len(),
        is_begun(log, x, rank, Shared::Is(key), found, rank.len() as int),
    ensures
        none_there(x, r, found, x.slots.len()) <==> !is_ruled_out(
            log,
            q,
            values,
            events_of(log, found),
        ),
{
    let events = events_of(log, found);
    lemma_positive(log, q, s, r);
    assert forall|at: int| 0 <= at < steps(q).len() && (#[trigger] steps(q)[at]).missing implies 0
        <= positives_before(q, at) <= found.len() by {
        let slot = lemma_missing_step(log, q, s, r, x, at);
        lemma_wanted_before(x, slot, x.wanted.len());
    }
    lemma_ruled_by_one(log, q, values, events);
    if is_ruled_out(log, q, values, events) {
        let (at, j) = choose|at: int, j: int| #[trigger]
            is_missed(log, q, at, values, j) && lies(
                log,
                q,
                events,
                positives_before(q, at),
                at_time(log, j),
            );
        lemma_one_in_the_way(log, q, s, r, x, rank, key, values, found, at, j);
    }
    if !none_there(x, r, found, x.slots.len()) {
        let (slot, i) = choose|slot: int, i: int|
            #![trigger in_the_way(x, slot, found, x.tables[x.slots[slot].step][i])]
            0 <= slot < x.slots.len() && x.slots[slot].forbid && 0 <= i
                < x.tables[x.slots[slot].step].len() && in_the_way(
                x,
                slot,
                found,
                x.tables[x.slots[slot].step][i],
            ) && (r.passes)(x.slots[slot].step, x.tables[x.slots[slot].step][i], found);
        lemma_missed_in_the_way(log, q, s, r, x, rank, key, values, found, slot, i);
    }
}

/// How many wanted slots stand before a slot, less one, is a number of the wanted.
proof fn lemma_wanted_before(x: Search, slot: int, n: nat)
    ensures
        -1 <= wanted_before(x, slot, n) < n,
    decreases n,
{
    if n > 0 {
        lemma_wanted_before(x, slot, (n - 1) as nat);
    }
}

/// A missing event where it is looked for has a row that is in the way.
proof fn lemma_one_in_the_way(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    key: Seq<Joined>,
    values: Seq<Value>,
    found: Found,
    at: int,
    j: int,
)
    requires
        is_set(log, q, s, r, x, rank),
        is_key_of(log, q, key, values),
        found.len() == positive(q).len(),
        is_begun(log, x, rank, Shared::Is(key), found, rank.len() as int),
        is_missed(log, q, at, values, j),
        lies(log, q, events_of(log, found), positives_before(q, at), at_time(log, j)),
    ensures
        !none_there(x, r, found, x.slots.len()),
{
    lemma_positive(log, q, s, r);
    assert(steps(q)[at].missing);
    let slot = lemma_missing_step(log, q, s, r, x, at);
    lemma_wanted_before(x, slot, x.wanted.len());
    let step = x.slots[slot].step;
    let term = stages(q)[step];
    let row_at = crate::eql::meaning::sequences::row_of(log, j);
    lemma_event_alike(log, q, steps(q)[at], term, row_at);
    assert(term.missing && term.by@ == steps(q)[at].by@);
    lemma_key_of_step(log, q, key, values, step, j);
    let row = lemma_table_has(log, q, s, r, x, step, j, key);
    lemma_event_of(log, row, j);
    assert(found[0].key == Shared::Is(key)) by {
        assert(all_of(x).contains(found[0]));
    }
    assert forall|m: int| 0 <= m < found.len() implies all_of(x).contains(#[trigger] found[m]) by {}
    assert(!crate::eql::meaning::sequences::is_refused(log, q));
    lemma_in_the_way(log, q, s, r, x, rank, found, slot, row, positives_before(q, at));
    let table = x.tables[step];
    let i = choose|i: int| 0 <= i < table.len() && table[i] == row;
    assert(in_the_way(x, slot, found, x.tables[x.slots[slot].step][i]));
}

/// A row that is in the way is of a missing event where it is looked for.
proof fn lemma_missed_in_the_way(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    key: Seq<Joined>,
    values: Seq<Value>,
    found: Found,
    slot: int,
    i: int,
)
    requires
        is_set(log, q, s, r, x, rank),
        is_key_of(log, q, key, values),
        found.len() == positive(q).len(),
        is_begun(log, x, rank, Shared::Is(key), found, rank.len() as int),
        0 <= slot < x.slots.len(),
        x.slots[slot].forbid,
        0 <= i < x.tables[x.slots[slot].step].len(),
        in_the_way(x, slot, found, x.tables[x.slots[slot].step][i]),
        (r.passes)(x.slots[slot].step, x.tables[x.slots[slot].step][i], found),
    ensures
        exists|at: int, j: int| #[trigger]
            is_missed(log, q, at, values, j) && lies(
                log,
                q,
                events_of(log, found),
                positives_before(q, at),
                at_time(log, j),
            ),
{
    lemma_positive(log, q, s, r);
    let at = lemma_forbidden_slot(log, q, s, r, x, slot);
    lemma_wanted_before(x, slot, x.wanted.len());
    let step = x.slots[slot].step;
    let row = x.tables[step][i];
    assert(x.tables[step].contains(row));
    let j = lemma_table_row(log, q, s, r, x, step, row);
    assert(found[0].key == Shared::Is(key)) by {
        assert(all_of(x).contains(found[0]));
    }
    assert(row.key == Shared::Is(key));
    lemma_key_of_step(log, q, key, values, step, j);
    lemma_in_one(x.tables, row);
    lemma_in_both(x.tables.flatten(), x.until, row);
    lemma_event_of(log, row, j);
    let row_at = crate::eql::meaning::sequences::row_of(log, j);
    lemma_event_alike(log, q, steps(q)[at], stages(q)[step], row_at);
    assert(steps(q)[at].missing && stages(q)[step].by@ == steps(q)[at].by@);
    assert forall|m: int| 0 <= m < found.len() implies all_of(x).contains(#[trigger] found[m]) by {}
    assert(!crate::eql::meaning::sequences::is_refused(log, q));
    lemma_in_the_way(log, q, s, r, x, rank, found, slot, row, positives_before(q, at));
    assert(is_missed(log, q, at, values, j));
}

} // verus!
