//! What the event at one place is to the rows of a key: the row that the node reads of it, what
//! the node asks of that row, and when an `until` cuts what ends there.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::Sequence;
use opentide_semantics::nodes::far;
use opentide_semantics::number::fraction;
use opentide_semantics::sequence::{
    Entry, Found, Search, SequenceOf, Shared, Who, at_slot, cut_off, extends, near,
};
use opentide_semantics::value::{Key as Joined, Value, one};
use opentide_semantics::words::Edge;
use vstd::prelude::*;

use super::keys::{is_key_of, lemma_key_of_step, lemma_key_of_until};
use super::rank::{lemma_not_before_itself, lemma_place_of, lemma_stands};
use super::rows::{
    lemma_event_of, lemma_in_both, lemma_search_row, lemma_table_has, lemma_table_row,
    lemma_until_has, lemma_until_row,
};
use super::slots::{lemma_of_step, lemma_positive, lemma_read_is_asked, stage_of};
use super::{at_of, event_of, is_set};
use crate::eql::meaning::sequences::{
    all_terms, at_time, comes_before, holds, is_one_moment, is_start, is_timed, is_until,
    is_without_tiebreaker, positive, row_of, span_of,
};
use crate::eql::meaning::steps::{Log, field_of, is_event_of, time_of};
use crate::eql::mirrors::{has_tied_starts, is_read_at_all, is_told, mirrors, stages};
use crate::told::pending::{
    Readings, all_of, each_before, lemma_at_slot, lemma_ends, lemma_read_in_order, of_key,
    read_in_order,
};
use crate::told::there;

verus! {

/// What every row of the search is: a row of an event, which has its place and its time.
pub proof fn lemma_row_event(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    row: Entry,
)
    requires
        is_set(log, q, s, r, x, rank),
        all_of(x).contains(row),
    ensures
        0 <= at_of(log, rank, row) < rank.len(),
        rank[at_of(log, rank, row)] == event_of(log, row),
        0 <= event_of(log, row) < log.events.len(),
        row.tuple == log.events[event_of(log, row)],
        row.who == Who::Events(row.tuple.behind),
        is_read_at_all(log, q, event_of(log, row)),
        is_timed(log, event_of(log, row)),
        row.at == Value::Time(at_time(log, event_of(log, row))),
        log.tiebreaker matches Some(field) ==> there(field_of(log, field, row.tuple.row)),
{
    lemma_search_row(log, q, s, r, x, row);
    let i = event_of(log, row);
    lemma_place_of(log, rank, i);
    let m = lemma_read_is_asked(log, q, i);
    assert(row_of(log, i) == row.tuple.row);
    assert((r.order[0])(row.tuple.row) == field_of(log, log.timestamp, row.tuple.row));
    assert(time_of(log, row.tuple.row) is Some);
    assert(row.at == one(Value::Time(at_time(log, i))));
    if let Some(field) = log.tiebreaker {
        assert(is_event_of(log, q.by@, all_terms(q)[m], row_of(log, i)));
        assert(there(field_of(log, field, row_of(log, i))));
    }
}

/// Two rows are of one event when they stand at one place, and then are alike.
pub proof fn lemma_same_place(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    a: Entry,
    b: Entry,
)
    requires
        is_set(log, q, s, r, x, rank),
        all_of(x).contains(a),
        all_of(x).contains(b),
    ensures
        a.who == b.who <==> at_of(log, rank, a) == at_of(log, rank, b),
        a.who == b.who ==> a.tuple == b.tuple && a.at == b.at,
{
    lemma_row_event(log, q, s, r, x, rank, a);
    lemma_row_event(log, q, s, r, x, rank, b);
    let (i, j) = (event_of(log, a), event_of(log, b));
    if a.who == b.who {
        assert(a.tuple.behind == b.tuple.behind);
        if i < j {
            assert(log.events[i].behind != log.events[j].behind);
        } else if j < i {
            assert(log.events[j].behind != log.events[i].behind);
        }
    }
    if at_of(log, rank, a) == at_of(log, rank, b) {
        assert(i == j);
    }
}

/// An event later in the order is no earlier in time.
pub proof fn lemma_later(log: Log, rank: Seq<int>, a: int, b: int)
    requires
        crate::eql::meaning::sequences::is_rank(log, rank),
        0 <= a <= b < rank.len(),
        is_timed(log, rank[a]),
        is_timed(log, rank[b]),
    ensures
        at_time(log, rank[a]) <= at_time(log, rank[b]),
{
    if a < b {
        assert(!comes_before(log, rank[b], rank[a]));
    }
}

/// The node reads, for a wanted slot, a row of the event at a place just where the event is one
/// of the step for the key.
pub proof fn lemma_slot_holds(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    key: Seq<Joined>,
    values: Seq<Value>,
    row: Entry,
    w: int,
)
    requires
        is_set(log, q, s, r, x, rank),
        is_key_of(log, q, key, values),
        all_of(x).contains(row),
        row.key == Shared::Is(key),
        0 <= w < positive(q).len(),
    ensures
        at_slot(x, row, w) is Some <==> holds(log, q, w, rank[at_of(log, rank, row)], values),
        at_slot(x, row, w) matches Some(own) ==> {
            &&& all_of(x).contains(own)
            &&& own.key == Shared::Is(key)
            &&& own.who == row.who
            &&& at_of(log, rank, own) == at_of(log, rank, row)
            &&& event_of(log, own) == rank[at_of(log, rank, row)]
            &&& x.slots[x.wanted[w]].step == stage_of(s, w)
        },
{
    lemma_positive(log, q, s, r);
    let stage = stage_of(s, w);
    assert(0 <= stage < stages(q).len());
    lemma_at_slot(x, s, r, row, w);
    assert(x.slots[x.wanted[w]].step == stage);
    lemma_row_event(log, q, s, r, x, rank, row);
    let i = event_of(log, row);
    assert(rank[at_of(log, rank, row)] == i);
    lemma_of_step(log, q, s, r, w, row_of(log, i));
    assert(positive(q)[w].by@ == stages(q)[stage].by@);
    lemma_key_of_step(log, q, key, values, stage, i);
    let table = x.tables[stage];
    if let Some(own) = at_slot(x, row, w) {
        lemma_row_event(log, q, s, r, x, rank, own);
        lemma_same_place(log, q, s, r, x, rank, own, row);
        let j = lemma_table_row(log, q, s, r, x, stage, own);
        lemma_event_of(log, own, j);
        lemma_event_of(log, own, i);
    }
    if holds(log, q, w, i, values) {
        let found = lemma_table_has(log, q, s, r, x, stage, i, key);
        lemma_event_of(log, found, i);
        lemma_row_event(log, q, s, r, x, rank, found);
        lemma_same_place(log, q, s, r, x, rank, found, row);
        let at = choose|at: int| 0 <= at < table.len() && table[at] == found;
        assert(table[at].who == row.who && table[at].key == row.key);
    }
}

/// An event of a step for the key is read as a row of that key at its place.
pub proof fn lemma_holds_has_row(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    key: Seq<Joined>,
    values: Seq<Value>,
    w: int,
    n: int,
) -> (row: Entry)
    requires
        is_set(log, q, s, r, x, rank),
        is_key_of(log, q, key, values),
        0 <= w < positive(q).len(),
        0 <= n < rank.len(),
        holds(log, q, w, rank[n], values),
    ensures
        of_key(read_in_order(x), Shared::Is(key)).contains(row),
        at_of(log, rank, row) == n,
{
    lemma_positive(log, q, s, r);
    let stage = stage_of(s, w);
    assert(0 <= stage < stages(q).len());
    let i = rank[n];
    lemma_of_step(log, q, s, r, w, row_of(log, i));
    assert(positive(q)[w].by@ == stages(q)[stage].by@);
    lemma_key_of_step(log, q, key, values, stage, i);
    let found = lemma_table_has(log, q, s, r, x, stage, i, key);
    lemma_event_of(log, found, i);
    lemma_read_has(log, q, s, r, x, rank, found, n)
}

/// A row of a step's table is read, by one of its rows with the same key and place.
proof fn lemma_read_has(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    found: Entry,
    n: int,
) -> (row: Entry)
    requires
        is_set(log, q, s, r, x, rank),
        x.tables.flatten().contains(found),
        all_of(x).contains(found),
        0 <= n < rank.len(),
        event_of(log, found) == rank[n],
    ensures
        of_key(read_in_order(x), found.key).contains(row),
        at_of(log, rank, row) == n,
{
    lemma_row_event(log, q, s, r, x, rank, found);
    assert(at_of(log, rank, found) == n) by {
        assert(rank[at_of(log, rank, found)] == rank[n]);
    }
    lemma_read_in_order(x);
    let all = read_in_order(x);
    let at = choose|at: int|
        0 <= at < all.len() && (#[trigger] all[at]).who == found.who && all[at].key == found.key;
    let row = all[at];
    assert(x.tables.flatten().contains(all[at]));
    lemma_in_both(x.tables.flatten(), x.until, row);
    lemma_same_place(log, q, s, r, x, rank, row, found);
    all.lemma_filter_contains(|e: Entry| e.key == found.key, at);
    row
}

/// Whether the event is within `maxspan` of the first event of what it would follow.
pub open spec fn in_span(log: Log, q: Sequence, first: Entry, i: int) -> bool {
    q.within matches Some(within) ==> at_time(log, i) - at_time(log, event_of(log, first))
        <= span_of(within)->0
}

/// Each of some rows that stand each before the next is at an earlier place than the next.
pub proof fn lemma_increasing(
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
        at_of(log, rank, found[a]) <= at_of(log, rank, found[b]),
        a < b ==> at_of(log, rank, found[a]) < at_of(log, rank, found[b]),
    decreases b - a,
{
    if a < b {
        lemma_increasing(log, q, s, r, x, rank, found, a, b - 1);
        let (one, next) = (found[b - 1], found[b]);
        assert(all_of(x).contains(one) && all_of(x).contains(next));
        lemma_stands(log, q, s, r, x, rank, one, next);
    }
}

/// The node takes a row of a later event after some rows just where it is within `maxspan` of
/// the first.
pub proof fn lemma_extends(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    found: Found,
    own: Entry,
)
    requires
        is_set(log, q, s, r, x, rank),
        each_before(x, found),
        0 < found.len() < positive(q).len(),
        forall|m: int|
            0 <= m < found.len() ==> {
                &&& all_of(x).contains(#[trigger] found[m])
                &&& found[m].key == own.key
                &&& at_of(log, rank, found[m]) < at_of(log, rank, own)
            },
        all_of(x).contains(own),
    ensures
        extends(x, found, own) <==> in_span(log, q, found[0], event_of(log, own)),
{
    let n = found.len() as int;
    lemma_positive(log, q, s, r);
    assert(x.wanted[n] == crate::told::pending::wanted_of(s)[n]);
    let slot = x.slots[x.wanted[n]];
    assert(slot.step == stage_of(s, n));
    assert(0 <= stage_of(s, n) < stages(q).len());
    let step = x.seq.steps[slot.step];
    assert(step.within is None);
    let last = found[n - 1];
    assert(all_of(x).contains(last));
    lemma_stands(log, q, s, r, x, rank, last, own);
    lemma_row_event(log, q, s, r, x, rank, own);
    assert forall|m: int| 0 <= m < n implies (#[trigger] found[m]).who != own.who && (near(
        found[m],
        own,
        x.seq.within,
        x.seq.edge,
    ) <==> in_span(log, q, found[m], event_of(log, own))) by {
        let other = found[m];
        lemma_same_place(log, q, s, r, x, rank, other, own);
        lemma_near(log, q, s, r, x, rank, other, own);
    }
    assert forall|m: int| 0 <= m < n && in_span(log, q, found[0], event_of(log, own)) implies (
    #[trigger] found[m]).who != own.who && near(found[m], own, x.seq.within, x.seq.edge) by {
        lemma_increasing(log, q, s, r, x, rank, found, 0, m);
        assert(all_of(x).contains(found[0]) && all_of(x).contains(found[m]));
        lemma_row_event(log, q, s, r, x, rank, found[0]);
        lemma_row_event(log, q, s, r, x, rank, found[m]);
        lemma_later(log, rank, at_of(log, rank, found[0]), at_of(log, rank, found[m]));
    }
    if extends(x, found, own) {
        assert(near(found[0], own, x.seq.within, x.seq.edge));
    }
}

/// A row is near a later one just where the later one is within `maxspan` of it.
proof fn lemma_near(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    first: Entry,
    own: Entry,
)
    requires
        is_set(log, q, s, r, x, rank),
        all_of(x).contains(first),
        all_of(x).contains(own),
        at_of(log, rank, first) < at_of(log, rank, own),
    ensures
        near(first, own, x.seq.within, x.seq.edge) <==> in_span(log, q, first, event_of(log, own)),
{
    lemma_row_event(log, q, s, r, x, rank, first);
    lemma_row_event(log, q, s, r, x, rank, own);
    lemma_later(log, rank, at_of(log, rank, first), at_of(log, rank, own));
    let (i, j) = (event_of(log, first), event_of(log, own));
    assert(first.at == Value::Time(at_time(log, i)));
    assert(own.at == Value::Time(at_time(log, j)));
    if let Some(within) = q.within {
        let span = span_of(within)->0;
        assert(x.seq.within == Some(Value::Duration(span)));
        assert(x.seq.edge == Some(Edge::Stays));
        lemma_far(at_time(log, i), at_time(log, j), span);
    } else {
        assert(x.seq.within is None);
    }
}

/// A time is past a span from another just where more than the span lies between them.
pub proof fn lemma_far(a: int, b: int, span: int)
    ensures
        far(Value::Time(a), Value::Time(b), Some(Value::Duration(span)), Some(Edge::Stays)) <==> b
            - a > span && a <= b || a - b > span && b < a,
{
    let (one_a, one_b) = (Value::Time(a), Value::Time(b));
    assert(one(one_a) == one_a && one(one_b) == one_b);
    assert(one(Value::Duration(span)) == Value::Duration(span));
    assert(fraction(Value::Duration(span)) == (span, 1int));
}

/// A row of a wanted step passes what the node asks of it, after rows of the search.
pub proof fn lemma_passes(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    found: Found,
    own: Entry,
    w: int,
)
    requires
        is_set(log, q, s, r, x, rank),
        0 <= w < positive(q).len(),
        all_of(x).contains(own),
        forall|m: int| 0 <= m < found.len() ==> all_of(x).contains(#[trigger] found[m]),
    ensures
        (r.passes)(x.slots[x.wanted[w]].step, own, found),
{
    lemma_positive(log, q, s, r);
    assert(x.wanted[w] == crate::told::pending::wanted_of(s)[w]);
    let stage = stage_of(s, w);
    assert(x.slots[x.wanted[w]].step == stage);
    assert(0 <= stage < stages(q).len() && !stages(q)[stage].missing);
    lemma_row_event(log, q, s, r, x, rank, own);
    assert(crate::eql::mirrors::is_settled_by(log, own.tuple.row));
    assert forall|m: int| 0 <= m < found.len() implies crate::eql::mirrors::is_settled_by(
        log,
        (#[trigger] found[m]).tuple.row,
    ) by {
        assert(all_of(x).contains(found[m]));
        lemma_row_event(log, q, s, r, x, rank, found[m]);
    }
}

/// The place of the first of the events up to a place that the first step finds.
proof fn lemma_first_place(log: Log, q: Sequence, rank: Seq<int>, p: int) -> (b: int)
    requires
        0 <= p < rank.len(),
        is_start(log, q, rank[p]),
    ensures
        0 <= b <= p,
        is_start(log, q, rank[b]),
        forall|c: int| 0 <= c < b ==> !is_start(log, q, #[trigger] rank[c]),
    decreases p,
{
    if exists|c: int| 0 <= c < p && is_start(log, q, #[trigger] rank[c]) {
        let c = choose|c: int| 0 <= c < p && is_start(log, q, #[trigger] rank[c]);
        lemma_first_place(log, q, rank, c)
    } else {
        p
    }
}

/// Of two places whose events the first step finds, the earlier comes before the other.
pub proof fn lemma_starts_apart(log: Log, q: Sequence, rank: Seq<int>, a: int, b: int)
    requires
        crate::eql::meaning::sequences::is_rank(log, rank),
        !has_tied_starts(log, q),
        0 <= a < b < rank.len(),
        is_start(log, q, rank[a]),
        is_start(log, q, rank[b]),
    ensures
        comes_before(log, rank[a], rank[b]),
        !is_one_moment(log, rank[a], rank[b]),
        !is_one_moment(log, rank[b], rank[a]),
        !comes_before(log, rank[b], rank[a]),
{
    let (i, j) = (rank[a], rank[b]);
    assert(i != j);
    assert(!comes_before(log, rank[b], rank[a]));
    if is_one_moment(log, i, j) || is_one_moment(log, j, i) {
        if i < j {
            assert(is_start(log, q, i) && is_start(log, q, j) && is_one_moment(log, i, j));
        } else {
            assert(is_start(log, q, j) && is_start(log, q, i) && is_one_moment(log, j, i));
        }
    }
}

/// From a place whose event the first step finds on, the later steps and `until` read.
pub proof fn lemma_read_later(log: Log, q: Sequence, rank: Seq<int>, p: int, u: int)
    requires
        crate::eql::meaning::sequences::is_rank(log, rank),
        !has_tied_starts(log, q),
        0 <= p < rank.len(),
        is_start(log, q, rank[p]),
        p <= u < rank.len(),
    ensures
        ({
            &&& p < u ==> crate::eql::meaning::sequences::is_read_later(log, q, rank, u)
            &&& crate::eql::meaning::sequences::is_read_later(log, q, rank, u)
                <==> !crate::eql::mirrors::is_first_start(log, q, rank[u]) || !is_start(
                log,
                q,
                rank[u],
            )
        }),
{
    let b = lemma_first_place(log, q, rank, p);
    assert(crate::eql::meaning::sequences::is_begin(log, q, rank, b)) by {
        assert forall|c: int| 0 <= c < rank.len() && is_start(log, q, #[trigger] rank[c]) implies {
            &&& !comes_before(log, rank[c], rank[b])
            &&& b < c ==> !is_one_moment(log, rank[b], rank[c])
        } by {
            if b < c {
                lemma_starts_apart(log, q, rank, b, c);
            } else {
                assert(c == b);
                lemma_not_before_itself(log, rank[b]);
            }
        }
    }
    if b < u {
        if is_start(log, q, rank[u]) {
            lemma_starts_apart(log, q, rank, b, u);
            assert(!crate::eql::mirrors::is_first_start(log, q, rank[u])) by {
                assert(0 <= rank[b] < log.events.len() && rank[u] != rank[b]);
            }
        }
    } else {
        assert(u == b);
        assert forall|j: int|
            0 <= j < log.events.len() && rank[u] != j && #[trigger] is_start(
                log,
                q,
                j,
            ) implies comes_before(log, rank[u], j) by {
            lemma_place_of(log, rank, j);
            let c = rank.index_of(j);
            lemma_starts_apart(log, q, rank, b, c);
        }
        assert(crate::eql::mirrors::is_first_start(log, q, rank[u]));
        assert(!crate::eql::meaning::sequences::is_read_later(log, q, rank, u)) by {
            assert forall|c: int|
                c < u implies !#[trigger] crate::eql::meaning::sequences::is_begin(
                log,
                q,
                rank,
                c,
            ) by {
                if crate::eql::meaning::sequences::is_begin(log, q, rank, c) {
                    assert(!is_start(log, q, rank[c]));
                }
            }
        }
    }
}

/// The node's `until` table has a row of the key at a place just where the event there is an
/// `until` of the key, from a first event on.
proof fn lemma_until_at(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    key: Seq<Joined>,
    values: Seq<Value>,
    p: int,
    u: int,
)
    requires
        is_set(log, q, s, r, x, rank),
        is_key_of(log, q, key, values),
        0 <= p < rank.len(),
        is_start(log, q, rank[p]),
        p <= u < rank.len(),
    ensures
        is_until(log, q, rank, values, u) <==> exists|row: Entry|
            #![trigger x.until.contains(row)]
            x.until.contains(row) && row.key == Shared::Is(key) && at_of(log, rank, row) == u,
{
    lemma_read_later(log, q, rank, p, u);
    let i = rank[u];
    if q.until is Some {
        let until = q.until->0;
        assert(all_terms(q).last() == until);
        lemma_key_of_until(log, q, key, values, i);
    }
    if is_until(log, q, rank, values, u) {
        let row = lemma_until_has(log, q, s, r, x, i, key);
        lemma_event_of(log, row, i);
        lemma_row_event(log, q, s, r, x, rank, row);
        assert(at_of(log, rank, row) == u) by {
            assert(rank[at_of(log, rank, row)] == rank[u]);
        }
        assert(x.until.contains(row));
    }
    if exists|row: Entry|
        #![trigger x.until.contains(row)]
        x.until.contains(row) && row.key == Shared::Is(key) && at_of(log, rank, row) == u {
        let row = choose|row: Entry|
            #![trigger x.until.contains(row)]
            x.until.contains(row) && row.key == Shared::Is(key) && at_of(log, rank, row) == u;
        let j = lemma_until_row(log, q, s, r, x, row);
        lemma_in_both(x.tables.flatten(), x.until, row);
        lemma_event_of(log, row, j);
        lemma_row_event(log, q, s, r, x, rank, row);
        assert(j == i);
    }
}

/// What a cut off of the key is: an `until` of it stands between the first and the last.
#[verifier::spinoff_prover]
proof fn lemma_cut_off_found(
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
        found.len() > 0,
        each_before(x, found),
        forall|m: int|
            0 <= m < found.len() ==> all_of(x).contains(#[trigger] found[m]) && found[m].key
                == Shared::Is(key),
        is_start(log, q, event_of(log, found[0])),
        !(x.seq.until is None),
    ensures
        cut_off(x, found) ==> exists|u: int|
            at_of(log, rank, found[0]) <= u < at_of(log, rank, found.last()) && #[trigger] is_until(
                log,
                q,
                rank,
                values,
                u,
            ),
{
    hide(is_told);
    hide(is_start);
    hide(crate::told::pending::is_ranked);
    let (first, last) = (found[0], found.last());
    assert(all_of(x).contains(found[0]) && all_of(x).contains(found[found.len() - 1]));
    lemma_row_event(log, q, s, r, x, rank, first);
    lemma_row_event(log, q, s, r, x, rank, last);
    lemma_ends(x, s, r, found, x.seq.ties);
    let (p, end) = (at_of(log, rank, first), at_of(log, rank, last));
    assert forall|i: int| 0 <= i < x.until.len() implies all_of(x).contains(
        #[trigger] x.until[i],
    ) by {
        assert(x.until.contains(x.until[i]));
        lemma_in_both(x.tables.flatten(), x.until, x.until[i]);
    }
    if cut_off(x, found) {
        let i = choose|i: int|
            0 <= i < x.until.len() && {
                let u = #[trigger] x.until[i];
                &&& u.key == first.key
                &&& !(opentide_semantics::sequence::stands(x, x.seq.ties, first, u) is After)
                &&& opentide_semantics::sequence::stands(x, x.seq.ties, u, last) is Before
            };
        let row = x.until[i];
        assert(all_of(x).contains(row));
        lemma_stands(log, q, s, r, x, rank, first, row);
        lemma_stands(log, q, s, r, x, rank, row, last);
        let u = at_of(log, rank, row);
        assert(x.until.contains(row));
        lemma_until_at(log, q, s, r, x, rank, key, values, p, u);
        assert(is_until(log, q, rank, values, u));
    }
}

/// An `until` of the key between the first and the last cuts off.
#[verifier::spinoff_prover]
proof fn lemma_cut_off_stands(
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
        found.len() > 0,
        each_before(x, found),
        forall|m: int|
            0 <= m < found.len() ==> all_of(x).contains(#[trigger] found[m]) && found[m].key
                == Shared::Is(key),
        is_start(log, q, event_of(log, found[0])),
        !(x.seq.until is None),
    ensures
        (exists|u: int|
            at_of(log, rank, found[0]) <= u < at_of(log, rank, found.last()) && #[trigger] is_until(
                log,
                q,
                rank,
                values,
                u,
            )) ==> cut_off(x, found),
{
    hide(is_told);
    hide(is_start);
    hide(crate::told::pending::is_ranked);
    let (first, last) = (found[0], found.last());
    assert(all_of(x).contains(found[0]) && all_of(x).contains(found[found.len() - 1]));
    lemma_row_event(log, q, s, r, x, rank, first);
    lemma_row_event(log, q, s, r, x, rank, last);
    lemma_ends(x, s, r, found, x.seq.ties);
    let (p, end) = (at_of(log, rank, first), at_of(log, rank, last));
    assert forall|i: int| 0 <= i < x.until.len() implies all_of(x).contains(
        #[trigger] x.until[i],
    ) by {
        assert(x.until.contains(x.until[i]));
        lemma_in_both(x.tables.flatten(), x.until, x.until[i]);
    }
    if exists|u: int| p <= u < end && #[trigger] is_until(log, q, rank, values, u) {
        let u = choose|u: int| p <= u < end && #[trigger] is_until(log, q, rank, values, u);
        lemma_until_at(log, q, s, r, x, rank, key, values, p, u);
        let row = choose|row: Entry|
            #![trigger x.until.contains(row)]
            x.until.contains(row) && row.key == Shared::Is(key) && at_of(log, rank, row) == u;
        let i = choose|i: int| 0 <= i < x.until.len() && x.until[i] == row;
        assert(all_of(x).contains(x.until[i]));
        lemma_stands(log, q, s, r, x, rank, first, row);
        lemma_stands(log, q, s, r, x, rank, row, last);
        assert(x.until[i].key == first.key);
        assert(cut_off(x, found));
    }
}

/// The node cuts off some rows of the key just where an `until` of the key stands from the
/// first of them to before the last.
#[verifier::spinoff_prover]
pub proof fn lemma_cut_off(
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
        found.len() > 0,
        each_before(x, found),
        forall|m: int|
            0 <= m < found.len() ==> all_of(x).contains(#[trigger] found[m]) && found[m].key
                == Shared::Is(key),
        is_start(log, q, event_of(log, found[0])),
    ensures
        cut_off(x, found) <==> exists|u: int|
            at_of(log, rank, found[0]) <= u < at_of(log, rank, found.last()) && #[trigger] is_until(
                log,
                q,
                rank,
                values,
                u,
            ),
{
    hide(is_told);
    hide(is_start);
    hide(crate::told::pending::is_ranked);
    if x.seq.until is None {
        assert(q.until is None);
        assert forall|u: int| !#[trigger] is_until(log, q, rank, values, u) by {}
    } else {
        lemma_cut_off_found(log, q, s, r, x, rank, key, values, found);
        lemma_cut_off_stands(log, q, s, r, x, rank, key, values, found);
    }
}

} // verus!
