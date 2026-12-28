//! What the `sequence` of a module is to read for it to find what an EQL `sequence` finds:
//! [`mirrors`], over the parts of the node on one side and what the query means on the other.
//!
//! It stands between two proofs: the lowering writes a node that mirrors the query, and a node
//! that mirrors it finds what Elasticsearch does (`machine`).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{Sequence, Term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Table;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::sequence::{Entry, Found, SequenceOf};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key as Joined, Record, Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::sequences::{
    Occurrence, asks_unmapped, has_leading, has_trailing, is_one_moment, is_optimized, is_refused,
    is_refused_keyless, is_start, is_timed, is_until_keyless, is_without_tiebreaker, mapped,
    row_of, span_of, times,
};
#[cfg(verus_keep_ghost)]
use super::meaning::steps::{
    Log, field_of, has_key, has_values, is_event_of, is_of_step, keys_at, time_of,
};
#[cfg(verus_keep_ghost)]
use crate::told::pending::{self, Readings, wanted_of};
#[cfg(verus_keep_ghost)]
use crate::told::there;

verus! {

// The steps.
/// The steps of the node: those of the query, a step of several runs once, and after them the
/// runs of `until` but the last, each by itself.
pub open spec fn stages(q: Sequence) -> Seq<Term> {
    match q.until {
        Some(until) => q.terms@ + Seq::new(
            (times(until) - 1) as nat,
            |i: int| Term { runs: None, ..until },
        ),
        None => q.terms@,
    }
}

/// How many rows of an occurrence the steps before step `n` have.
pub open spec fn rows_before(q: Sequence, n: int) -> int
    decreases n,
{
    if n <= 0 || n > stages(q).len() {
        0
    } else {
        rows_before(q, n - 1) + if stages(q)[n - 1].missing {
            0
        } else {
            times(stages(q)[n - 1]) as int
        }
    }
}

/// Whether step `n` reads an event under a key: what makes it an event of the step, and one
/// value of each of the step's keys.
pub open spec fn is_read_by(log: Log, q: Sequence, n: int, i: int, key: Seq<Joined>) -> bool {
    &&& is_timed(log, i)
    &&& is_of_step(log, q.by@, stages(q), n, row_of(log, i))
    &&& has_key(log, keys_at(q.by@, stages(q)[n]), row_of(log, i), key)
}

/// Whether an event is the first of all that the first step finds.
pub open spec fn is_first_start(log: Log, q: Sequence, i: int) -> bool {
    &&& is_start(log, q, i)
    &&& forall|j: int|
        0 <= j < log.events.len() && i != j && #[trigger] is_start(log, q, j)
            ==> super::meaning::sequences::comes_before(log, i, j)
}

/// Whether `until` reads an event under a key: not the first of all that the first step
/// finds.
pub open spec fn is_read_by_until(
    log: Log,
    q: Sequence,
    until: Term,
    i: int,
    key: Seq<Joined>,
) -> bool {
    &&& is_timed(log, i)
    &&& is_event_of(log, q.by@, until, row_of(log, i))
    &&& has_key(log, keys_at(q.by@, until), row_of(log, i), key)
    &&& !is_first_start(log, q, i)
}

// Their tables.
/// The rows at some places of a table, in their order.
pub open spec fn picked(rows: Table, holds: spec_fn(int) -> bool) -> Table {
    Seq::new(rows.len(), |i: int| i).filter(holds).map_values(|i: int| rows[i])
}

/// Whether a table of the node, with what its key terms read, has just the events that are
/// read, each under the keys it is read under.
pub open spec fn has_read(
    log: Log,
    s: SequenceOf,
    table: Table,
    says: Seq<spec_fn(Record) -> Value>,
    reads: spec_fn(int, Seq<Joined>) -> bool,
) -> bool {
    exists|holds: spec_fn(int) -> bool|
        {
            &&& table == #[trigger] picked(log.events, holds)
            &&& forall|i: int, key: Seq<Joined>|
                0 <= i < log.events.len() ==> (#[trigger] reads(i, key) <==> holds(i) && is_under(
                    s,
                    says,
                    row_of(log, i),
                    key,
                ))
        }
}

/// Whether a row is read under a key.
pub open spec fn is_under(
    s: SequenceOf,
    says: Seq<spec_fn(Record) -> Value>,
    row: Record,
    key: Seq<Joined>,
) -> bool {
    exists|j: int|
        0 <= j < pending::keys_at(s, says, row).len() && (#[trigger] pending::keys_at(
            s,
            says,
            row,
        )[j] matches Some(values) && as_keys(values) == key)
}

// What is asked beside them.
/// Whether an event has the request's tiebreaker, or the request names none.
pub open spec fn is_settled_by(log: Log, row: Record) -> bool {
    log.tiebreaker matches Some(field) ==> there(field_of(log, field, row))
}

/// Whether what is asked of a row of step `n` beside the rows before it says nothing that
/// the query does not: a row with a tiebreaker follows any other with one, and a missing
/// event is at another time than the events beside it.
pub open spec fn passes_as(log: Log, q: Sequence, s: SequenceOf, r: Readings) -> bool {
    &&& forall|n: int, row: Entry, found: Found|
        0 <= n < stages(q).len() && !stages(q)[n].missing && is_settled_by(log, row.tuple.row) && (
        forall|i: int| 0 <= i < found.len() ==> is_settled_by(log, (#[trigger] found[i]).tuple.row))
            ==> #[trigger] (r.passes)(n, row, found)
    &&& forall|n: int, row: Entry, found: Found|
        0 <= n < stages(q).len() && stages(q)[n].missing && found.len() == wanted_of(s).len()
            && time_of(log, row.tuple.row) is Some && (forall|i: int|
            0 <= i < found.len() ==> time_of(log, (#[trigger] found[i]).tuple.row) is Some) ==> (
        #[trigger] (r.passes)(n, row, found) <==> (log.tiebreaker is Some ==> is_beside(
            log,
            rows_before(q, n),
            row,
            found,
        )))
}

/// Whether a row is at another time than the rows on both sides of a place.
pub open spec fn is_beside(log: Log, at: int, row: Entry, found: Found) -> bool {
    &&& 0 < at <= found.len() ==> time_of(log, row.tuple.row) != time_of(
        log,
        found[at - 1].tuple.row,
    )
    &&& 0 <= at < found.len() ==> time_of(log, row.tuple.row) != time_of(log, found[at].tuple.row)
}

// The node.
/// Whether the parts of a `sequence` read what the query says.
pub open spec fn mirrors(log: Log, q: Sequence, s: SequenceOf, r: Readings) -> bool {
    &&& s.steps.len() == stages(q).len()
    &&& r.keys.len() == stages(q).len()
    &&& s.times.len() == stages(q).len()
    &&& forall|n: int|
        0 <= n < stages(q).len() ==> {
            &&& (#[trigger] s.steps[n]).forbid == stages(q)[n].missing
            &&& !stages(q)[n].missing ==> s.times[n] == times(stages(q)[n])
            &&& s.steps[n].ties == if stages(q)[n].missing {
                Some(opentide_semantics::words::StepTies::Apart)
            } else {
                None
            }
            &&& has_read(
                log,
                s,
                s.steps[n].table,
                r.keys[n],
                |i: int, key: Seq<Joined>| is_read_by(log, q, n, i, key),
            )
        }
    &&& q.until is None <==> s.until is None
    &&& s.until matches Some((table, _, edges)) ==> {
        &&& edges is RightOpen
        &&& has_read(
            log,
            s,
            table,
            r.until,
            |i: int, key: Seq<Joined>| is_read_by_until(log, q, q.until->0, i, key),
        )
    }
    &&& is_ordered_as(log, s, r)
    &&& match q.within {
        Some(within) => s.within == Some(Value::Duration(span_of(within)->0)) && s.edge == Some(
            opentide_semantics::words::Edge::Stays,
        ),
        None => s.within is None,
    }
    &&& s.ties is Pick || s.ties is Apart
    &&& passes_as(log, q, s, r)
}

/// Whether the order is the time and then the tiebreaker, both going up, an event without the
/// tiebreaker last.
pub open spec fn is_ordered_as(log: Log, s: SequenceOf, r: Readings) -> bool {
    &&& r.order.len() == s.order.len()
    &&& s.order.len() == if log.tiebreaker is Some {
        2
    } else {
        1int
    }
    &&& forall|j: int| 0 <= j < s.order.len() ==> (#[trigger] s.order[j]).dir is Asc
    &&& forall|row: Record| #[trigger] (r.order[0])(row) == field_of(log, log.timestamp, row)
    &&& log.tiebreaker matches Some(field) ==> s.order[1].missing is Last && forall|row: Record|
     #[trigger]
        (r.order[1])(row) == field_of(log, field, row)
}

// The logs and the queries that nothing is claimed of, beside those that `sequences` names.
/// Whether each event has an identity of its own.
pub open spec fn are_apart(log: Log) -> bool {
    &&& forall|i: int|
        0 <= i < log.events.len() ==> (#[trigger] log.events[i]).behind != Set::<Text>::empty()
    &&& forall|i: int, j: int|
        0 <= i < j < log.events.len() ==> (#[trigger] log.events[i]).behind != (
        #[trigger] log.events[j]).behind
}

/// Whether two events of one moment are both found by the first step. The profile says of it
/// that they are "not in any order": Elasticsearch lets the first of them wait, and only an
/// event after all of them follow it, which no order of the module's engine does. Wider than
/// it has to be: two of different keys gave no other answer in any log measured.
pub open spec fn has_tied_starts(log: Log, q: Sequence) -> bool {
    exists|i: int, j: int|
        0 <= i < j < log.events.len() && #[trigger] is_start(log, q, i) && #[trigger] is_start(
            log,
            q,
            j,
        ) && is_one_moment(log, i, j)
}

/// Whether two events of one moment are read, by any step or `until`. The module has two
/// answers for those (the open value `ties`), and the one that puts them in no order is only
/// Elasticsearch's where there are none.
pub open spec fn has_ties(log: Log, q: Sequence) -> bool {
    exists|i: int, j: int|
        0 <= i < j < log.events.len() && #[trigger] is_read_at_all(log, q, i)
            && #[trigger] is_read_at_all(log, q, j) && is_one_moment(log, i, j)
}

/// Whether a step or `until` reads an event.
pub open spec fn is_read_at_all(log: Log, q: Sequence, i: int) -> bool {
    ||| exists|n: int, key: Seq<Joined>|
        0 <= n < stages(q).len() && #[trigger] is_read_by(log, q, n, i, key)
    ||| q.until matches Some(until) && exists|key: Seq<Joined>| #[trigger]
        is_read_by_until(log, q, until, i, key)
}

/// Whether two values that are one key to a module are none to Elasticsearch: it joins values
/// of one type only, and a `long` 1 is no `double` 1.0 (#5673). Nor is it an `integer` 1, where
/// the two keys are fields that the mapping gives those types.
pub open spec fn joins_unlike(log: Log, q: Sequence) -> bool {
    exists|n: int, m: int, i: int, j: int, one: Seq<Value>, other: Seq<Value>|
        {
            &&& #[trigger] has_place(log, q, n, i, one)
            &&& #[trigger] has_place(log, q, m, j, other)
            &&& as_keys(one) == as_keys(other)
            &&& one != other || are_mapped_apart(log, q, n, m, one)
        }
}

/// Whether one of these values is a number and the mapping gives the key it has in step `n`
/// another type than the one it has in step `m`. More than Elasticsearch keeps apart: a
/// `float` and a `half_float` do join.
pub open spec fn are_mapped_apart(
    log: Log,
    q: Sequence,
    n: int,
    m: int,
    values: Seq<Value>,
) -> bool {
    exists|p: int|
        0 <= p < values.len() && ((#[trigger] values[p]) is Int || values[p] is Real) && mapped_at(
            log,
            q,
            n,
            p,
        ) != mapped_at(log, q, m, p)
}

/// The type that the mapping gives key `p` of step `n`, `until` after the last.
pub open spec fn mapped_at(log: Log, q: Sequence, n: int, p: int) -> Option<Text> {
    let all = match q.until {
        Some(until) => stages(q).push(until),
        None => stages(q),
    };
    match keys_at(q.by@, all[n])[p].field {
        Some(field) => mapped(log, field.name@),
        None => None,
    }
}

/// Whether an event has these values under the keys of step `n`, `until` after the last.
pub open spec fn has_place(log: Log, q: Sequence, n: int, i: int, values: Seq<Value>) -> bool {
    let all = match q.until {
        Some(until) => stages(q).push(until),
        None => stages(q),
    };
    0 <= n < all.len() && 0 <= i < log.events.len() && has_values(
        log,
        keys_at(q.by@, all[n]),
        row_of(log, i),
        values,
    )
}

/// Whether a sequence is one that the lowering says no module for, by how its missing events
/// stand: at both ends, first beside `until`, or before a step of several runs where the
/// request names a tiebreaker.
pub open spec fn is_not_said(log: Log, q: Sequence) -> bool {
    ||| has_leading(q) && (has_trailing(q) || q.until is Some)
    ||| log.tiebreaker is Some && exists|n: int|
        0 < n < stages(q).len() && (#[trigger] stages(q)[n - 1]).missing && !stages(q)[n].missing
            && times(stages(q)[n]) > 1
}

/// Whether something is claimed of what a query finds in a log, all the names above together.
pub open spec fn is_told(log: Log, q: Sequence, ties: opentide_semantics::words::StepTies) -> bool {
    &&& are_apart(log)
    &&& !is_refused(log, q)
    &&& !is_refused_keyless(log, q)
    &&& !is_optimized(q)
    &&& !asks_unmapped(log, q)
    &&& !is_without_tiebreaker(log, q)
    &&& !is_until_keyless(log, q)
    &&& !has_tied_starts(log, q)
    &&& !joins_unlike(log, q)
    &&& !is_not_said(log, q)
    &&& ties is Apart ==> !has_ties(log, q)
}

/// Whether what is found is these occurrences: a row for each of their events.
pub open spec fn are_occurrences(
    log: Log,
    found: Seq<Found>,
    occurrences: Seq<Occurrence>,
) -> bool {
    &&& found.len() == occurrences.len()
    &&& forall|a: int|
        0 <= a < found.len() ==> (#[trigger] found[a]).len() == occurrences[a].events.len()
    &&& forall|a: int, b: int|
        0 <= a < found.len() && 0 <= b < found[a].len() ==> 0 <= occurrences[a].events[b]
            < log.events.len() && (#[trigger] found[a][b]).tuple
            == log.events[occurrences[a].events[b]]
}

} // verus!
