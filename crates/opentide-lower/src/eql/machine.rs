//! A node that mirrors an EQL `sequence` finds what Elasticsearch finds.
//!
//! The rows of the node are events of the log ([`rows`]) and stand in one order of the events
//! ([`rank`]). Key by key they go through a machine that keeps step with the one of the meaning
//! ([`state`]), and at the end the missing events rule out the same ([`end`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::Sequence;
use opentide_semantics::env::{Env, Run, Scope, Stop, Table};
use opentide_semantics::sequence::{Entry, Found, Search, SequenceOf, rows_of, sequence, turn};
use vstd::prelude::*;

use super::meaning::sequences::{Occurrence, finds, is_rank};
use super::meaning::steps::Log;
use super::mirrors::{are_occurrences, is_told, mirrors};
use crate::told::pending::{
    Readings, all_of, each_before, is_ranked, is_search, is_waiting, lemma_waiting_sequence, reads,
    rows_agree,
};

mod advance;
mod end;
mod found;
mod keys;
mod moved;
mod rank;
mod rows;
mod slots;
mod state;
mod step;
mod waits;

pub(super) use rank::lemma_held_key;
pub(super) use slots::{
    is_alike, lemma_first_step, lemma_head, lemma_positive_steps, lemma_some_present,
};

verus! {

/// Which event of the log a row is.
pub open spec fn event_of(log: Log, row: Entry) -> int {
    choose|i: int| 0 <= i < log.events.len() && #[trigger] log.events[i] == row.tuple
}

/// Where the event of a row stands in an order of the events.
pub open spec fn at_of(log: Log, rank: Seq<int>, row: Entry) -> int {
    rank.index_of(event_of(log, row))
}

/// The events of some rows.
pub open spec fn events_of(log: Log, found: Found) -> Seq<int> {
    found.map_values(|row: Entry| event_of(log, row))
}

/// Whether the rows of a search stand in an order of the events as their turns say.
pub open spec fn stands_as(log: Log, x: Search, rank: Seq<int>) -> bool {
    forall|a: Entry, b: Entry|
        #![trigger all_of(x).contains(a), all_of(x).contains(b)]
        all_of(x).contains(a) && all_of(x).contains(b) && turn(x.broken, a.who) < turn(
            x.broken,
            b.who,
        ) ==> at_of(log, rank, a) < at_of(log, rank, b)
}

/// A log, a query, a node that mirrors it, what the node is computed from and an order of the
/// events, as the proof has them together.
pub open spec fn is_set(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
) -> bool {
    &&& mirrors(log, q, s, r)
    &&& is_waiting(s)
    &&& reads(s, r, x.at.of)
    &&& is_told(log, q, s.ties)
    &&& is_search(x, s, r)
    &&& rows_agree(x)
    &&& is_ranked(x)
    &&& is_rank(log, rank)
    &&& stands_as(log, x, rank)
}

/// A node that mirrors a `sequence` finds what Elasticsearch finds: its rows are the rows of
/// occurrences that the meaning of the query has, and no others, in an order it may have.
pub proof fn lemma_mirrored(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    e: Env,
    run: Run,
    at: Scope,
) -> (res: (Search, Seq<Found>, Seq<Occurrence>))
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        reads(s, r, at.of),
        is_told(log, q, s.ties),
    ensures
        ({
            let (x, found, occurrences) = res;
            &&& x.seq == s
            &&& sequence(e, s, run, at) == Ok::<Table, Stop>(rows_of(x, found, s.steps.len()))
            &&& are_occurrences(log, found, occurrences)
            &&& finds(log, q, occurrences)
            &&& forall|a: int, b: int|
                0 <= a < found.len() && 0 <= b < found[a].len() ==> all_of(x).contains(
                    #[trigger] found[a][b],
                )
            &&& forall|a: int| 0 <= a < found.len() ==> each_before(x, #[trigger] found[a])
        }),
{
    let (x, found) = lemma_waiting_sequence(e, s, r, run, at);
    rows::lemma_rows_agree(log, q, s, r, x);
    assert(is_ranked(x));
    let rank = rank::lemma_rank(log, q, s, r, x);
    let occurrences = found::lemma_finds(log, q, s, r, x, rank, found);
    assert(finds(log, q, occurrences));
    (x, found, occurrences)
}

} // verus!
