//! What a `sequence` finds.
//!
//! Elastic describes a state machine that reads the events once, in their order, and
//! keeps one unfinished sequence per key and stage. It is written here as a fold for
//! one key, and the answers of all keys are put together after. What the pages do not
//! say was measured against Elasticsearch 9.5.6.
//!
//! `finds` is what a query without a pipe gets. What Elasticsearch refuses, and what
//! is left out, have their own names below: nothing is claimed of those.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::answer;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::matches;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::steps::{
    Log, asked_at, bare, bare_is_part, conjuncts, field_of, fields_of, has_values, is_event_of,
    is_lost_or, is_of_step, is_required, is_rewritten, key_values, keys_at, names_of, time_of,
};
#[cfg(verus_keep_ghost)]
use crate::told::there;
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{Expr, Length, Says, Sequence, Term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Record, Text, Value, key, keys};
use vstd::prelude::*;

verus! {

/// An occurrence: its join key and the events (places in `log.events`) of the steps in
/// order. `with runs=3` gives three events; a missing event gives none.
pub ghost struct Occurrence {
    /// The values of the join keys that its events share.
    pub key: Seq<Key>,
    /// The places of its events in the log, in the order of the steps that have one.
    pub events: Seq<int>,
}

// The steps, as written out.
/// "`with runs=3`" is the step three times over.
pub open spec fn times(term: Term) -> nat {
    match term.runs {
        Some(n) => if n > 1 {
            n as nat
        } else {
            1
        },
        None => 1,
    }
}

/// Each step as often as its `runs` says.
pub open spec fn expanded(terms: Seq<Term>) -> Seq<Term>
    decreases terms.len(),
{
    if terms.len() == 0 {
        Seq::empty()
    } else {
        expanded(terms.drop_last()) + Seq::new(times(terms.last()), |i: int| terms.last())
    }
}

/// The steps written out, `until` last where there is one.
pub open spec fn all_terms(sequence: Sequence) -> Seq<Term> {
    match sequence.until {
        Some(until) => expanded(sequence.terms@.push(until)),
        None => expanded(sequence.terms@),
    }
}

/// The steps that are no `until`. Measured: of `until [c] with runs=2` all copies but
/// the last are steps of the sequence.
pub open spec fn steps(sequence: Sequence) -> Seq<Term> {
    if sequence.until is Some {
        all_terms(sequence).drop_last()
    } else {
        all_terms(sequence)
    }
}

/// The step after `until`. Measured: a `!` before it changes nothing.
pub open spec fn until_step(sequence: Sequence) -> Option<Term> {
    if sequence.until is Some {
        Some(all_terms(sequence).last())
    } else {
        None
    }
}

/// The steps whose events a sequence holds.
pub open spec fn positive(sequence: Sequence) -> Seq<Term> {
    steps(sequence).filter(|term: Term| !term.missing)
}

// `maxspan`.
/// The number that some digits write.
pub open spec fn number_of(digits: Seq<char>) -> int
    decreases digits.len(),
{
    if digits.len() == 0 {
        0
    } else {
        10 * number_of(digits.drop_last()) + (digits.last() as int - '0' as int)
    }
}

/// Whether a text is a whole number.
pub open spec fn is_digits(text: Seq<char>) -> bool {
    text.len() > 0 && forall|i: int| 0 <= i < text.len() ==> '0' <= #[trigger] text[i] <= '9'
}

/// The nanoseconds of a unit: "please specify one of [ms, s, m, h, d]".
pub open spec fn unit_of(name: Seq<char>) -> Option<int> {
    if name == "ms"@ {
        Some(1_000_000int)
    } else if name == "s"@ {
        Some(1_000_000_000int)
    } else if name == "m"@ {
        Some(60_000_000_000int)
    } else if name == "h"@ {
        Some(3_600_000_000_000int)
    } else if name == "d"@ {
        Some(86_400_000_000_000int)
    } else {
        None
    }
}

/// How long a `maxspan` is, in nanoseconds; `None` where Elasticsearch refuses it: "A
/// positive maxspan value is required", "please use an positive integer".
pub open spec fn span_of(within: Length) -> Option<int> {
    match within.unit {
        Some(unit) => if is_digits(within.count@) && number_of(within.count@) > 0 && unit_of(
            unit@,
        ) is Some {
            Some(number_of(within.count@) * unit_of(unit@)->0)
        } else {
            None
        },
        None => None,
    }
}

// Events and their order.
/// The columns of an event.
pub open spec fn row_of(log: Log, i: int) -> Record {
    log.events[i].row
}

/// Whether an event has a time. One without is in no sequence.
pub open spec fn is_timed(log: Log, i: int) -> bool {
    time_of(log, row_of(log, i)) is Some
}

/// The time of an event that has one.
pub open spec fn at_time(log: Log, i: int) -> int {
    time_of(log, row_of(log, i))->0
}

/// Whether the time and the tiebreaker put an event before another. "a `tiebreaker`
/// field ... to sort events with the same timestamp", ascending.
pub open spec fn comes_before(log: Log, i: int, j: int) -> bool {
    &&& is_timed(log, i)
    &&& is_timed(log, j)
    &&& (at_time(log, i) < at_time(log, j) || (at_time(log, i) == at_time(log, j) && (
    log.tiebreaker matches Some(field) && keys(
        key(field_of(log, field, row_of(log, i))),
        key(field_of(log, field, row_of(log, j))),
    ) == Order::Before)))
}

/// Whether the time and the tiebreaker say nothing of which of two comes first.
pub open spec fn is_one_moment(log: Log, i: int, j: int) -> bool {
    !comes_before(log, i, j) && !comes_before(log, j, i)
}

/// An order of the events that keeps time and tiebreaker. Which of two of one moment
/// is first is the shard's: any order may be it.
pub open spec fn is_rank(log: Log, rank: Seq<int>) -> bool {
    &&& rank.len() == log.events.len()
    &&& rank.no_duplicates()
    &&& forall|a: int| 0 <= a < rank.len() ==> 0 <= #[trigger] rank[a] < log.events.len()
    &&& forall|a: int, b: int|
        0 <= a < b < rank.len() ==> !comes_before(log, #[trigger] rank[b], #[trigger] rank[a])
}

// What a step reads. A place is a place in the order.
/// Whether an event is one of step `n` for one key: a value of each of the step's keys.
/// Measured: a sequence joins values of one type only (a `long` 1 is no `double` 1.0).
pub open spec fn holds(log: Log, sequence: Sequence, n: int, i: int, values: Seq<Value>) -> bool {
    &&& is_timed(log, i)
    &&& is_of_step(log, sequence.by@, positive(sequence), n, row_of(log, i))
    &&& has_values(log, keys_at(sequence.by@, positive(sequence)[n]), row_of(log, i), values)
}

/// Whether the first step finds the event, under any key.
pub open spec fn is_start(log: Log, sequence: Sequence, i: int) -> bool {
    is_timed(log, i) && is_of_step(log, sequence.by@, positive(sequence), 0, row_of(log, i))
}

/// The place after which the later steps and `until` read: the last, in the order, of
/// the events of the first moment that the first step finds.
pub open spec fn is_begin(log: Log, sequence: Sequence, rank: Seq<int>, b: int) -> bool {
    &&& 0 <= b < rank.len()
    &&& is_start(log, sequence, rank[b])
    &&& forall|c: int|
        0 <= c < rank.len() && is_start(log, sequence, #[trigger] rank[c]) ==> {
            &&& !comes_before(log, rank[c], rank[b])
            &&& b < c ==> !is_one_moment(log, rank[b], rank[c])
        }
}

/// Measured: Elasticsearch asks for the events of the later steps and of `until` from
/// after that one event on, whatever its key.
pub open spec fn is_read_later(log: Log, sequence: Sequence, rank: Seq<int>, x: int) -> bool {
    exists|b: int| b < x && #[trigger] is_begin(log, sequence, rank, b)
}

/// Whether the event at `x` is an `until` of the key.
pub open spec fn is_until(
    log: Log,
    sequence: Sequence,
    rank: Seq<int>,
    values: Seq<Value>,
    x: int,
) -> bool {
    &&& until_step(sequence) matches Some(until) && {
        &&& is_event_of(log, sequence.by@, until, row_of(log, rank[x]))
        &&& has_values(log, keys_at(sequence.by@, until), row_of(log, rank[x]), values)
    }
    &&& is_timed(log, rank[x])
    &&& is_read_later(log, sequence, rank, x)
}

// The first step.
/// Whether `x` is the last place of its moment where the first step finds an event of
/// the key.
pub open spec fn is_last_start(
    log: Log,
    sequence: Sequence,
    rank: Seq<int>,
    values: Seq<Value>,
    x: int,
) -> bool {
    &&& holds(log, sequence, 0, rank[x], values)
    &&& forall|y: int|
        x < y < rank.len() && is_one_moment(log, rank[x], rank[y]) ==> !holds(
            log,
            sequence,
            0,
            #[trigger] rank[y],
            values,
        )
}

/// The first place, from `from` on, of the moment of `x` where the first step finds an
/// event of the key.
pub open spec fn first_start(
    log: Log,
    sequence: Sequence,
    rank: Seq<int>,
    values: Seq<Value>,
    x: int,
    from: int,
) -> int
    decreases x - from,
{
    if from >= x {
        x
    } else if holds(log, sequence, 0, rank[from], values) && is_one_moment(
        log,
        rank[from],
        rank[x],
    ) {
        from
    } else {
        first_start(log, sequence, rank, values, x, from + 1)
    }
}

/// The event that waits at the first step from `x` on, where `x` changes it. "a later
/// first event takes the place of the one that waits". Measured: of several of one
/// moment the first in the order waits, and none of them takes its place until the
/// last of them has been read. So one of them can be followed only by an event after
/// all of them. An `until` of the key from the waiting one to the last leaves none.
pub open spec fn started(
    log: Log,
    sequence: Sequence,
    rank: Seq<int>,
    values: Seq<Value>,
    x: int,
) -> Option<int> {
    let first = first_start(log, sequence, rank, values, x, 0);
    if is_last_start(log, sequence, rank, values, x) && forall|u: int|
        first <= u <= x ==> !#[trigger] is_until(log, sequence, rank, values, u) {
        Some(rank[first])
    } else {
        None
    }
}

// The machine of one key.
/// The unfinished sequence of each stage, and the finished ones in the order in which
/// they ended.
pub ghost struct Machine {
    /// At each stage but the last, the events of the unfinished sequence there, if any.
    pub waiting: Seq<Option<Seq<int>>>,
    /// The events of each finished sequence, in the order in which they ended.
    pub found: Seq<Seq<int>>,
}

/// The sequence that the event at `x` carries from stage `n - 1` to stage `n`, `n` past
/// the first. "`with maxspan`": from the first event to this one, a span as long as
/// `maxspan` still counts.
pub open spec fn promoted(
    log: Log,
    sequence: Sequence,
    rank: Seq<int>,
    values: Seq<Value>,
    waiting: Seq<Option<Seq<int>>>,
    n: int,
    x: int,
) -> Option<Seq<int>> {
    if 1 <= n < positive(sequence).len() && holds(log, sequence, n, rank[x], values)
        && is_read_later(log, sequence, rank, x) && (waiting[n - 1] matches Some(before) && (
    sequence.within matches Some(within) ==> at_time(log, rank[x]) - at_time(log, before[0])
        <= span_of(within)->0)) {
        Some(waiting[n - 1]->0.push(rank[x]))
    } else {
        None
    }
}

/// The machine after the event at `x`. A stage that the next one takes is empty. An
/// event that is an `until` of the key drops every unfinished sequence, but may still
/// end one: "an event that ends the sequence and is also the until event does not stop
/// it".
pub open spec fn stepped(
    log: Log,
    sequence: Sequence,
    rank: Seq<int>,
    values: Seq<Value>,
    before: Machine,
    x: int,
) -> Machine {
    let count = positive(sequence).len();
    let waiting = Seq::new(
        before.waiting.len(),
        |n: int|
            {
                let taken = if n == 0 {
                    match started(log, sequence, rank, values, x) {
                        Some(i) => Some(seq![i]),
                        None => None,
                    }
                } else {
                    promoted(log, sequence, rank, values, before.waiting, n, x)
                };
                if is_until(log, sequence, rank, values, x) {
                    None
                } else if taken is Some {
                    taken
                } else if promoted(log, sequence, rank, values, before.waiting, n + 1, x) is Some {
                    None
                } else {
                    before.waiting[n]
                }
            },
    );
    let ended = if count == 1 {
        if holds(log, sequence, 0, rank[x], values) {
            Some(seq![rank[x]])
        } else {
            None
        }
    } else {
        promoted(log, sequence, rank, values, before.waiting, count - 1, x)
    };
    Machine {
        waiting,
        found: match ended {
            Some(events) => before.found.push(events),
            None => before.found,
        },
    }
}

/// The machine after the first `n` places.
pub open spec fn run(
    log: Log,
    sequence: Sequence,
    rank: Seq<int>,
    values: Seq<Value>,
    n: nat,
) -> Machine
    decreases n,
{
    if n == 0 {
        Machine {
            waiting: Seq::new((positive(sequence).len() - 1) as nat, |i: int| None::<Seq<int>>),
            found: Seq::empty(),
        }
    } else {
        stepped(
            log,
            sequence,
            rank,
            values,
            run(log, sequence, rank, values, (n - 1) as nat),
            n - 1,
        )
    }
}

// Missing events.
/// How many steps with an event stand before step `at`.
pub open spec fn positives_before(sequence: Sequence, at: int) -> int {
    steps(sequence).take(at).filter(|term: Term| !term.missing).len() as int
}

/// Whether event `j` is what the missing event at step `at` asks for, under the key.
pub open spec fn is_missed(
    log: Log,
    sequence: Sequence,
    at: int,
    values: Seq<Value>,
    j: int,
) -> bool {
    let term = steps(sequence)[at];
    &&& 0 <= at < steps(sequence).len()
    &&& term.missing
    &&& 0 <= j < log.events.len()
    &&& is_timed(log, j)
    &&& is_event_of(log, sequence.by@, term, row_of(log, j))
    &&& has_values(log, keys_at(sequence.by@, term), row_of(log, j), values)
}

/// Whether a missing event stands before the first step with an event.
pub open spec fn has_leading(sequence: Sequence) -> bool {
    exists|at: int|
        0 <= at < steps(sequence).len() && (#[trigger] steps(sequence)[at]).missing
            && positives_before(sequence, at) == 0
}

/// Whether a missing event stands after the last step with an event.
pub open spec fn has_trailing(sequence: Sequence) -> bool {
    exists|at: int|
        0 <= at < steps(sequence).len() && (#[trigger] steps(sequence)[at]).missing
            && positives_before(sequence, at) == positive(sequence).len()
}

/// A missing event between two steps, found between their events. Measured: one at the
/// time of either is not between, with or without a tiebreaker.
pub open spec fn is_between(
    log: Log,
    sequence: Sequence,
    values: Seq<Value>,
    events: Seq<int>,
) -> bool {
    exists|at: int, j: int|
        {
            let k = positives_before(sequence, at);
            &&& #[trigger] is_missed(log, sequence, at, values, j)
            &&& 0 < k < events.len()
            &&& at_time(log, events[k - 1]) < at_time(log, j) < at_time(log, events[k])
        }
}

/// An event of a leading missing event: before the first, and no more than `maxspan`
/// before the last. Measured: one as far off as `maxspan` still counts.
pub open spec fn is_leading(
    log: Log,
    sequence: Sequence,
    values: Seq<Value>,
    events: Seq<int>,
    j: int,
) -> bool {
    &&& exists|at: int| #[trigger]
        is_missed(log, sequence, at, values, j) && positives_before(sequence, at) == 0
    &&& sequence.within matches Some(within) && at_time(log, events.last()) - span_of(within)->0
        <= at_time(log, j)
    &&& at_time(log, j) < at_time(log, events[0])
}

/// An event of a trailing missing event: after the last, and no more than `maxspan`
/// after the first.
pub open spec fn is_trailing(
    log: Log,
    sequence: Sequence,
    values: Seq<Value>,
    events: Seq<int>,
    j: int,
) -> bool {
    &&& exists|at: int| #[trigger]
        is_missed(log, sequence, at, values, j) && positives_before(sequence, at) == positive(
            sequence,
        ).len()
    &&& at_time(log, events.last()) < at_time(log, j)
    &&& sequence.within matches Some(within) && at_time(log, j) <= at_time(log, events[0])
        + span_of(within)->0
}

/// Whether the missing events rule a finished sequence out. Measured: with a missing
/// event at both ends, one of each must be there, no further apart than `maxspan`.
pub open spec fn is_ruled_out(
    log: Log,
    sequence: Sequence,
    values: Seq<Value>,
    events: Seq<int>,
) -> bool {
    ||| is_between(log, sequence, values, events)
    ||| if has_leading(sequence) && has_trailing(sequence) {
        exists|j: int, k: int|
            {
                &&& #[trigger] is_leading(log, sequence, values, events, j)
                &&& #[trigger] is_trailing(log, sequence, values, events, k)
                &&& sequence.within matches Some(within) && at_time(log, k) - at_time(log, j)
                    <= span_of(within)->0
            }
    } else {
        ||| exists|j: int| #[trigger] is_leading(log, sequence, values, events, j)
        ||| exists|j: int| #[trigger] is_trailing(log, sequence, values, events, j)
    }
}

// The answer.
/// The sequences of one key, in the order in which they ended.
pub open spec fn completed(log: Log, sequence: Sequence, rank: Seq<int>, values: Seq<Value>) -> Seq<
    Seq<int>,
> {
    run(log, sequence, rank, values, rank.len()).found.filter(
        |events: Seq<int>| !is_ruled_out(log, sequence, values, events),
    )
}

/// Whether an occurrence is a sequence of its key, under one order of the events.
pub open spec fn is_completed(
    log: Log,
    sequence: Sequence,
    rank: Seq<int>,
    one: Occurrence,
) -> bool {
    exists|values: Seq<Value>|
        #![trigger completed(log, sequence, rank, values)]
        as_keys(values) == one.key && completed(log, sequence, rank, values).contains(one.events)
}

/// Whether these are the sequences of every key, under one order of the events:
/// "Sequences are in the order in which they ended". Two that end on one event are in
/// either order.
pub open spec fn finds_in(
    log: Log,
    sequence: Sequence,
    rank: Seq<int>,
    found: Seq<Occurrence>,
) -> bool {
    &&& found.no_duplicates()
    &&& forall|a: int|
        0 <= a < found.len() ==> is_completed(log, sequence, rank, #[trigger] found[a])
    &&& forall|values: Seq<Value>, events: Seq<int>| #[trigger]
        completed(log, sequence, rank, values).contains(events) ==> found.contains(
            Occurrence { key: as_keys(values), events },
        )
    &&& forall|a: int, b: int|
        0 <= a < b < found.len() ==> rank.index_of((#[trigger] found[a]).events.last())
            <= rank.index_of((#[trigger] found[b]).events.last())
}

/// Whether `found` may be what Elasticsearch answers, in the order in which it lists
/// them, before the request's `size`.
pub open spec fn finds(log: Log, sequence: Sequence, found: Seq<Occurrence>) -> bool {
    exists|rank: Seq<int>| is_rank(log, rank) && #[trigger] finds_in(log, sequence, rank, found)
}

// What Elasticsearch refuses.
/// Whether a condition is settled as `truth` before an event is read: what names no
/// field, and what `and`, `or`, `not`, `== true` and the like (`steps::bare`) make of
/// that.
pub open spec fn is_settled(log: Log, e: Expr, truth: bool) -> bool
    decreases e, 0nat,
    via is_settled_ends
{
    let (core, negated) = bare(e);
    let want = truth != negated;
    match core.says {
        Says::And(of) => if want {
            all_settled(log, of, true, of@.len())
        } else {
            one_settled(log, of, false, of@.len())
        },
        Says::Or(of) => if want {
            one_settled(log, of, true, of@.len())
        } else {
            all_settled(log, of, false, of@.len())
        },
        _ => fields_of(core).len() == 0 && (answer(asked_at(log, Seq::empty(), Seq::empty()), core)
            == Some(true)) == want,
    }
}

#[via_fn]
proof fn is_settled_ends(log: Log, e: Expr, truth: bool) {
    bare_is_part(e);
}

/// Whether each of the first `n` parts is settled so.
pub open spec fn all_settled(log: Log, of: Vec<Expr>, truth: bool, n: nat) -> bool
    decreases of, n,
{
    if n == 0 || n > of@.len() {
        true
    } else {
        all_settled(log, of, truth, (n - 1) as nat) && is_settled(log, of@[n - 1], truth)
    }
}

/// Whether one of the first `n` parts is settled so.
pub open spec fn one_settled(log: Log, of: Vec<Expr>, truth: bool, n: nat) -> bool
    decreases of, n,
{
    if n == 0 || n > of@.len() {
        false
    } else {
        one_settled(log, of, truth, (n - 1) as nat) || is_settled(log, of@[n - 1], truth)
    }
}

/// Whether no event can meet the condition of a step.
pub open spec fn is_never(log: Log, term: Term) -> bool {
    term.events matches Some(events) && (events.condition matches Some(condition) && is_settled(
        log,
        condition,
        false,
    ))
}

/// What Elasticsearch refuses whatever the events. Measured, by its errors: "Unsupported
/// join key", "Inconsistent number of join keys", "A positive runs value is required",
/// "cannot be repeated more than 100 times", "requires a minimum of 2 queries", "at
/// least one positive event query", a `maxspan` it cannot read, "[maxspan] is required
/// for sequences with missing events", and a missing event whose condition no event can
/// meet ("Expected a query but got LocalExec"), unless the same is so of a step with an
/// event, where it answers no sequence. A key that no index has, and keys of types that
/// do not go together, are refused too: the mapping is not known here.
pub open spec fn is_refused(log: Log, sequence: Sequence) -> bool {
    let all = all_terms(sequence);
    let steps = steps(sequence);
    ||| exists|i: int| 0 <= i < sequence.by@.len() && (#[trigger] sequence.by@[i]).field is None
    ||| exists|n: int, i: int|
        0 <= n < all.len() && 0 <= i < all[n].by@.len() && (#[trigger] all[n].by@[i]).field is None
    ||| exists|n: int| 0 <= n < all.len() && (#[trigger] all[n]).by@.len() != all[0].by@.len()
    ||| exists|n: int|
        0 <= n < all.len() && ((#[trigger] all[n]).runs matches Some(runs) && (runs < 1 || runs
            > 100))
    ||| steps.len() < 2
    ||| positive(sequence).len() == 0
    ||| sequence.within matches Some(within) && span_of(within) is None
    ||| sequence.within is None && exists|n: int|
        0 <= n < steps.len() && (#[trigger] steps[n]).missing
    ||| {
        &&& exists|n: int|
            0 <= n < steps.len() && (#[trigger] steps[n]).missing && is_never(log, steps[n])
        &&& forall|n: int|
            0 <= n < positive(sequence).len() ==> !is_never(log, #[trigger] positive(sequence)[n])
    }
}

/// What Elasticsearch may refuse for these events: with a missing event, a finished
/// sequence whose key has no value ("value cannot be null"). Whether one is finished
/// can hang on the shard's order, so this is so where it is in some order.
pub open spec fn is_refused_keyless(log: Log, sequence: Sequence) -> bool {
    &&& exists|n: int| 0 <= n < steps(sequence).len() && (#[trigger] steps(sequence)[n]).missing
    &&& exists|rank: Seq<int>, values: Seq<Value>|
        is_rank(log, rank) && values.contains(Value::Missing) && (#[trigger] run(
            log,
            sequence,
            rank,
            values,
            rank.len(),
        )).found.len() > 0
}

// What is left out, by name.
/// A step whose condition Elasticsearch's optimizer may change (`steps`).
pub open spec fn is_optimized(sequence: Sequence) -> bool {
    ||| exists|n: int|
        0 <= n < all_terms(sequence).len() && is_lost_or(#[trigger] all_terms(sequence)[n])
    ||| exists|n: int|
        0 <= n < positive(sequence).len() && is_rewritten(
            sequence.by@,
            #[trigger] positive(sequence)[n],
        )
}

/// The type that the mapping gives a field (`long`, `integer`), or none where no index
/// has the field. The mapping is not known here: nothing is said of what this is.
pub uninterp spec fn mapped(log: Log, name: Text) -> Option<Text>;

/// Whether the condition of a step asks for a field that no index has, `?nope`, in a
/// missing event or beside a key in one part. Elasticsearch works out what such a field
/// makes of the condition before anything else. Measured: `![b where ?nope == "x"]` is an
/// error then ("got LocalExec"), and of `k != "q" or ?nope : "x"` only the part on the key
/// `k` is left, which is asked of the other steps too. Not modelled.
pub open spec fn asks_unmapped(log: Log, sequence: Sequence) -> bool {
    exists|n: int, name: Text|
        0 <= n < steps(sequence).len() && #[trigger] is_unmapped_in(
            log,
            names_of(keys_at(sequence.by@, steps(sequence)[n])),
            steps(sequence)[n],
            name,
        )
}

/// Whether a step with these keys asks so for a field.
pub open spec fn is_unmapped_in(log: Log, keys: Seq<Text>, term: Term, name: Text) -> bool {
    &&& mapped(log, name) is None
    &&& !keys.contains(name)
    &&& term.events matches Some(events) && (events.condition matches Some(condition) && {
        ||| term.missing && fields_of(condition).contains(name)
        ||| exists|i: int|
            0 <= i < conjuncts(condition).len() && names_both(
                (#[trigger] conjuncts(condition)[i]).0,
                keys,
                name,
            )
    })
}

/// Whether a part names a key, and a field.
pub open spec fn names_both(part: Expr, keys: Seq<Text>, name: Text) -> bool {
    &&& fields_of(part).contains(name)
    &&& exists|i: int|
        0 <= i < fields_of(part).len() && keys.contains(#[trigger] fields_of(part)[i])
}

/// The request names a tiebreaker and an event that a step or `until` reads lacks it.
/// The profile says such an event may be missed beside another of its time. Measured:
/// also where no other has its time, an event may be missed, or read as two steps.
pub open spec fn is_without_tiebreaker(log: Log, sequence: Sequence) -> bool {
    log.tiebreaker matches Some(field) && exists|n: int, i: int|
        {
            &&& 0 <= n < all_terms(sequence).len()
            &&& 0 <= i < log.events.len()
            &&& is_timed(log, i)
            &&& #[trigger] is_event_of(log, sequence.by@, all_terms(sequence)[n], row_of(log, i))
            &&& !there(field_of(log, field, row_of(log, i)))
        }
}

/// `until` names a key without `?` that an event it asks for lacks, where the sequence
/// can have the key "none" (every step that names that key has `?`). Such an event's
/// key is "none" for `until`. Measured, from the queries Elasticsearch logs: it asks
/// for `until` by the values of the keys then waiting, so it reads that event only
/// while no key waiting has a value there. Not modelled.
pub open spec fn is_until_keyless(log: Log, sequence: Sequence) -> bool {
    until_step(sequence) matches Some(until) && exists|i: int, place: int|
        {
            &&& 0 <= i < log.events.len()
            &&& 0 <= place < keys_at(sequence.by@, until).len()
            &&& !is_required(sequence.by@, positive(sequence), place)
            &&& until.events matches Some(events) && matches(
                asked_at(log, Seq::empty(), row_of(log, i)),
                log.category,
                events,
            )
            &&& (#[trigger] key_values(
                log,
                keys_at(sequence.by@, until)[place],
                row_of(log, i),
            )).len() == 0
        }
}

/// The first step finds 1,000 events or more, the `fetch_size` of a request that names
/// none, which is meant here. Elasticsearch then reads in pages: `until` is read from after the first of each page, and no
/// comparison was made past one page.
pub open spec fn is_paged(log: Log, sequence: Sequence) -> bool {
    Seq::new(log.events.len(), |i: int| i).filter(|i: int| is_start(log, sequence, i)).len() >= 1000
}

/// Where `| head` changes what is found. Measured: the query then reads the first step
/// from the earliest event on, so of tied first events a later one takes the place of
/// an earlier, and after a leading missing event an `until` may be forgotten.
pub open spec fn is_other_under_head(log: Log, sequence: Sequence) -> bool {
    ||| exists|i: int, j: int|
        0 <= i < log.events.len() && 0 <= j < log.events.len() && i != j && #[trigger] is_start(
            log,
            sequence,
            i,
        ) && #[trigger] is_start(log, sequence, j) && is_one_moment(log, i, j)
    ||| sequence.until is Some && has_leading(sequence)
}

} // verus!
