//! The wanted slots of the node are the steps with an event of the meaning, one for one, and its
//! forbidden slots are the missing events.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::{Sequence, Term};
use opentide_semantics::sequence::{Search, SequenceOf, slots, wanted_before};
use opentide_semantics::value::Record;
use vstd::prelude::*;

use crate::eql::meaning::sequences::{
    all_terms, is_timed, positive, positives_before, row_of, steps,
};
use crate::eql::meaning::steps::{Log, is_event_of, is_of_step};
use crate::eql::mirrors::{is_read_at_all, mirrors, rows_before, stages};
use crate::told::pending::{Readings, is_waiting, wanted_of};

verus! {

/// The step of the node that a wanted slot is of.
pub open spec fn stage_of(s: SequenceOf, w: int) -> int {
    slots(s, s.steps.len())[wanted_of(s)[w]].step
}

/// Whether two steps ask the same of an event: they may differ in where they stand and in `runs`.
pub open spec fn is_alike(a: Term, b: Term) -> bool {
    &&& a.events == b.events
    &&& a.by == b.by
    &&& a.missing == b.missing
}

/// An event that is read is timed and is one that a step of the meaning, or its `until`, asks for.
pub proof fn lemma_read_is_asked(log: Log, q: Sequence, i: int) -> (m: int)
    requires
        is_read_at_all(log, q, i),
    ensures
        is_timed(log, i),
        0 <= m < all_terms(q).len(),
        is_event_of(log, q.by@, all_terms(q)[m], row_of(log, i)),
{
    admit();
    0
}

/// The wanted slots are the steps with an event, in their order.
pub proof fn lemma_positive(log: Log, q: Sequence, s: SequenceOf, r: Readings)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
    ensures
        wanted_of(s).len() == positive(q).len(),
        forall|w: int|
            #![trigger stage_of(s, w)]
            #![trigger positive(q)[w]]
            0 <= w < positive(q).len() ==> {
                &&& 0 <= stage_of(s, w) < stages(q).len()
                &&& !stages(q)[stage_of(s, w)].missing
                &&& is_alike(positive(q)[w], stages(q)[stage_of(s, w)])
            },
{
    admit();
}

/// An event is one of the step of a wanted slot as it is one of the meaning's step there.
pub proof fn lemma_of_step(log: Log, q: Sequence, s: SequenceOf, r: Readings, w: int, row: Record)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        0 <= w < positive(q).len(),
    ensures
        is_of_step(log, q.by@, positive(q), w, row) == is_of_step(
            log,
            q.by@,
            stages(q),
            stage_of(s, w),
            row,
        ),
{
    admit();
}

/// Each forbidden slot is a missing event of the meaning, at the same place among the rows.
pub proof fn lemma_forbidden_slot(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    slot: int,
) -> (at: int)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        x.wanted == wanted_of(s),
        0 <= slot < slots(s, s.steps.len()).len(),
        slots(s, s.steps.len())[slot].forbid,
    ensures
        0 <= slots(s, s.steps.len())[slot].step < stages(q).len(),
        stages(q)[slots(s, s.steps.len())[slot].step].missing,
        0 <= at < steps(q).len(),
        is_alike(steps(q)[at], stages(q)[slots(s, s.steps.len())[slot].step]),
        positives_before(q, at) == rows_before(q, slots(s, s.steps.len())[slot].step),
        wanted_before(x, slot, x.wanted.len()) + 1 == positives_before(q, at),
{
    admit();
    0
}

/// And each missing event of the meaning is a forbidden slot.
pub proof fn lemma_missing_step(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    at: int,
) -> (slot: int)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        x.wanted == wanted_of(s),
        0 <= at < steps(q).len(),
        steps(q)[at].missing,
    ensures
        0 <= slot < slots(s, s.steps.len()).len(),
        slots(s, s.steps.len())[slot].forbid,
        0 <= slots(s, s.steps.len())[slot].step < stages(q).len(),
        is_alike(steps(q)[at], stages(q)[slots(s, s.steps.len())[slot].step]),
        positives_before(q, at) == rows_before(q, slots(s, s.steps.len())[slot].step),
        wanted_before(x, slot, x.wanted.len()) + 1 == positives_before(q, at),
{
    admit();
    0
}

} // verus!
