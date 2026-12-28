//! What the code of `Work::sequence` knows at its end gives `finds_sequence`.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::Sequence as Matched;
use opentide_semantics::env::Scope;
use opentide_semantics::env::{Stop, Table};
use opentide_semantics::formed::admits;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use super::super::Work;
use super::super::meaning::sequences::{is_optimized, is_until_keyless};
use super::super::meaning::steps::{Log, is_event_of, is_of_step, key_value, keys_at, time_of};
use super::super::mirrors::{is_first_start, picked, stages};
use super::super::nodes::{
    Turned, is_asked, is_numbered, is_turned, open_named, order_said, tie_column, time_column,
    until_said, where_of,
};
use super::super::read::{Asks, events_of};
use super::super::steps::{
    By, are_taken_apart, has_keys, is_key_term, is_named, needed_of, none_optional,
};
use super::{all_stages, finds_sequence, has_plans, is_claimed, is_regular, ties_in};
use crate::form::{Choice, Plan, Step, Term, Value as _};
use crate::made::{dressed, put_in, says_plan};
use crate::told::kept;
use crate::words::{MissingKey, Place};

verus! {

// A plan that reads a named plan.
/// Whether a plan of a draft gives the events of some indices that are so, in every run whose
/// module has the named plans.
pub(in crate::eql) open(in crate::eql) spec fn drafts_with(
    of: Plan,
    names: Seq<Text>,
    named: Seq<(Text, formal::Json)>,
    holds: Asks,
) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        says_plan(of.formal(), p) && admits(w.module, w.env) && has_plans(w, named)
            ==> #[trigger] table(w, p, at) == Ok::<Table, Stop>(
            kept(events_of(w, names), |row: Record| holds(w, row)),
        )
}

// What is known of a step.
/// Whether the terms of a key read what these keys hold.
pub(in crate::eql) open(in crate::eql) spec fn are_read(
    work: Work,
    terms: Seq<Term>,
    keys: Seq<opentide_eql::reading::Key>,
) -> bool {
    &&& terms.len() == keys.len()
    &&& forall|i: int|
        0 <= i < keys.len() && (#[trigger] keys[i]).field is Some ==> is_key_term(
            work,
            terms[i],
            keys[i],
        )
}

/// Whether what the events of step `n` ask is what the step asks: no less than what it asks
/// by itself, and with its keys just what makes an event one of the step, where no step is
/// rewritten.
pub(in crate::eql) open(in crate::eql) spec fn asks_step(
    work: Work,
    q: Matched,
    by: By,
    optional: bool,
    n: int,
    asks: Asks,
) -> bool {
    &&& forall|w: World, row: Record|
        admits(w.module, w.env) && #[trigger] asks(w, row) ==> work.step_asks(
            stages(q)[n],
            by,
            optional,
            true,
        )(w, row)
    &&& forall|w: World, row: Record|
        admits(w.module, w.env) && !is_optimized(q) && time_of(work.log_of(w), row) is Some
            && are_taken_apart(work.log_of(w), keys_at(q.by@, stages(q)[n]), row) ==> (
        #[trigger] asks(w, row) && has_keys(work.log_of(w), keys_at(q.by@, stages(q)[n]), row))
            == is_of_step(work.log_of(w), q.by@, stages(q), n, row)
}

/// What the code knows of step `n`: its keys, the plan of its events, and the step as it is
/// numbered and then with what is asked beside the others.
pub(in crate::eql) open(in crate::eql) spec fn is_step_of(
    work: Work,
    q: Matched,
    named: Seq<(Text, formal::Json)>,
    optional: bool,
    n: int,
    by: By,
    asks: Asks,
    input: Plan,
    numbered: Step,
    step: Step,
) -> bool {
    &&& is_named(by.names@, keys_at(q.by@, stages(q)[n]))
    &&& by.needed@ == needed_of(q.by@, stages(q), n)
    &&& are_read(work, by.terms@, keys_at(q.by@, stages(q)[n]))
    &&& asks_step(work, q, by, optional, n, asks)
    &&& drafts_with(input, work.names(), named, asks)
    &&& is_numbered(numbered.formal(), n, input.formal(), by.terms@, stages(q)[n].runs)
    &&& is_asked(
        numbered.formal(),
        step.formal(),
        stages(q)[n].missing,
        where_of(
            time_column(work.context),
            tie_column(work.context),
            open_named(work.lower.s.follows().says().language, "tiebreaker"@),
            stages(q),
            n,
        ),
    )
}

// What is known of `until`.
/// Whether a plan gives the events of `until` that are so, but for the first of all that the
/// first step finds, where something is claimed of the log.
pub(in crate::eql) open(in crate::eql) spec fn reads_until(
    of: Plan,
    work: Work,
    named: Seq<(Text, formal::Json)>,
    q: Matched,
    asks: Asks,
) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        says_plan(of.formal(), p) && admits(w.module, w.env) && has_plans(w, named) && is_claimed(
            work.log_of(w),
            q,
            ties_in(work, w),
        ) ==> #[trigger] table(w, p, at) == Ok::<Table, Stop>(
            picked(
                work.log_of(w).events,
                |i: int|
                    asks(w, work.log_of(w).events[i].row) && !is_first_start(work.log_of(w), q, i),
            ),
        )
}

/// What the code knows of `until`: its keys and the plan of its events. What the events ask,
/// with the keys where none may be missing, is just what `until` asks of an event.
pub(in crate::eql) open(in crate::eql) spec fn is_until_of(
    work: Work,
    q: Matched,
    named: Seq<(Text, formal::Json)>,
    optional: bool,
    by: By,
    asks: Asks,
    events: Plan,
) -> bool {
    let until = q.until->0;
    let keys = keys_at(q.by@, until);
    &&& is_named(by.names@, keys)
    &&& are_read(work, by.terms@, keys)
    &&& forall|w: World, row: Record|
        admits(w.module, w.env) && #[trigger] asks(w, row) ==> work.step_asks(
            until,
            by,
            false,
            true,
        )(w, row)
    &&& forall|w: World, row: Record|
        admits(w.module, w.env) && !is_until_keyless(work.log_of(w), q) && time_of(
            work.log_of(w),
            row,
        ) is Some && are_taken_apart(work.log_of(w), keys, row) ==> (#[trigger] asks(w, row) && (
        !optional ==> has_keys(work.log_of(w), keys, row))) == is_event_of(
            work.log_of(w),
            q.by@,
            until,
            row,
        )
    &&& reads_until(events, work, named, q, asks)
}

// All of it.
/// The plan that `sequence` drafts gives the sequences that Elasticsearch finds.
///
/// `keys`, `asks`, `inputs`, `numbered` and `steps` are of the steps; `missing` and
/// `last_missing` are what `in_turn` is given and `node` what it gives; `until` is its keys,
/// what its events ask and their plan; `plan` is the node with `until` and `r` the same with
/// its place.
pub(in crate::eql) proof fn lemma_joined(
    work: Work,
    named: Seq<(Text, formal::Json)>,
    q: Matched,
    optional: bool,
    keys: Seq<By>,
    asks: Seq<Asks>,
    inputs: Seq<Plan>,
    numbered: Seq<Step>,
    steps: Seq<Step>,
    missing: Option<Choice<MissingKey>>,
    last_missing: bool,
    node: Plan,
    until: Option<(By, Asks, Plan)>,
    plan: Plan,
    r: Plan,
)
    requires
// The query.

        is_regular(work, q),
        !optional ==> none_optional(q.by@, all_stages(q)),
        // Its steps.
        stages(q).len() <= usize::MAX,
        keys.len() == stages(q).len(),
        asks.len() == stages(q).len(),
        inputs.len() == stages(q).len(),
        numbered.len() == stages(q).len(),
        steps.len() == stages(q).len(),
        forall|n: int|
            0 <= n < stages(q).len() ==> is_step_of(
                work,
                q,
                named,
                optional,
                n,
                #[trigger] keys[n],
                asks[n],
                inputs[n],
                numbered[n],
                steps[n],
            ),
        // The node.
        missing is Some <==> exists|n: int|
            0 <= n < stages(q).len() && (#[trigger] keys[n]).terms@.len() > 0,
        missing matches Some(c) ==> c.formal() == if optional {
            MissingKey::Same.formal()
        } else {
            MissingKey::Drop.formal()
        },
        is_turned(
            node.formal(),
            Turned {
                steps,
                order: order_said(work.context, Place::Last),
                language: work.lower.s.follows().says().language,
                within: q.within,
                missing,
                last_missing,
            },
        ),
        // `until`.
        q.until is Some <==> until is Some,
        until matches Some((by, asks, events)) ==> is_until_of(
            work,
            q,
            named,
            optional,
            by,
            asks,
            events,
        ) && put_in(node.formal(), "until"@, until_said(events.formal(), by.terms@), plan.formal()),
        until is None ==> plan.formal() == node.formal(),
        dressed(r.formal(), plan.formal()),
    ensures
        finds_sequence(work, named, r, q),
{
    assume(false);
}

} // verus!
