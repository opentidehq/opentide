//! What is claimed of the plan of a whole `sequence`: that it gives a row for each sequence
//! that Elasticsearch finds (`finds_sequence`), or is a box for a reason that has a name
//! (`is_left_out`). It also requires a box where `sequence::is_never_said` holds: the claim
//! leaves those sequences out (`mirrors::is_not_said`), and the contract says the draft is
//! then the box. It does not require one for a step that may lose an `or`, or that nests too
//! deep: `is_left_out` allows a box there, tests hold that there is one.
//!
//! Only ghost code: a normal build has none of it.
pub(super) mod joined;

#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{Says, Sequence as Matched, Term as Written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope, Stop, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::sequence::{Found, Search, rows_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::StepTies;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::pipes::asked_by;
#[cfg(verus_keep_ghost)]
use super::meaning::sequences::{Occurrence, finds, is_paged, span_of};
#[cfg(verus_keep_ghost)]
use super::meaning::steps::{Log, keys_at};
#[cfg(verus_keep_ghost)]
use super::mirrors::{are_occurrences, is_not_said, is_told, stages};
#[cfg(verus_keep_ghost)]
use super::nodes::tables::{are_all_taken_apart, are_timed};
#[cfg(verus_keep_ghost)]
use super::nodes::{name_of_step, open_named};
#[cfg(verus_keep_ghost)]
use super::read::events_of;
#[cfg(verus_keep_ghost)]
use super::steps::{are_fields, are_paired, asks_no_time, have_brackets};
#[cfg(verus_keep_ghost)]
use super::{Work, category_field};
#[cfg(verus_keep_ghost)]
use crate::form::{Plan, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::second;

verus! {

// What the plan gives.
/// Whether a module has the plans that a draft gave a name, and can still read one.
pub(super) open(super) spec fn has_plans(w: World, named: Seq<(Text, formal::Json)>) -> bool {
    &&& w.left > 0
    &&& forall|i: int|
        0 <= i < named.len() ==> w.module.plans.contains_key((#[trigger] named[i]).0) && says_plan(
            named[i].1,
            w.module.plans[named[i].0],
        )
}

/// The steps and, after them, `until`.
pub(super) open(super) spec fn all_stages(q: Matched) -> Seq<Written> {
    match q.until {
        Some(until) => stages(q).push(until),
        None => stages(q),
    }
}

/// What a run takes of two events of one time.
pub(super) open(super) spec fn ties_in(work: Work, w: World) -> StepTies {
    if second(w.env, open_named(work.lower.s.follows().says().language, "ties"@)) {
        StepTies::Apart
    } else {
        StepTies::Pick
    }
}

/// Whether something is claimed of what a query finds in a log: none of the names of
/// `is_told`, fewer first events than a page, a time in every event that has the field, keys
/// taken apart as an index does, and a `maxspan` that a module can write.
pub(super) open(super) spec fn is_claimed(log: Log, q: Matched, ties: StepTies) -> bool {
    &&& is_told(log, q, ties)
    &&& !is_paged(log, q)
    &&& are_timed(log)
    &&& forall|n: int|
        0 <= n < all_stages(q).len() ==> are_all_taken_apart(
            log,
            keys_at(q.by@, #[trigger] all_stages(q)[n]),
        )
    &&& q.within matches Some(within) ==> (span_of(within) matches Some(span) ==> span <= i64::MAX)
}

/// Whether a table has one row for each of the sequences that Elasticsearch finds, in an
/// order it may have, with the columns of its events under the names of their steps.
pub(super) open(super) spec fn is_found(of: Fate<Table>, log: Log, q: Matched) -> bool {
    exists|x: Search, found: Seq<Found>, occurrences: Seq<Occurrence>|
        {
            &&& of == Ok::<Table, Stop>(#[trigger] rows_of(x, found, stages(q).len()))
            &&& #[trigger] are_occurrences(log, found, occurrences)
            &&& finds(log, q, occurrences)
            &&& x.seq.steps.len() == stages(q).len()
            &&& forall|n: int|
                0 <= n < stages(q).len() ==> (#[trigger] x.seq.steps[n]).name == name_of_step(n)
        }
}

/// Whether a draft gives the sequences that Elasticsearch finds, in every run that something
/// is claimed of.
pub(super) open(super) spec fn finds_sequence(
    work: Work,
    named: Seq<(Text, formal::Json)>,
    of: Plan,
    q: Matched,
) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        says_plan(of.formal(), p) && admits(w.module, w.env) && has_plans(w, named) && at.of
            == Map::<Text, Record>::empty() && is_claimed(work.log_of(w), q, ties_in(work, w))
            ==> is_found(#[trigger] table(w, p, at), work.log_of(w), q)
}

/// Whether a draft asks Elasticsearch about all the events of the indices, by what the query
/// is (`sequence`) and with its text.
pub(super) open(super) spec fn is_asked_whole(
    of: Plan,
    names: Seq<Text>,
    name: Text,
    text: Text,
) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        says_plan(of.formal(), p) && admits(w.module, w.env) ==> asked_by(
            w.env,
            name,
            seq![text],
            events_of(w, names),
            #[trigger] table(w, p, at),
        )
}

// What the lowering says no module for.
/// Whether the condition of a step nests too deep to be read.
pub(super) open(super) spec fn is_deep(term: Written) -> bool {
    term.events matches Some(events) && (events.condition matches Some(condition)
        && condition.says is Other)
}

/// Whether a step names no category and asks a condition: only such a one may lose its
/// alternatives (`steps::is_lost_or`).
pub(super) open(super) spec fn may_lose(term: Written) -> bool {
    term.events matches Some(events) && events.category is None && events.condition is Some
}

/// Whether the steps and `until` are as every query that Elasticsearch takes has them: each
/// with its brackets, as many keys as any other, every key a field, and no category asked of
/// a key that is `@timestamp`.
pub(super) open(super) spec fn is_regular(work: Work, q: Matched) -> bool {
    let all = all_stages(q);
    &&& have_brackets(all)
    &&& are_fields(q.by@, all)
    &&& are_paired(q.by@, all)
    &&& forall|n: int|
        0 <= n < stages(q).len() ==> #[trigger] asks_no_time(
            category_field(work.context),
            q.by@,
            stages(q),
            n,
        )
}

/// Whether there is a reason to leave a sequence out.
pub(super) open(super) spec fn is_left_out(work: Work, q: Matched) -> bool {
    ||| !is_regular(work, q)
    ||| forall|w: World| is_not_said(#[trigger] work.log_of(w), q)
    ||| exists|n: int|
        0 <= n < all_stages(q).len() && (is_deep(#[trigger] all_stages(q)[n]) || may_lose(
            all_stages(q)[n],
        ))
}

} // verus!
