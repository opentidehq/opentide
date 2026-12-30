//! `sequence by ... with maxspan=... [...] [...] until [...]`.
//!
//! `Work::sequence` gives what Elasticsearch finds (`whole::finds_sequence`), or a box for a
//! reason that has a name (`whole::is_left_out`).
//!
//! Verus: proved in #5241
use opentide_core::ByteSpan;
use opentide_core::duration::decimal_u64;
use opentide_eql::reading::{Key, Length, Sequence as Matched, Term as Written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::table;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use super::Work;
#[cfg(verus_keep_ghost)]
use super::category_field;
#[cfg(verus_keep_ghost)]
use super::machine::{is_alike, lemma_positive_steps};
#[cfg(verus_keep_ghost)]
use super::meaning::matches;
#[cfg(verus_keep_ghost)]
use super::meaning::sequences::{
    all_terms, is_optimized, is_refused, is_until_keyless, row_of, until_step,
};
#[cfg(verus_keep_ghost)]
use super::meaning::sequences::{
    expanded, has_leading, has_trailing, positive, positives_before, steps as meant_steps, times,
};
#[cfg(verus_keep_ghost)]
use super::meaning::steps::{asked_at, is_event_of, is_required, is_rewritten, key_values};
#[cfg(verus_keep_ghost)]
use super::meaning::steps::{field_of, is_of_asked, is_of_step, keys_at, names_of, place, time_of};
#[cfg(verus_keep_ghost)]
use super::mirrors::{is_not_said, stages};
#[cfg(verus_keep_ghost)]
use super::nodes::{
    Turned, apart_from, around, count_said, held, is_apart_from, is_asked, is_numbered,
    is_same_time, is_turned, lemma_asked_forbidden, lemma_asked_only, lemma_asked_only_after,
    lemma_both_there, lemma_numbered, lemma_open_span, lemma_stated_span, lemma_ties, lemma_turned,
    may_follow, name_of_step, nanos_said, open_named, order_said, place_of, present_before,
    present_from, row_at, tells_always, tie_column, time_column, until_said, where_of,
};
use super::parts::{asked_place, conjuncts, open_or, too_deep};
#[cfg(verus_keep_ghost)]
use super::read::every as every_row;
#[cfg(verus_keep_ghost)]
use super::read::{Asks, passes};
#[cfg(verus_keep_ghost)]
use super::read::{both, drafts, lemma_placed, lemma_same};
#[cfg(verus_keep_ghost)]
use super::steps::needed_names;
#[cfg(verus_keep_ghost)]
use super::steps::{
    _VERUS_VERIFIED_may_be_missing, _VERUS_VERIFIED_need_alike, _VERUS_VERIFIED_of_keys,
    _VERUS_VERIFIED_until_needs,
};
use super::steps::{
    By, KeyAsked, KeyedCategory, any_optional, may_be_missing, missing_key, need_alike, of_keys,
    optional_key, position_of, step_name, until_needs,
};
#[cfg(verus_keep_ghost)]
use super::steps::{
    and_until, are_asked, are_categories, are_fields, are_paired, are_parts, are_taken_apart,
    asks_no_time, has_keys, have_brackets, is_by, is_keyed, is_named, is_optional, is_regular_over,
    lemma_asks_own, lemma_is_step, lemma_meets_all, lemma_same_entries, lemma_until_asks,
    needed_of, none_optional, none_rewritten, own_needed, reads, same_step,
};
#[cfg(verus_keep_ghost)]
use super::whole::joined::{
    are_read, asks_step, deeper, drafts_with, is_but_for, is_first_step, is_step_of, is_until_of,
    lemma_asked_with, lemma_but_for_node, lemma_drafts_with, lemma_filter_with, lemma_first_kept,
    lemma_joined, lemma_named_reads, lemma_reads_until, lemma_same_with, reads_until,
};
#[cfg(verus_keep_ghost)]
use super::whole::{
    all_stages, finds_sequence, has_plans, is_claimed, is_deep, is_found, is_left_out, is_regular,
    may_lose, ties_in,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{
    Argument, Boxed, Choice, Duration, Keys, Limit, Plan, Predicate, Sequence, Step, Term, Value,
    Why, int, list, object,
};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::each_equal;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::lemma_box_says;
#[cfg(verus_keep_ghost)]
use crate::made::{each as each_of, put_in, says};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_dressed_plan, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_any_tells, lemma_literal_tells, lemma_open_tells, second, tells, there};
use crate::words::{
    BoxRows, Edge, Edges, JoinKind, ListKey, MissingKey, PickKind, Place, StepTies, Truth,
};
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;

/// The most runs Elasticsearch takes of a step.
#[verus_verify]
const MOST_RUNS: i64 = 100;

verus! {

/// The steps as the lowering takes them: `stages`, with no more runs of `until` than
/// Elasticsearch takes.
pub(super) open(super) spec fn taken_stages(q: Matched) -> Seq<Written> {
    match q.until {
        Some(until) => q.terms@ + Seq::new(
            ((if times(until) > 100 {
                100
            } else {
                times(until)
            }) - 1) as nat,
            |i: int| Written { runs: None, ..until },
        ),
        None => q.terms@,
    }
}

/// Whether step `n` has several runs and a missing event stands before it.
pub(super) open(super) spec fn is_runs_after_missing(terms: Seq<Written>, n: int) -> bool {
    0 < n < terms.len() && terms[n - 1].missing && !terms[n].missing && times(terms[n]) > 1
}

/// Whether a sequence is one that the theorem requires to be a box, by how its missing events
/// stand (`mirrors::is_not_said`): a missing event written first, beside one written last or
/// an `until`, or one before a step of several runs where the request names a tiebreaker. The
/// contract of `Work::sequence` says so: the proof holds the box, not only the tests.
pub(super) open(super) spec fn is_never_said(work: Work, q: Matched) -> bool {
    ||| q.terms@.len() > 0 && q.terms@[0].missing && (q.terms@.last().missing || q.until is Some)
    ||| work.context.tiebreaker is Some && exists|n: int| is_runs_after_missing(taken_stages(q), n)
}

/// Whether a draft is the box that a sequence is left as: a call by the name `sequence`.
pub(super) open(super) spec fn is_boxed_sequence(of: Plan) -> bool {
    forall|p: means::Plan| #[trigger]
        says_plan(of.formal(), p) ==> (p matches means::Plan::Opaque { call, .. } && call.name
            == "sequence"@)
}

/// Whether what the lowering of a sequence leaves of its query is as it was, but for the
/// plans that have a name.
pub(super) open(super) spec fn is_as_before(one: Work, was: Work) -> bool {
    &&& one.context == was.context
    &&& one.lower.of_ecs() == was.lower.of_ecs()
    &&& one.lower.source == was.lower.source
    &&& one.lower.renamed == was.lower.renamed
    &&& one.lower.s.alone() == was.lower.s.alone()
    &&& one.lower.s.cuts() == was.lower.s.cuts()
    &&& one.lower.s.call() == was.lower.s.call()
    &&& one.lower.s.follows() == was.lower.s.follows()
}

/// Nothing is claimed of a sequence with more runs of `until` than Elasticsearch takes, or
/// without a step.
proof fn lemma_unclaimed(work: Work, named: Seq<(Text, formal::Json)>, of: Plan, q: Matched)
    requires
        q.until matches Some(until) && times(until) > 100 || stages(q).len() == 0,
    ensures
        finds_sequence(work, named, of, q),
{
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(of.formal(), p) && admits(w.module, w.env) && has_plans(w, named) && at.of
            == Map::<Text, Record>::empty() && is_claimed(
            work.log_of(w),
            q,
            ties_in(work, w),
        ) implies is_found(#[trigger] table(w, p, at), work.log_of(w), q) by {
        if q.until matches Some(until) && times(until) > 100 {
            let until = q.until->0;
            let written = q.terms@.push(until);
            lemma_expanded(written);
            let terms = all_terms(q);
            assert(terms.last() == until);
            assert(terms[terms.len() - 1].runs matches Some(runs) && runs > 100);
        } else {
            lemma_positive_steps(q);
            if positive(q).len() > 0 {
                let one = positive(q)[0];
                assert(0 <= 0 < positive(q).len());
            }
        }
        assert(is_refused(work.log_of(w), q));
    }
}

/// Where no part of a step is rewritten as `is_optimized` says, none of the node's is.
proof fn lemma_none_rewritten(q: Matched)
    requires
        !is_optimized(q),
    ensures
        none_rewritten(q.by@, stages(q)),
{
    lemma_positive_steps(q);
    assert forall|j: int| 0 <= j < stages(q).len() && !stages(q)[j].missing implies !is_rewritten(
        q.by@,
        #[trigger] stages(q)[j],
    ) by {
        let m = choose|m: int|
            0 <= m < positive(q).len() && is_alike(#[trigger] positive(q)[m], stages(q)[j]);
        assert(!is_rewritten(q.by@, positive(q)[m]));
        assert(keys_at(q.by@, positive(q)[m]) == keys_at(q.by@, stages(q)[j]));
    }
}

/// What the plan of a step is drafted to ask is what `asks_step` says it asks.
proof fn lemma_asks_of_step(
    was: Work,
    before: Work,
    q: Matched,
    by: By,
    optional: bool,
    n: int,
    asks: Asks,
    parts: Seq<KeyAsked>,
)
    requires
        is_as_before(before, was),
        asks == if are_asked(parts, q.by@, stages(q)) {
            before.event_asks(q.by@, stages(q), n, by, optional)
        } else {
            before.entry_asks(q.by@, stages(q), n, by, optional, parts)
        },
        none_rewritten(q.by@, stages(q)) ==> are_asked(parts, q.by@, stages(q)),
        forall|w: World, row: Record|
            #![trigger before.event_asks(q.by@, stages(q), n, by, optional)(w, row)]
            time_of(before.log_of(w), row) is Some && are_taken_apart(
                before.log_of(w),
                keys_at(q.by@, stages(q)[n]),
                row,
            ) ==> (before.event_asks(q.by@, stages(q), n, by, optional)(w, row) && has_keys(
                before.log_of(w),
                keys_at(q.by@, stages(q)[n]),
                row,
            )) == is_of_step(before.log_of(w), q.by@, stages(q), n, row),
    ensures
        asks_step(was, q, by, optional, n, asks),
{
    assert forall|w: World, row: Record|
        admits(w.module, w.env) && #[trigger] asks(w, row) implies was.step_asks(
        stages(q)[n],
        by,
        optional,
        true,
    )(w, row) by {
        assert(before.log_of(w) == was.log_of(w));
        assert(before.step_asks(stages(q)[n], by, optional, true)(w, row));
        assert(before.has_every(by)(w, row) == was.has_every(by)(w, row));
    }
    assert forall|w: World, row: Record|
        admits(w.module, w.env) && !is_optimized(q) && time_of(was.log_of(w), row) is Some
            && are_taken_apart(was.log_of(w), keys_at(q.by@, stages(q)[n]), row) implies (
    #[trigger] asks(w, row) && has_keys(was.log_of(w), keys_at(q.by@, stages(q)[n]), row))
        == is_of_step(was.log_of(w), q.by@, stages(q), n, row) by {
        lemma_none_rewritten(q);
        assert(before.log_of(w) == was.log_of(w));
        let all = before.event_asks(q.by@, stages(q), n, by, optional);
        assert((all(w, row) && has_keys(before.log_of(w), keys_at(q.by@, stages(q)[n]), row))
            == is_of_step(before.log_of(w), q.by@, stages(q), n, row));
    }
}

/// The log of a run one level down is the same.
proof fn lemma_asks_deeper(work: Work, q: Matched, by: By, optional: bool, n: int, asks: Asks)
    requires
        asks_step(work, q, by, optional, n, asks),
    ensures
        asks_step(work, q, by, optional, n, deeper(asks)),
{
    let lower = deeper(asks);
    assert forall|w: World, row: Record|
        admits(w.module, w.env) && #[trigger] lower(w, row) implies work.step_asks(
        stages(q)[n],
        by,
        optional,
        true,
    )(w, row) by {
        let below = w.deeper();
        assert(work.log_of(below) == work.log_of(w));
        assert(asks(below, row));
        assert(work.step_asks(stages(q)[n], by, optional, true)(below, row));
        assert(work.has_every(by)(below, row) == work.has_every(by)(w, row));
    }
    assert forall|w: World, row: Record|
        admits(w.module, w.env) && !is_optimized(q) && time_of(work.log_of(w), row) is Some
            && are_taken_apart(work.log_of(w), keys_at(q.by@, stages(q)[n]), row) implies (
    #[trigger] lower(w, row) && has_keys(work.log_of(w), keys_at(q.by@, stages(q)[n]), row))
        == is_of_step(work.log_of(w), q.by@, stages(q), n, row) by {
        let below = w.deeper();
        assert(work.log_of(below) == work.log_of(w));
        assert((asks(below, row) && has_keys(work.log_of(below), keys_at(q.by@, stages(q)[n]), row))
            == is_of_step(work.log_of(below), q.by@, stages(q), n, row));
    }
}

/// What `first_of` gives is the same said of the work before the first step.
proof fn lemma_first_of_work(
    events: Plan,
    first: Plan,
    asked: Work,
    was: Work,
    named: Seq<(Text, formal::Json)>,
    by: By,
    asks: Asks,
)
    requires
        is_as_before(asked, was),
        is_first_step(events, first, asked, named, by, asks),
    ensures
        is_first_step(events, first, was, named, by, asks),
{
    assert(asked.names() == was.names());
    assert forall|w: World| #[trigger] asked.log_of(w) == was.log_of(w) by {}
    assert(asked.has_every(by) =~= was.has_every(by)) by {
        assert forall|w: World, row: Record| #[trigger]
            asked.has_every(by)(w, row) == was.has_every(by)(w, row) by {
            assert(asked.log_of(w) == was.log_of(w));
        }
    }
}

/// What `sequence` knows of `until` is what `is_until_of` says, but for its plan.
proof fn lemma_until_of(
    was: Work,
    before: Work,
    q: Matched,
    named: Seq<(Text, formal::Json)>,
    optional: bool,
    by: By,
    events: Plan,
)
    requires
        q.until matches Some(until) && until.events is Some && times(until) <= 100,
        is_as_before(before, was),
        are_fields(q.by@, seq![q.until->0]),
        is_named(by.names@, keys_at(q.by@, q.until->0)),
        by.needed@ == Seq::new(
            keys_at(q.by@, q.until->0).len(),
            |p: int| own_needed(keys_at(q.by@, q.until->0))[p] && is_required(q.by@, stages(q), p),
        ),
        are_read(was, by.terms@, keys_at(q.by@, q.until->0)),
        reads_until(events, was, named, q, before.step_asks(q.until->0, by, optional, true)),
    ensures
        is_until_of(
            was,
            q,
            named,
            optional,
            by,
            before.step_asks(q.until->0, by, optional, true),
            events,
        ),
{
    let until = q.until->0;
    let keys = keys_at(q.by@, until);
    let asks = before.step_asks(until, by, optional, true);
    lemma_positive_steps(q);
    lemma_expanded(q.terms@.push(until));
    assert(all_terms(q).last() == until);
    assert(until_step(q) == Some(until));
    assert forall|w: World, row: Record|
        admits(w.module, w.env) && #[trigger] asks(w, row) implies was.step_asks(
        until,
        by,
        false,
        true,
    )(w, row) by {
        assert(before.log_of(w) == was.log_of(w));
    }
    assert forall|w: World, i: int|
        admits(w.module, w.env) && !is_until_keyless(was.log_of(w), q) && 0 <= i < was.log_of(
            w,
        ).events.len() && time_of(was.log_of(w), row_of(was.log_of(w), i)) is Some
            && are_taken_apart(was.log_of(w), keys, row_of(was.log_of(w), i)) implies (
    #[trigger] asks(w, row_of(was.log_of(w), i)) && (!optional ==> has_keys(
        was.log_of(w),
        keys,
        row_of(was.log_of(w), i),
    ))) == is_event_of(was.log_of(w), q.by@, until, row_of(was.log_of(w), i)) by {
        let log = was.log_of(w);
        let row = row_of(log, i);
        assert(before.log_of(w) == log);
        assert(asks(w, row) == was.step_asks(until, by, optional, true)(w, row)) by {
            assert(before.has_every(by)(w, row) == was.has_every(by)(w, row));
        }
        if matches(asked_at(log, Seq::empty(), row), category_field(was.context), until.events->0) {
            assert forall|p: int| 0 <= p < keys.len() && !is_required(q.by@, stages(q), p) implies (
            #[trigger] key_values(log, keys_at(q.by@, until)[p], row)).len() > 0 by {
                lemma_required_positive(q, p);
                if key_values(log, keys[p], row).len() == 0 {
                    assert(row_of(log, i) == row);
                }
            }
        }
        lemma_until_asks(was, w, row, q.by@, stages(q), until, by, optional);
    }
}

/// A key that the meaning's steps need, the node's need.
proof fn lemma_required_positive(q: Matched, place: int)
    ensures
        is_required(q.by@, positive(q), place) ==> is_required(q.by@, stages(q), place),
{
    lemma_positive_steps(q);
    if is_required(q.by@, positive(q), place) {
        let steps = positive(q);
        let j = choose|j: int|
            0 <= j < steps.len() && !(#[trigger] steps[j]).missing && 0 <= place < keys_at(
                q.by@,
                steps[j],
            ).len() && (keys_at(q.by@, steps[j])[place].field matches Some(field)
                && !field.optional);
        let n = choose|n: int|
            0 <= n < stages(q).len() && !stages(q)[n].missing && is_alike(
                steps[j],
                #[trigger] stages(q)[n],
            );
        assert(keys_at(q.by@, stages(q)[n]) == keys_at(q.by@, steps[j]));
    }
}

/// What is regular of the steps is so of the node's, where they are those taken.
proof fn lemma_regular(work: Work, q: Matched)
    requires
        is_regular_over(
            category_field(work.context),
            q.by@,
            stages(q),
            and_until(stages(q), q.until),
        ),
    ensures
        is_regular(work, q),
{
    assert(and_until(stages(q), q.until) == all_stages(q));
}

/// The steps without `until` are as regular as with it.
proof fn lemma_front(shared: Seq<Key>, terms: Seq<Written>, until: Option<Written>)
    requires
        have_brackets(and_until(terms, until)),
        are_fields(shared, and_until(terms, until)),
        are_paired(shared, and_until(terms, until)),
    ensures
        have_brackets(terms),
        are_fields(shared, terms),
        are_paired(shared, terms),
{
    let every = and_until(terms, until);
    assert(forall|j: int| 0 <= j < terms.len() ==> #[trigger] every[j] == terms[j]);
    assert forall|j: int| 0 <= j < terms.len() implies (#[trigger] terms[j]).events is Some by {
        assert(every[j].events is Some);
    }
    assert forall|j: int, i: int|
        0 <= j < terms.len() && 0 <= i < keys_at(shared, terms[j]).len() implies (
    #[trigger] keys_at(shared, terms[j])[i]).field is Some by {
        assert(every[j] == terms[j]);
        assert(keys_at(shared, every[j])[i].field is Some);
    }
    assert forall|j: int, k: int| 0 <= j < terms.len() && 0 <= k < terms.len() implies (
    #[trigger] keys_at(shared, terms[j])).len() == (#[trigger] keys_at(shared, terms[k])).len() by {
        assert(every[j] == terms[j]);
        assert(every[k] == terms[k]);
        assert(keys_at(shared, every[j]).len() == keys_at(shared, every[k]).len());
    }
}

/// Where no key of a step may be missing and none of `until`'s own, none of them all.
proof fn lemma_none_optional(shared: Seq<Key>, terms: Seq<Written>, until: Option<Written>)
    requires
        terms.len() > 0,
        none_optional(shared, terms),
        until matches Some(until) ==> forall|i: int|
            0 <= i < until.by@.len() ==> !is_optional(#[trigger] until.by@[i]),
    ensures
        none_optional(shared, and_until(terms, until)),
{
    let every = and_until(terms, until);
    assert forall|j: int, i: int|
        0 <= j < every.len() && 0 <= i < keys_at(shared, every[j]).len() implies ((
    #[trigger] keys_at(shared, every[j])[i]).field matches Some(field) ==> !field.optional) by {
        if j < terms.len() {
            assert(every[j] == terms[j]);
            assert(keys_at(shared, terms[j])[i] == keys_at(shared, every[j])[i]);
        } else {
            let last = until->0;
            if i < shared.len() {
                assert(keys_at(shared, terms[0])[i] == shared[i]);
                assert(keys_at(shared, every[j])[i] == shared[i]);
            } else {
                assert(keys_at(shared, every[j])[i] == last.by@[i - shared.len()]);
                assert(!is_optional(last.by@[i - shared.len()]));
            }
        }
    }
}

/// What is irregular of the steps as they are taken is so of all of them.
pub(super) proof fn lemma_irregular(work: Work, q: Matched)
    requires
        !is_regular_over(
            category_field(work.context),
            q.by@,
            taken_stages(q),
            and_until(taken_stages(q), q.until),
        ),
    ensures
        !is_regular(work, q),
{
    let field = category_field(work.context);
    let (taken, all) = (taken_stages(q), stages(q));
    let every = and_until(taken, q.until);
    let whole = all_stages(q);
    if is_regular(work, q) {
        assert(taken.len() <= all.len());
        assert forall|j: int| 0 <= j < taken.len() implies #[trigger] taken[j] == all[j] by {}
        let at = |j: int|
            if j < taken.len() {
                j
            } else {
                all.len() as int
            };
        assert forall|j: int| 0 <= j < every.len() implies 0 <= at(j) < whole.len()
            && #[trigger] every[j] == whole[at(j)] by {
            if j < taken.len() {
                assert(taken[j] == all[j]);
            }
        }
        assert forall|j: int| 0 <= j < every.len() implies (#[trigger] every[j]).events is Some by {
            assert(whole[at(j)].events is Some);
        }
        assert forall|j: int, i: int|
            0 <= j < every.len() && 0 <= i < keys_at(q.by@, every[j]).len() implies (
        #[trigger] keys_at(q.by@, every[j])[i]).field is Some by {
            assert(keys_at(q.by@, whole[at(j)])[i].field is Some);
        }
        assert forall|j: int, k: int| 0 <= j < every.len() && 0 <= k < every.len() implies (
        #[trigger] keys_at(q.by@, every[j])).len() == (#[trigger] keys_at(
            q.by@,
            every[k],
        )).len() by {
            assert(keys_at(q.by@, whole[at(j)]).len() == keys_at(q.by@, whole[at(k)]).len());
        }
        assert forall|n: int| 0 <= n < taken.len() implies #[trigger] asks_no_time(
            field,
            q.by@,
            taken,
            n,
        ) by {
            assert(asks_no_time(field, q.by@, all, n));
            assert(taken[n] == all[n]);
            assert forall|j: int|
                0 <= j < taken.len() && !taken[j].missing && is_keyed(
                    field,
                    q.by@,
                    #[trigger] taken[j],
                ) implies names_of(keys_at(q.by@, taken[n]))[place(
                names_of(keys_at(q.by@, taken[j])),
                field,
            )] != "@timestamp"@ by {
                assert(taken[j] == all[j]);
            }
        }
    }
}

/// Each step that is taken is one of all the stages.
pub(super) proof fn lemma_among(q: Matched, n: int)
    requires
        0 <= n < and_until(taken_stages(q), q.until).len(),
    ensures
        exists|k: int|
            0 <= k < all_stages(q).len() && #[trigger] all_stages(q)[k] == and_until(
                taken_stages(q),
                q.until,
            )[n],
{
    let taken = taken_stages(q);
    assert(taken.len() <= stages(q).len());
    let k = if n < taken.len() {
        n
    } else {
        stages(q).len() as int
    };
    assert(all_stages(q)[k] == and_until(taken, q.until)[n]);
}

/// The first of the steps written out is the first that is written, and the last the last.
proof fn lemma_expanded(terms: Seq<Written>)
    requires
        terms.len() > 0,
    ensures
        expanded(terms).len() >= terms.len(),
        expanded(terms)[0] == terms[0],
        expanded(terms).last() == terms.last(),
    decreases terms.len(),
{
    let before = terms.drop_last();
    if before.len() > 0 {
        lemma_expanded(before);
    } else {
        assert(expanded(before) =~= Seq::empty());
    }
}

/// A missing event written first stands before every event, and one written last, with no
/// `until`, after every event.
proof fn lemma_ends(q: Matched)
    requires
        q.terms@.len() > 0,
        q.terms@[0].missing,
    ensures
        has_leading(q),
        q.until is None && q.terms@.last().missing ==> has_trailing(q),
{
    let written = match q.until {
        Some(until) => q.terms@.push(until),
        None => q.terms@,
    };
    lemma_expanded(written);
    let steps = meant_steps(q);
    assert(steps.len() > 0 && steps[0] == q.terms@[0]);
    let present = |term: Written| !term.missing;
    assert(steps.take(0).filter(present).len() == 0) by {
        reveal(Seq::filter);
        assert(steps.take(0) =~= Seq::empty());
    }
    assert(positives_before(q, 0) == 0);
    if q.until is None && q.terms@.last().missing {
        let at = steps.len() - 1;
        assert(steps[at] == q.terms@.last());
        assert(steps.take(at) =~= steps.drop_last());
        assert(steps.filter(present) == steps.drop_last().filter(present)) by {
            reveal(Seq::filter);
        }
        assert(positives_before(q, at) == positive(q).len());
    }
}

/// Where `until` has no more runs than that, they are the stages.
pub(super) proof fn lemma_taken(q: Matched)
    requires
        q.until matches Some(until) ==> times(until) <= 100,
    ensures
        taken_stages(q) == stages(q),
{
    assert(taken_stages(q) =~= stages(q));
}

} // verus!
#[verus_verify]
impl Work<'_, '_> {
    /// The draft of a sequence: one that gives what Elasticsearch finds, or a box.
    #[verus_spec(r =>
        requires
            old(self).lower.renamed is None,
        ensures
            final(self).context == old(self).context,
            final(self).lower.of_ecs() == old(self).lower.of_ecs(),
            final(self).lower.source == old(self).lower.source,
            final(self).lower.renamed == old(self).lower.renamed,
            final(self).lower.s.alone() == old(self).lower.s.alone(),
            final(self).lower.s.cuts() == old(self).lower.s.cuts(),
            final(self).lower.s.call() == old(self).lower.s.call(),
            final(self).lower.s.follows() == old(self).lower.s.follows(),
            is_left_out(*old(self), *sequence) && is_boxed_sequence(r) || finds_sequence(
                *old(self),
                final(self).lower.s.named(),
                r,
                *sequence,
            ),
            is_never_said(*old(self), *sequence) ==> is_boxed_sequence(r),
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "most of it is what the proof keeps of the loop"
    )]
    #[expect(clippy::manual_map, reason = "Verus reads no closure over `self`")]
    pub(super) fn sequence(&mut self, sequence: &Matched, at: ByteSpan) -> Plan {
        proof_decl! {
            let ghost was = *self;
            let ghost q = *sequence;
            let ghost shared = sequence.by@;
            let ghost taken = taken_stages(*sequence);
            let ghost every = and_until(taken, sequence.until);
            let ghost field = category_field(self.context);
        }
        let all = stages_of(sequence);
        let terms = all.as_slice();
        let written = sequence.terms.len();
        proof_with! { Ghost(taken) }
        let may = may_be_missing(&sequence.by, terms);
        let optional = may
            || match &sequence.until {
                Some(term) => any_optional(&term.by),
                None => false,
            };
        let mut keys: Vec<By> = Vec::new();
        let mut n = 0;
        proof! { assert(terms.len() == taken.len()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= terms@.len(),
                *self == was,
                was.lower.renamed is None,
                shared == sequence.by@,
                reads(terms@, taken),
                keys@.len() == n,
                forall|i: int|
                    0 <= i < n ==> is_by(was, #[trigger] keys@[i], keys_at(shared, taken[i])),
            decreases terms@.len() - n,
        ))]
        while n < terms.len() {
            let term = terms[n];
            proof! { assert(term.by == taken[n as int].by); }
            keys.push(self.keys(&sequence.by, &term.by));
            n += 1;
        }
        let last = match &sequence.until {
            Some(term) => Some(self.keys(&sequence.by, &term.by)),
            None => None,
        };
        proof! {
            assert forall|j: int| 0 <= j < taken.len() implies is_named(
                (#[trigger] keys@[j]).names@,
                keys_at(shared, taken[j]),
            ) by {
                assert(is_by(was, keys@[j], keys_at(shared, taken[j])));
            }
        }
        // Elasticsearch refuses what is irregular.
        proof_with! { Ghost(shared), Ghost(taken) }
        let irregular = self.is_irregular(terms, &keys, sequence.until.as_ref(), last.as_ref());
        if irregular {
            proof! { lemma_irregular(was, q); }
            return self.unread_sequence(sequence, at);
        }
        if self.not_said(sequence, terms, &keys) {
            return self.unread_sequence(sequence, at);
        }
        proof! {
            assert(!is_never_said(was, q));
            assert(is_regular_over(field, shared, taken, every));
            lemma_front(shared, taken, q.until);
        }
        proof_decl! { let ghost plain = keys@; }
        proof! {
            assert forall|j: int| 0 <= j < taken.len() implies (#[trigger] plain[j]).needed@
                == own_needed(keys_at(shared, taken[j])) by {
                assert(is_by(was, plain[j], keys_at(shared, taken[j])));
            }
        }
        proof_with! { Ghost(shared), Ghost(taken) }
        need_alike(terms, &mut keys);
        proof_decl! { let ghost bys = keys@; }
        proof! {
            assert forall|j: int| 0 <= j < taken.len() implies is_named(
                (#[trigger] bys[j]).names@,
                keys_at(shared, taken[j]),
            ) && bys[j].needed@ == needed_of(shared, taken, j) && are_read(
                was,
                bys[j].terms@,
                keys_at(shared, taken[j]),
            ) by {
                assert(is_by(was, plain[j], keys_at(shared, taken[j])));
                assert(bys[j].names == plain[j].names && bys[j].terms == plain[j].terms);
            }
        }
        let last = match last {
            Some(by) => {
                proof! {
                    let until = q.until->0;
                    assert(every[taken.len() as int] == until);
                    assert forall|k: int| 0 <= k < taken.len() implies (#[trigger] keys_at(
                        shared,
                        taken[k],
                    )).len() == by.needed@.len() by {
                        assert(every[k] == taken[k]);
                        assert(keys_at(shared, every[k]).len() == keys_at(
                            shared,
                            every[taken.len() as int],
                        ).len());
                    }
                }
                proof_with! { Ghost(shared), Ghost(taken) }
                let by = until_needs(terms, &keys, by);
                Some(by)
            }
            None => None,
        };
        proof_with! { Ghost(shared), Ghost(taken) }
        let of_keys = of_keys(terms, &keys);
        proof_with! { Ghost(shared), Ghost(taken) }
        let categories = self.category_keys(terms, &keys);
        let mut steps: Vec<Step> = Vec::new();
        let mut keyed = false;
        let mut first: Option<Plan> = None;
        proof_decl! {
            let ghost whole = taken == stages(q);
            let ghost mut asks: Seq<Asks> = Seq::empty();
            let ghost mut inputs: Seq<Plan> = Seq::empty();
            let ghost mut numbers: Seq<Step> = Seq::empty();
            // What the first step asks, as `first_of` is given it.
            let ghost mut opening: Asks = every_row();
            let ghost mut opened: Seq<(Text, formal::Json)> = Seq::empty();
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == bys,
                bys.len() == taken.len(),
                terms@.len() == taken.len(),
                reads(terms@, taken),
                q == *sequence,
                shared == sequence.by@,
                taken == taken_stages(q),
                whole == (taken == stages(q)),
                written == q.terms@.len(),
                written <= taken.len(),
                forall|i: int| 0 <= i < written ==> *#[trigger] terms@[i] == q.terms@[i],
                forall|i: int| 0 <= i < written ==> (#[trigger] taken[i]).runs == q.terms@[i].runs,
                forall|i: int| written <= i < taken.len() ==> (#[trigger] taken[i]).runs is None,
                have_brackets(taken),
                are_fields(shared, taken),
                are_paired(shared, taken),
                forall|j: int|
                    0 <= j < taken.len() ==> #[trigger] asks_no_time(field, shared, taken, j),
                !optional ==> none_optional(shared, taken),
                field == category_field(was.context),
                forall|j: int|
                    0 <= j < taken.len() ==> is_named(
                        (#[trigger] bys[j]).names@,
                        keys_at(shared, taken[j]),
                    ) && bys[j].needed@ == needed_of(shared, taken, j) && are_read(
                        was,
                        bys[j].terms@,
                        keys_at(shared, taken[j]),
                    ),
                are_categories(categories@, field, shared, taken),
                are_parts(of_keys@, shared, taken),
                none_rewritten(shared, taken) ==> are_asked(of_keys@, shared, taken),
                was.lower.renamed is None,
                is_as_before(*self, was),
                self.lower.s.named() == if iter.index() > 0 && q.until is Some {
                    opened
                } else {
                    was.lower.s.named()
                },
                steps@.len() == iter.index(),
                asks.len() == iter.index(),
                inputs.len() == iter.index(),
                numbers.len() == iter.index(),
                keyed == exists|m: int|
                    0 <= m < iter.index() && (#[trigger] bys[m]).terms@.len() > 0,
                whole ==> forall|m: int|
                    0 <= m < iter.index() ==> is_step_of(
                        was,
                        q,
                        self.lower.s.named(),
                        optional,
                        m,
                        #[trigger] bys[m],
                        asks[m],
                        inputs[m],
                        numbers[m],
                        steps@[m],
                    ),
                q.until is None ==> first is None,
                iter.index() > 0 && q.until is Some ==> first is Some && is_first_step(
                    inputs[0],
                    first->0,
                    was,
                    opened,
                    bys[0],
                    opening,
                ) && (whole ==> asks_step(was, q, bys[0], optional, 0, opening)),
        ))]
        for by in keys {
            let n = steps.len();
            let term = terms[n];
            proof_decl! {
                let ghost before = *self;
                let ghost one = by;
                let ghost so_far = numbers;
            }
            proof! {
                assert(one == bys[n as int]);
                assert(is_named(bys[n as int].names@, keys_at(shared, taken[n as int])));
                assert(asks_no_time(field, shared, taken, n as int));
                assert(same_step(*terms@[n as int], taken[n as int]));
                assert(before.context == was.context);
            }
            if !by.terms.is_empty() {
                keyed = true;
            }
            proof_with! { Ghost(shared), Ghost(taken) }
            let mut events = self.events_of_step(term, n, &by, optional, &categories, &of_keys);
            proof_decl! {
                let ghost mine = if are_asked(of_keys@, shared, taken) {
                    before.event_asks(shared, taken, n as int, one, optional)
                } else {
                    before.entry_asks(shared, taken, n as int, one, optional, of_keys@)
                };
                let ghost mut used = mine;
            }
            proof! {
                assert(before.names() == was.names());
                assert(drafts(events, was.names(), mine));
                if whole {
                    lemma_asks_of_step(was, before, q, one, optional, n as int, mine, of_keys@);
                }
            }
            if n == 0 && sequence.until.is_some() {
                proof_decl! { let ghost asked = *self; }
                proof_with! { Ghost(mine) }
                let (found, one_of) = self.first_of(events, &by);
                proof! {
                    let named = self.lower.s.named();
                    used = deeper(mine);
                    opening = mine;
                    opened = named;
                    lemma_first_of_work(found, one_of->0, asked, was, named, one, mine);
                    if whole {
                        lemma_asks_deeper(was, q, one, optional, 0, mine);
                    }
                }
                events = found;
                first = one_of;
            }
            proof! {
                let named = self.lower.s.named();
                if !(n == 0 && q.until is Some) {
                    lemma_drafts_with(events, was.names(), named, used);
                }
            }
            let runs = if n < written { term.runs } else { None };
            proof_decl! { let ghost input = events; }
            let step = numbered(n, events, by.terms, runs);
            proof_decl! { let ghost numbered_step = step; }
            proof_with! { Ghost(taken) }
            let step = self.beside(step, terms, n);
            proof_decl! {
                let ghost asked_of_all = asks;
                let ghost inputs_of_all = inputs;
                let ghost steps_of_all = steps@;
            }
            steps.push(step);
            proof! {
                asks = asks.push(used);
                inputs = inputs.push(input);
                numbers = numbers.push(numbered_step);
                assert(keyed == exists|m: int| 0 <= m < n + 1 && (#[trigger] bys[m]).terms@.len() > 0);
                if whole {
                    let named = self.lower.s.named();
                    assert(taken[n as int].runs == runs) by {
                        if n < written {
                            assert(*terms@[n as int] == q.terms@[n as int]);
                        }
                    }
                    assert(is_step_of(
                        was,
                        q,
                        named,
                        optional,
                        n as int,
                        one,
                        used,
                        input,
                        numbered_step,
                        step,
                    ));
                    assert forall|m: int| 0 <= m < n + 1 implies is_step_of(
                        was,
                        q,
                        named,
                        optional,
                        m,
                        #[trigger] bys[m],
                        asks[m],
                        inputs[m],
                        numbers[m],
                        steps@[m],
                    ) by {
                        if m < n {
                            assert(asks[m] == asked_of_all[m]);
                            assert(inputs[m] == inputs_of_all[m]);
                            assert(numbers[m] == so_far[m]);
                            assert(steps@[m] == steps_of_all[m]);
                        }
                    }
                }
                if q.until is Some {
                    assert(inputs[0] == if n == 0 {
                        input
                    } else {
                        inputs_of_all[0]
                    });
                }
            }
        }
        let last_missing = !terms.is_empty() && terms[terms.len() - 1].missing;
        let within = sequence.within.as_ref();
        let missing = if keyed {
            Some(missing_key(optional))
        } else {
            None
        };
        proof_decl! {
            let ghost all_steps = steps@;
            let ghost lacking = missing;
        }
        let mut plan = self.in_turn(steps, within, missing, last_missing);
        proof_decl! {
            let ghost node = plan;
            let ghost mut ending: Option<(By, Asks, Plan)> = None;
        }
        if let (Some(term), Some(by)) = (&sequence.until, last) {
            proof_decl! {
                let ghost before = *self;
                let ghost one = by;
            }
            let events = self.step(term, &by, optional, true);
            proof_decl! {
                let ghost asked = before.step_asks(*term, one, optional, true);
                let ghost raw = events;
            }
            let events = self.placed(events, term.at);
            proof! { lemma_placed(events.formal(), raw, was.names(), asked); }
            proof_decl! { let ghost ends = events; }
            let events = match first {
                Some(first) => but_for(events, first),
                None => events,
            };
            proof_decl! { let ghost rest = events; }
            proof! {
                ending = Some((one, asked, rest));
                if whole && taken.len() > 0 {
                    assert(every[taken.len() as int] == q.until->0);
                    lemma_reads_until(
                        was,
                        self.lower.s.named(),
                        q,
                        optional,
                        bys[0],
                        opening,
                        inputs[0],
                        first->0,
                        ends,
                        asked,
                        rest,
                    );
                    lemma_until_of(was, before, q, self.lower.s.named(), optional, one, rest);
                }
            }
            plan = with_until(plan, events, by.terms);
        }
        proof_decl! { let ghost whole_plan = plan; }
        let r = self.placed(plan, at);
        proof! {
            let named = self.lower.s.named();
            if q.until matches Some(until) && times(until) > 100 || stages(q).len() == 0 {
                lemma_unclaimed(was, named, r, q);
            } else {
                lemma_taken(q);
                assert(whole);
                lemma_regular(was, q);
                assert(!optional ==> none_optional(shared, all_stages(q))) by {
                    if !optional {
                        lemma_none_optional(shared, taken, q.until);
                    }
                }
                assert(terms@.len() <= usize::MAX);
                lemma_joined(
                    was,
                    named,
                    q,
                    optional,
                    bys,
                    asks,
                    inputs,
                    numbers,
                    all_steps,
                    lacking,
                    last_missing,
                    node,
                    ending,
                    whole_plan,
                    r,
                );
            }
        }
        r
    }
}

#[verus_verify]
impl Work<'_, '_> {
    /// The events of a step, of which each other step asks what it asks of their keys.
    #[verus_spec(r =>
        with
            Ghost(shared): Ghost<Seq<Key>>,
            Ghost(terms): Ghost<Seq<Written>>,
        requires
            old(self).lower.renamed is None,
            n < terms.len(),
            same_step(*term, terms[n as int]),
            have_brackets(terms),
            are_fields(shared, terms),
            are_paired(shared, terms),
            asks_no_time(category_field(old(self).context), shared, terms, n as int),
            !optional ==> none_optional(shared, terms),
            is_named(by.names@, keys_at(shared, terms[n as int])),
            by.needed@ == needed_of(shared, terms, n as int),
            are_categories(categories@, category_field(old(self).context), shared, terms),
            are_parts(of_keys@, shared, terms),
        ensures
            final(self).goes_on(*old(self)),
            drafts(r, old(self).names(), old(self).entry_asks(shared, terms, n as int, *by, optional, of_keys@)),
            are_asked(of_keys@, shared, terms) ==> drafts(
                r,
                old(self).names(),
                old(self).event_asks(shared, terms, n as int, *by, optional),
            ),
            forall|w: World, row: Record|
                #![trigger old(self).event_asks(shared, terms, n as int, *by, optional)(w, row)]
                time_of(old(self).log_of(w), row) is Some && are_taken_apart(
                    old(self).log_of(w),
                    keys_at(shared, terms[n as int]),
                    row,
                ) ==> (old(self).event_asks(shared, terms, n as int, *by, optional)(w, row) && has_keys(
                    old(self).log_of(w),
                    keys_at(shared, terms[n as int]),
                    row,
                )) == is_of_step(old(self).log_of(w), shared, terms, n as int, row),
    )]
    fn events_of_step(
        &mut self,
        term: &Written,
        n: usize,
        by: &By,
        optional: bool,
        categories: &[KeyedCategory<'_>],
        of_keys: &[KeyAsked<'_>],
    ) -> Plan {
        proof_decl! {
            let ghost was = *self;
            let ghost names = self.names();
            let ghost own = self.step_asks(*term, *by, optional, true);
            let ghost mut now = own;
        }
        proof! {
            assert(by.names@.len() == by.needed@.len());
            assert(term.events is Some);
            assert forall|w: World, row: Record| admits(w.module, w.env) implies #[trigger] own(w, row)
                == was.step_asks(terms[n as int], *by, optional, true)(w, row) by {}
        }
        let events = self.step(term, by, optional, true);
        // A missing event is not asked what the others ask of their keys.
        let events = if term.missing {
            events
        } else {
            proof_decl! { let ghost mid = *self; }
            proof! {
                assert forall|w: World, row: Record| admits(w.module, w.env) && #[trigger] own(w, row)
                    implies is_of_asked(mid.log_of(w), shared, terms[n as int], terms[n as int], row) by {
                    lemma_asks_own(was, w, row, shared, *term, *by, optional, true);
                    assert(mid.log_of(w) == was.log_of(w));
                }
            }
            proof_with! { Ghost(shared), Ghost(terms), Ghost(own) }
            let events = self.with_categories(events, n, by, categories);
            proof_decl! { let ghost asked = both(own, mid.of_asked(shared, terms, n as int)); }
            proof_with! { Ghost(shared), Ghost(terms), Ghost(asked) }
            let events = self.with_keys(events, n, by, of_keys);
            proof! { now = both(asked, mid.meets_entries(shared, terms, of_keys@, n as int)); }
            proof! {
                assert forall|w: World, row: Record| admits(w.module, w.env) implies #[trigger] now(w, row)
                    == was.entry_asks(shared, terms, n as int, *by, optional, of_keys@)(w, row) by {
                    assert(mid.log_of(w) == was.log_of(w));
                    assert(mid.of_asked(shared, terms, n as int)(w, row) == was.of_asked(shared, terms, n as int)(w, row));
                    lemma_same_entries(mid, was, w, row, shared, terms, of_keys@, n as int);
                }
            }
            events
        };
        let r = self.placed(events, term.at);
        proof! {
            let all = was.event_asks(shared, terms, n as int, *by, optional);
            let entries = was.entry_asks(shared, terms, n as int, *by, optional, of_keys@);
            lemma_same(events, names, now, entries);
            lemma_placed(r.formal(), events, names, entries);
            if are_asked(of_keys@, shared, terms) {
                assert forall|w: World, row: Record| admits(w.module, w.env) implies #[trigger] entries(w, row)
                    == all(w, row) by {
                    if !terms[n as int].missing {
                        lemma_meets_all(was, w, row, of_keys@, shared, terms, n as int);
                    }
                }
                lemma_same(r, names, entries, all);
            }
            assert forall|w: World, row: Record|
                #![trigger was.event_asks(shared, terms, n as int, *by, optional)(w, row)]
                time_of(was.log_of(w), row) is Some && are_taken_apart(
                    was.log_of(w),
                    keys_at(shared, terms[n as int]),
                    row,
                ) implies (all(w, row) && has_keys(was.log_of(w), keys_at(shared, terms[n as int]), row))
                    == is_of_step(was.log_of(w), shared, terms, n as int, row) by {
                lemma_is_step(was, w, row, shared, terms, n as int, *by, optional);
            }
        }
        r
    }
}

#[verus_verify]
impl Work<'_, '_> {
    /// The steps one after the other, as far apart as `maxspan` lets them.
    #[verus_spec(r =>
        ensures
            is_turned(
                r.formal(),
                Turned {
                    steps: steps@,
                    order: order_said(self.context, Place::Last),
                    language: self.lower.s.follows().says().language,
                    within: match within {
                        Some(within) => Some(*within),
                        None => None,
                    },
                    missing: missing_key,
                    last_missing,
                },
            ),
    )]
    fn in_turn(
        &self,
        steps: Vec<Step>,
        within: Option<&Length>,
        missing_key: Option<Choice<MissingKey>>,
        last_missing: bool,
    ) -> Plan {
        proof_decl! {
            let ghost language = self.lower.s.follows().says().language;
            let ghost taken = steps@;
        }
        let within = match within {
            Some(written) => {
                let limit = match nanoseconds(written) {
                    Some(length) => {
                        let limit = Limit::stated(Duration(length));
                        proof! { lemma_stated_span(limit.formal(), *written, language); }
                        limit
                    }
                    None => {
                        let why = self.lower.s.followed().unknown("maxspan");
                        let limit = Limit::any(&why, None);
                        proof! { lemma_open_span(limit.formal(), why, *written, language); }
                        limit
                    }
                };
                Some((limit, Choice::of(Edge::Stays)))
            }
            None => None,
        };
        let keyed = missing_key.is_some();
        let why = self.lower.s.followed().unknown("ties");
        let ties = Choice::open(&why, StepTies::Pick, StepTies::Apart);
        proof! { lemma_ties(ties.formal(), why, language); }
        let order = self.ordered(Place::Last);
        proof_decl! { let ghost (order_of, ties_of) = (order.formal(), ties.formal()); }
        let of = Sequence {
            order,
            ties,
            within,
            pick: Choice::of(PickKind::Pending),
            missing_key,
        };
        proof_decl! {
            let ghost limits = match &of.within {
                Some((within, edge)) => Some((within.formal(), edge.formal())),
                None => None,
            };
            let ghost lacking = match &of.missing_key {
                Some(missing) => Some(missing.formal()),
                None => None,
            };
            let ghost pick = of.pick.formal();
        }
        let mut plan = Plan::sequence(steps, of);
        proof_decl! { let ghost first = plan.formal(); }
        if keyed {
            plan = plan.with("list_key", ListKey::Each);
        }
        proof_decl! { let ghost second = plan.formal(); }
        if last_missing {
            plan = plan.with("settled", false);
        }
        proof! {
            lemma_turned(
                first,
                second,
                plan.formal(),
                each_of(taken),
                order_of,
                ties_of,
                pick,
                limits,
                lacking,
                last_missing,
            );
        }
        plan
    }
}

#[verus_verify]
impl Work<'_, '_> {
    /// A sequence that is not lowered, whole: one that only both ends rule out,
    /// one with `until` after a missing event, one that is irregular, which
    /// Elasticsearch refuses, one with a step that nests too deep or loses its `or`,
    /// or one with a tiebreaker and a missing event before several runs.
    #[verus_spec(r =>
        ensures
            *final(self) == *old(self),
            is_boxed_sequence(r),
    )]
    fn unread_sequence(&mut self, sequence: &Matched, at: ByteSpan) -> Plan {
        let of = Argument::Of(Term::text(&sequence.text));
        let of = Boxed::new("sequence", Why::Unsupported, vec![of]);
        proof_decl! { let ghost called = of; }
        let inputs = vec![self.source()];
        proof_decl! { let ghost over = inputs@; }
        let plan = Plan::boxed(of, inputs, BoxRows::Any);
        proof_decl! { let ghost node = plan; }
        let r = self.placed(plan, at);
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies (
            p matches means::Plan::Opaque { call, .. } && call.name == "sequence"@) by {
                lemma_dressed_plan(r.formal(), node.formal(), p);
                let box_of = called.says().insert(1, ("inputs"@, each_of(over))).push(
                    ("rows"@, BoxRows::Any.formal()),
                );
                assert(box_of + Seq::<(Seq<char>, formal::Json)>::empty() =~= box_of);
                lemma_box_says(
                    called,
                    each_of(over),
                    BoxRows::Any.formal(),
                    None,
                    node.formal(),
                    p,
                );
            }
        }
        r
    }
}

#[verus_verify]
impl Work<'_, '_> {
    /// Whether a row can follow that of the step before it: of two events of one
    /// time of which one lacks the field that breaks ties, Elasticsearch may miss
    /// the second. `None` where no field breaks ties, or no step is before it.
    #[verus_spec(r =>
        requires
            before matches Some(n) ==> n < usize::MAX,
        ensures
            r is Some <==> self.context.tiebreaker is Some && before is Some,
            r matches Some(p) ==> tells_always(
                p.formal(),
                may_follow(
                    time_column(self.context),
                    tie_column(self.context)->0,
                    before->0 as int,
                    open_named(self.lower.s.follows().says().language, "tiebreaker"@),
                ),
            ),
    )]
    fn follows(&self, before: Option<usize>) -> Option<Predicate> {
        let (Some(column), Some(n)) = (self.breaker(), before) else {
            return None;
        };
        let steps = [Some(n)];
        let other_time = self.at_other_times(&steps);
        let step = step_name(n + 1);
        let own = Term::field(&column, None);
        let theirs = Term::field(&column, Some(&step));
        proof_decl! { let ghost (mine_of, their_of) = (own, theirs); }
        let has = vec![Predicate::present(own), Predicate::present(theirs)];
        proof_decl! { let ghost both = has@; }
        let both_have = Predicate::all(has);
        let found = Predicate::literal(Truth::True);
        let missed = Predicate::literal(Truth::False);
        proof_decl! { let ghost (yes, no) = (found, missed); }
        let unknown = self.lower.s.followed().unknown("tiebreaker");
        let either = Predicate::open(&unknown, found, missed);
        let of = vec![other_time, both_have, either];
        proof_decl! { let ghost parts = of@; }
        let r = Predicate::some_of(of);
        proof! {
            let time = time_column(self.context);
            let tie = tie_column(self.context)->0;
            let open = open_named(self.lower.s.follows().says().language, "tiebreaker"@);
            let holds = may_follow(time, tie, n as int, open);
            assert forall|p: means::Predicate, w: World, at: Scope|
                #![trigger says(r.formal(), p), tells(w, p, at, holds(w, at))]
                says(r.formal(), p) implies tells(w, p, at, holds(w, at)) by {
                let ps = p->Any_0;
                assert(says(parts[0].formal(), ps[0]));
                assert(says(parts[1].formal(), ps[1]));
                assert(says(parts[2].formal(), ps[2]));
                let apart = is_apart_from(w, at, time, steps@);
                assert(apart == !is_same_time(w, held(at.row, time), held(row_at(at, n as int), time))) by {
                    assert(steps@ =~= seq![Some(n)]);
                    assert(steps@[0] is Some);
                }
                assert(tells(w, ps[0], at, apart_from(time, steps@)(w, at)));
                let (a, b) = (held(at.row, tie), held(row_at(at, n as int), tie));
                lemma_both_there(w, ps[1], at, both, mine_of, their_of, tie, name_of_step(n as int), a, b);
                let q = ps[2]->Open_0;
                let of = q.candidates->0;
                assert(says(yes.formal(), of[0]));
                assert(says(no.formal(), of[1]));
                lemma_literal_tells(w, Truth::True, at);
                lemma_literal_tells(w, Truth::False, at);
                lemma_open_tells(w, q, at, true, false);
                let hold = seq![apart, there(a) && there(b), !second(w.env, open)];
                assert(tells(w, ps[2], at, hold[2]));
                lemma_any_tells(w, ps, at, hold);
                assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == holds(w, at)) by {
                    if holds(w, at) {
                        assert(hold[0] || hold[1] || hold[2]);
                    }
                }
            }
        }
        Some(r)
    }

    /// A step with what is asked of it beside the others.
    #[verus_spec(r =>
        with
            Ghost(terms): Ghost<Seq<Written>>,
        requires
            reads(all@, terms),
            n < terms.len(),
        ensures
            is_asked(
                step.formal(),
                r.formal(),
                terms[n as int].missing,
                where_of(
                    time_column(self.context),
                    tie_column(self.context),
                    open_named(self.lower.s.follows().says().language, "tiebreaker"@),
                    terms,
                    n as int,
                ),
            ),
    )]
    fn beside(&self, step: Step, all: &[&Written], n: usize) -> Step {
        if all[n].missing {
            proof_with! { Ghost(terms) }
            let step = self.forbidden(step, all, n);
            return step;
        }
        proof_with! { Ghost(terms) }
        let before = last_present(all, n);
        proof_decl! { let ghost given = step.formal(); }
        match self.follows(before) {
            Some(follows) => {
                proof_decl! { let ghost meets = follows.formal(); }
                let r = step.only(follows);
                proof! { lemma_asked_only(given, meets, r.formal()); }
                r
            }
            None => step,
        }
    }

    /// The step of a missing event. It is looked for by time alone, so one at
    /// the time of an event beside it is not between them.
    #[verus_spec(r =>
        with
            Ghost(terms): Ghost<Seq<Written>>,
        requires
            reads(all@, terms),
            n < terms.len(),
        ensures
            is_asked(
                step.formal(),
                r.formal(),
                true,
                match tie_column(self.context) {
                    Some(_) => Some(apart_from(time_column(self.context), around(terms, n as int))),
                    None => None,
                },
            ),
    )]
    fn forbidden(&self, step: Step, all: &[&Written], n: usize) -> Step {
        proof_decl! { let ghost given = step.formal(); }
        let step = step.forbidden();
        proof_decl! { let ghost one = step.formal(); }
        let step = step.with("ties", StepTies::Apart);
        proof_decl! { let ghost two = step.formal(); }
        // The field that breaks ties does not put it between them either. A step
        // that finds nothing has no time, so these are the nearest that find an
        // event. Of a step of several, a forbidden step reads the last row,
        // which is the one beside it on this side.
        proof_with! { Ghost(terms) }
        let before = last_present(all, n);
        proof_with! { Ghost(terms) }
        let after = next_present(all, n);
        match self.context.tiebreaker {
            Some(_) => {
                let steps = [before, after];
                proof! {
                    broadcast use vstd::slice::group_slice_axioms;
                    assert(steps@ =~= seq![before, after] && terms.len() == all@.len() && all@.len() == all.len());
                }
                let apart = self.at_other_times(&steps);
                proof_decl! { let ghost meets = apart.formal(); }
                let r = step.only(apart);
                proof! {
                    assert(steps@ =~= around(terms, n as int));
                    lemma_asked_forbidden(given, one, two, r.formal());
                    lemma_asked_only_after(given, two, meets, r.formal(), apart_from(time_column(self.context), steps@));
                }
                r
            }
            None => {
                proof! { lemma_asked_forbidden(given, one, two, two); }
                step
            }
        }
    }
}

#[verus_verify]
impl Work<'_, '_> {
    /// The events of the first step, by a name, and the first of all that have its
    /// keys: Elasticsearch looks for `until` after that one.
    #[verus_spec(r =>
        with
            Ghost(asks): Ghost<Asks>,
        requires
            old(self).lower.renamed is None,
            by.names@.len() == by.needed@.len(),
            drafts(events, old(self).names(), asks),
        ensures
            final(self).context == old(self).context,
            final(self).lower.of_ecs() == old(self).lower.of_ecs(),
            final(self).lower.source == old(self).lower.source,
            final(self).lower.renamed == old(self).lower.renamed,
            final(self).lower.s.named() == old(self).lower.s.named().push(
                ("first_step"@, events.formal()),
            ),
            final(self).lower.s.alone() == old(self).lower.s.alone(),
            final(self).lower.s.cuts() == old(self).lower.s.cuts(),
            final(self).lower.s.call() == old(self).lower.s.call(),
            final(self).lower.s.follows() == old(self).lower.s.follows(),
            r.1 matches Some(first) && is_first_step(
                r.0,
                first,
                *old(self),
                final(self).lower.s.named(),
                *by,
                asks,
            ),
    )]
    fn first_of(&mut self, events: Plan, by: &By) -> (Plan, Option<Plan>) {
        proof_decl! {
            let ghost was = *self;
            let ghost input = events;
        }
        let events = self.lower.s.plan("first_step", events, false);
        proof_decl! {
            let ghost names = was.names();
            let ghost named = self.lower.s.named();
            let ghost mut so = deeper(asks);
            let ghost wanted = needed_names(*by, by.names@.len() as int);
        }
        proof! {
            assert(named[named.len() - 1] == ("first_step"@, input.formal()));
            lemma_named_reads(events, "first_step"@, input, names, named, asks);
        }
        let mut keyed = events.again();
        proof! { lemma_same_with(events, keyed, names, named, so); }
        let have = self.has_needed(by);
        proof_decl! { let ghost parts = have@; }
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == parts,
                parts.len() == wanted.len(),
                forall|i: int| 0 <= i < parts.len() ==> passes(
                    #[trigger] parts[i],
                    self.has_value(wanted[i]),
                ),
                drafts_with(keyed, names, named, so),
                forall|w: World, row: Record|
                    #[trigger] so(w, row) == (deeper(asks)(w, row) && self.has_all(
                        wanted.take(iter.index() as int),
                    )(w, row)),
        ))]
        for has in have {
            proof_decl! { let ghost (input, meets, k) = (keyed, has, iter.index() as int); }
            keyed = keyed.filter(has);
            proof! {
                let value = self.has_value(wanted[k]);
                lemma_filter_with(keyed, input, meets, names, named, so, value);
                let next = both(so, value);
                assert forall|w: World, row: Record| #[trigger]
                    next(w, row) == (deeper(asks)(w, row) && self.has_all(wanted.take(k + 1))(
                        w,
                        row,
                    )) by {
                    let (less, more) = (wanted.take(k), wanted.take(k + 1));
                    assert(more =~= less.push(wanted[k]));
                    if self.has_all(more)(w, row) {
                        assert forall|i: int| 0 <= i < less.len() implies there(
                            field_of(self.log_of(w), #[trigger] less[i], row),
                        ) by {
                            assert(more[i] == less[i]);
                        }
                        assert(more[k] == wanted[k]);
                    }
                    if self.has_all(less)(w, row) && value(w, row) {
                        assert forall|i: int| 0 <= i < more.len() implies there(
                            field_of(self.log_of(w), #[trigger] more[i], row),
                        ) by {
                            if i < k {
                                assert(more[i] == less[i]);
                            }
                        }
                    }
                }
                so = next;
            }
        }
        proof_decl! { let ghost all = both(deeper(asks), was.has_every(*by)); }
        proof! {
            assert(wanted.take(parts.len() as int) =~= wanted);
            assert forall|w: World, row: Record| admits(w.module, w.env) implies #[trigger] so(w, row)
                == all(w, row) by {
                assert(self.log_of(w) == was.log_of(w));
                assert(was.has_every(*by)(w, row) == self.has_every(*by)(w, row));
            }
            lemma_asked_with(keyed, names, named, so, all);
        }
        proof_decl! { let ghost input = keyed; }
        let order = self.ordered(Place::Last);
        proof_decl! { let ghost by_order = order.formal(); }
        let n = Limit::stated(1);
        proof_decl! { let ghost one = n.formal(); }
        let first = keyed.keep(n, Keys::None, order);
        proof! {
            let none = formal::Json::List(Seq::empty());
            assert(each_of(Seq::<Term>::empty()) == none) by {
                assert(Seq::<Term>::empty().map_values(|v: Term| v.formal()) =~= Seq::<formal::Json>::empty());
            }
            assert(seq![("input"@, input.formal()), ("n"@, one), ("per"@, each_of(Keys::<Term>::None.of()))]
                + Keys::<Term>::None.options() + seq![("order"@, by_order)]
                =~= seq![("input"@, input.formal()), ("n"@, one), ("per"@, none), ("order"@, by_order)]);
            lemma_first_kept(first.formal(), input, by_order, one, was, named, all);
        }
        (events, Some(first))
    }
}

#[verus_verify]
impl Work<'_, '_> {
    /// Whether another step's category or condition is asked of step `n` too.
    #[verus_spec(
        requires
            n < terms@.len(),
            keys@.len() == terms@.len(),
    )]
    fn asked_of_step(&self, keys: &[By], terms: &[&Written], n: usize) -> bool {
        if terms[n].missing {
            return false;
        }
        let field = self.category();
        let mut m = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                m <= terms@.len(),
                keys@.len() == terms@.len(),
            decreases terms@.len() - m,
        ))]
        while m < terms.len() {
            let term = terms[m];
            if m != n && !term.missing {
                let names = &keys[m].names;
                let categorised = match &term.events {
                    Some(events) => events.category.is_some(),
                    None => false,
                };
                if categorised && position_of(names, field).is_some() {
                    return true;
                }
                let parts = conjuncts(term);
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= parts@.len(),
                    decreases parts@.len() - i,
                ))]
                while i < parts.len() {
                    if asked_place(parts[i], names).is_some() {
                        return true;
                    }
                    i += 1;
                }
            }
            m += 1;
        }
        false
    }
}

#[verus_verify]
impl Work<'_, '_> {
    /// Whether no sequence of a module says what a sequence finds.
    #[verus_spec(r =>
        requires
            reads(terms@, taken_stages(*sequence)),
            forall|i: int|
                0 <= i < sequence.terms@.len() ==> *#[trigger] terms@[i] == sequence.terms@[i],
            keys@.len() == terms@.len(),
        ensures
            r ==> is_left_out(*self, *sequence),
            is_never_said(*self, *sequence) ==> r,
    )]
    #[expect(clippy::collapsible_if, reason = "Verus reads no `let` chain")]
    fn not_said(&self, sequence: &Matched, terms: &[&Written], keys: &[By]) -> bool {
        proof_decl! {
            let ghost taken = taken_stages(*sequence);
            let ghost every = and_until(taken, sequence.until);
        }
        let written = sequence.terms.len();
        let first_missing = written > 0 && sequence.terms[0].missing;
        // Only a missing event at each end rules out such a sequence together, which
        // no forbidden step says.
        let ends = written > 0 && sequence.terms[written - 1].missing;
        // After a missing event, Elasticsearch forgets each `until` event that comes before
        // the last event of the first step that finds one.
        if first_missing && (ends || sequence.until.is_some()) {
            proof! {
                lemma_ends(*sequence);
                assert forall|w: World| is_not_said(#[trigger] self.log_of(w), *sequence) by {}
            }
            return true;
        }
        // A forbidden step reads the last row of a step of several, and the time
        // of its first is what a missing event before it is told apart by.
        if self.context.tiebreaker.is_some() {
            proof! {
                assert(taken.len() == terms@.len());
                assert forall|i: int| 0 <= i < written implies (#[trigger] terms@[i]).runs == taken[i].runs by {
                    assert(taken[i] == sequence.terms@[i]);
                }
            }
            proof_with! { Ghost(taken) }
            let before = missing_before_runs(terms, written);
            if before {
                proof! {
                    let n = choose|n: int| is_runs_after_missing(taken, n);
                    assert(taken.len() <= stages(*sequence).len());
                    assert(stages(*sequence)[n] == taken[n]);
                    assert(stages(*sequence)[n - 1] == taken[n - 1]);
                    assert forall|w: World| is_not_said(#[trigger] self.log_of(w), *sequence) by {}
                }
                return true;
            }
        }
        proof! {
            // Neither of the two cases above is so.
            assert(!is_never_said(*self, *sequence));
        }
        // What a step that nests too deep asks of its keys is not known.
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= terms@.len(),
                reads(terms@, taken),
                taken == taken_stages(*sequence),
                every == and_until(taken, sequence.until),
            decreases terms@.len() - n,
        ))]
        while n < terms.len() {
            if too_deep(terms[n]) {
                proof! {
                    assert(every[n as int] == taken[n as int]);
                    assert(is_deep(every[n as int]));
                    lemma_among(*sequence, n as int);
                }
                return true;
            }
            n += 1;
        }
        if let Some(until) = &sequence.until {
            if too_deep(until) {
                proof! {
                    assert(every[taken.len() as int] == *until);
                    lemma_among(*sequence, taken.len() as int);
                }
                return true;
            }
        }
        // A step that loses its alternatives reads every event.
        self.loses_or(sequence, terms, keys)
    }

    /// Whether a step or `until` loses its alternatives: Elasticsearch puts what
    /// else it asks of a step beside them, and they then need not hold.
    #[verus_spec(r =>
        requires
            reads(terms@, taken_stages(*sequence)),
            keys@.len() == terms@.len(),
        ensures
            r ==> is_left_out(*self, *sequence),
    )]
    #[expect(clippy::collapsible_if, reason = "Verus reads no `let` chain")]
    fn loses_or(&self, sequence: &Matched, terms: &[&Written], keys: &[By]) -> bool {
        proof_decl! {
            let ghost taken = taken_stages(*sequence);
            let ghost every = and_until(taken, sequence.until);
        }
        let by = sequence.by.as_slice();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= terms@.len(),
                reads(terms@, taken),
                taken == taken_stages(*sequence),
                every == and_until(taken, sequence.until),
                keys@.len() == terms@.len(),
            decreases terms@.len() - n,
        ))]
        while n < terms.len() {
            let term = terms[n];
            if open_or(term.events.as_ref())
                && all_optional(by)
                && all_optional(&term.by)
                && !self.asked_of_step(keys, terms, n)
            {
                proof! {
                    assert(every[n as int] == taken[n as int]);
                    assert(may_lose(every[n as int]));
                    lemma_among(*sequence, n as int);
                }
                return true;
            }
            n += 1;
        }
        if let Some(until) = &sequence.until {
            if open_or(until.events.as_ref()) {
                proof! {
                    assert(every[taken.len() as int] == *until);
                    lemma_among(*sequence, taken.len() as int);
                }
                return true;
            }
        }
        false
    }
}

/// Whether every key is one that an event may be without.
#[verus_spec()]
fn all_optional(keys: &[Key]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        if !optional_key(&keys[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// The last step before step `n` that has an event.
#[verus_spec(r =>
    with
        Ghost(terms): Ghost<Seq<Written>>,
    requires
        reads(all@, terms),
        n <= terms.len(),
    ensures
        place_of(r) == present_before(terms, n as int),
        r matches Some(m) ==> m < n,
)]
fn last_present(all: &[&Written], n: usize) -> Option<usize> {
    let mut i = n;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n <= terms.len(),
            reads(all@, terms),
            present_before(terms, i as int) == present_before(terms, n as int),
        decreases i,
    ))]
    while i > 0 {
        if !all[i - 1].missing {
            return Some(i - 1);
        }
        i -= 1;
    }
    None
}

/// The first step from step `n` on that has an event.
#[verus_spec(r =>
    with
        Ghost(terms): Ghost<Seq<Written>>,
    requires
        reads(all@, terms),
        n <= terms.len(),
    ensures
        place_of(r) == present_from(terms, n as int),
        r matches Some(m) ==> m < terms.len(),
)]
fn next_present(all: &[&Written], n: usize) -> Option<usize> {
    let mut i = n;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= i <= terms.len(),
            reads(all@, terms),
            present_from(terms, i as int) == present_from(terms, n as int),
        decreases terms.len() - i,
    ))]
    while i < all.len() {
        if !all[i].missing {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The steps that are matched: `until [..] with runs=n` is that many steps less
/// one, and then `until`. Each of those is read as `until` is, but for its `runs`, which a
/// step of `until` has none of.
#[verus_spec(r =>
    ensures
        reads(r@, taken_stages(*sequence)),
        forall|i: int|
            0 <= i < sequence.terms@.len() ==> *#[trigger] r@[i] == sequence.terms@[i],
)]
fn stages_of(sequence: &Matched) -> Vec<&Written> {
    let mut all: Vec<&Written> = Vec::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= sequence.terms@.len(),
            all@.len() == n,
            forall|i: int| 0 <= i < n ==> *#[trigger] all@[i] == sequence.terms@[i],
        decreases sequence.terms@.len() - n,
    ))]
    while n < sequence.terms.len() {
        all.push(&sequence.terms[n]);
        n += 1;
    }
    if let Some(until) = &sequence.until {
        // beyond: Elasticsearch refuses more than 100 runs.
        let runs = match until.runs {
            Some(runs) if runs > MOST_RUNS => MOST_RUNS,
            Some(runs) if runs > 1 => runs,
            _ => 1,
        };
        let mut one = 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= one <= runs <= MOST_RUNS,
                all@.len() == sequence.terms@.len() + one - 1,
                forall|i: int| 0 <= i < sequence.terms@.len() ==> *#[trigger] all@[i] == sequence.terms@[i],
                forall|i: int| sequence.terms@.len() <= i < all@.len() ==> *#[trigger] all@[i] == *until,
            decreases runs - one,
        ))]
        while one < runs {
            all.push(until);
            one += 1;
        }
    }
    all
}

/// Whether a missing event stands before a step of several runs. Only the first `written`
/// steps are written with their runs.
#[verus_spec(r =>
    with
        Ghost(terms): Ghost<Seq<Written>>,
    requires
        reads(all@, terms),
        written <= terms.len(),
        forall|i: int| 0 <= i < written ==> (#[trigger] all@[i]).runs == terms[i].runs,
        forall|i: int| written <= i < terms.len() ==> (#[trigger] terms[i]).runs is None,
    ensures
        r == exists|i: int| is_runs_after_missing(terms, i),
)]
fn missing_before_runs(all: &[&Written], written: usize) -> bool {
    let mut missing = false;
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= terms.len(),
            reads(all@, terms),
            written <= terms.len(),
            forall|i: int| 0 <= i < written ==> (#[trigger] all@[i]).runs == terms[i].runs,
            forall|i: int| written <= i < terms.len() ==> (#[trigger] terms[i]).runs is None,
            missing == (n > 0 && terms[n - 1].missing),
            forall|i: int| 0 <= i < n ==> !#[trigger] is_runs_after_missing(terms, i),
        decreases terms.len() - n,
    ))]
    while n < all.len() {
        let term = all[n];
        let several = n < written && matches!(term.runs, Some(runs) if runs > 1);
        proof! {
            assert(several == (times(terms[n as int]) > 1)) by {
                if n >= written {
                    assert(terms[n as int].runs is None);
                }
            }
        }
        if term.missing {
            missing = true;
        } else if missing && several {
            proof! { assert(is_runs_after_missing(terms, n as int)); }
            return true;
        } else {
            missing = false;
        }
        n += 1;
    }
    false
}

/// The nanoseconds of a `maxspan`.
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> nanos_said(*length) == Some(n as int),
        r is None ==> nanos_said(*length) is None,
)]
fn nanoseconds(length: &Length) -> Option<i64> {
    proof! {
        reveal_strlit("ms");
        reveal_strlit("s");
        reveal_strlit("m");
        reveal_strlit("h");
        reveal_strlit("d");
    }
    let count: i64 = count_of(length.count.as_str())?;
    let Some(unit) = &length.unit else {
        return None;
    };
    let unit = unit.as_str();
    let unit = if unit == "ms" {
        1_000_000
    } else if unit == "s" {
        1_000_000_000
    } else if unit == "m" {
        60_000_000_000
    } else if unit == "h" {
        3_600_000_000_000
    } else if unit == "d" {
        86_400_000_000_000
    } else {
        return None;
    };
    count.checked_mul(unit)
}

/// The count of a `maxspan`, as `str::parse::<i64>` reads it.
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> count_said(text@) == Some(n as int),
        r is None ==> count_said(text@) is None,
)]
fn count_of(text: &str) -> Option<i64> {
    let mut all = text.chars();
    if let Some('-') = all.next() {
        let digits = all.as_str();
        proof! { assert(digits@ =~= text@.drop_first()); }
        // A second sign is none that `str::parse` takes.
        let mut after = digits.chars();
        if let Some('+') = after.next() {
            return None;
        }
        let n = decimal_u64(digits)?;
        0_i64.checked_sub_unsigned(n)
    } else {
        i64::try_from(decimal_u64(text)?).ok()
    }
}

/// Some events but for one.
#[verus_spec(r =>
    ensures
        is_but_for(r.formal(), events.formal(), one.formal()),
)]
fn but_for(events: Plan, one: Plan) -> Plan {
    let (left, right) = (Term::field("$id", None), Term::field("$id", None));
    proof_decl! { let ghost (input, other, mine, theirs) = (events, one, left, right); }
    let same = Keys::by(vec![(left, right)], MissingKey::Drop);
    let r = Plan::join(JoinKind::Anti, events, one, same);
    proof! {
        assert(same.of() =~= seq![(mine, theirs)]);
        assert(seq![
            ("kind"@, JoinKind::Anti.formal()),
            ("left"@, input.formal()),
            ("right"@, other.formal()),
            ("on"@, each_equal(same.of())),
        ] + same.options() =~= seq![
            ("kind"@, JoinKind::Anti.formal()),
            ("left"@, input.formal()),
            ("right"@, other.formal()),
            ("on"@, each_equal(seq![(mine, theirs)])),
            ("missing_key"@, MissingKey::Drop.formal()),
        ]);
        lemma_but_for_node(r.formal(), input.formal(), other.formal(), mine, theirs);
    }
    r
}

/// A step by its number, from 1, and how many times it stands.
#[verus_spec(r =>
    requires
        n < usize::MAX,
    ensures
        is_numbered(r.formal(), n as int, events.formal(), by@, runs),
)]
pub(super) fn numbered(n: usize, events: Plan, by: Vec<Term>, runs: Option<i64>) -> Step {
    proof_decl! { let ghost (input, keys) = (events.formal(), by@); }
    let step = Step::new(&step_name(n + 1), events, by);
    proof_decl! { let ghost first = step.formal(); }
    let step = match runs {
        Some(runs) if runs > 1 => step.with("times", int(runs)),
        _ => step,
    };
    proof! { lemma_numbered(first, step.formal(), n as int, input, keys, runs); }
    step
}

/// A sequence that ends before some events of its key.
#[verus_spec(r =>
    ensures
        put_in(plan.formal(), "until"@, until_said(events.formal(), by@), r.formal()),
)]
fn with_until(plan: Plan, events: Plan, by: Vec<Term>) -> Plan {
    proof_decl! { let ghost (input, keys) = (events.formal(), by@); }
    let mut all = Vec::with_capacity(by.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == keys,
            all@.len() == iter.index(),
            forall|i: int| 0 <= i < all@.len() ==> json(#[trigger] all@[i]) == keys[i].formal(),
    ))]
    for term in by {
        all.push(term.json());
    }
    let by = list(all);
    proof! { assert(json(by)->List_0 =~= each_of(keys)->List_0); }
    let until = object(vec![
        ("input", events.json()),
        ("by", by),
        ("edges", Edges::RightOpen.json()),
    ]);
    proof! { assert(json(until)->Object_0 =~= until_said(input, keys)->Object_0); }
    plan.with("until", until)
}

#[cfg(test)]
mod tests {
    use super::count_of;

    /// `count_of` reads what `str::parse::<i64>` reads.
    #[test]
    fn a_count_is_read_as_str_parse_reads_it() {
        for text in [
            "",
            "0",
            "007",
            "5",
            "+5",
            "-5",
            "-0",
            "+",
            "-",
            "++5",
            "-+5",
            "+-5",
            "--5",
            "1.5",
            "1e3",
            " 5",
            "5 ",
            "9223372036854775807",
            "9223372036854775808",
            "-9223372036854775808",
            "-9223372036854775809",
            "18446744073709551616",
        ] {
            assert_eq!(count_of(text), text.parse::<i64>().ok(), "{text:?}");
        }
    }
}
