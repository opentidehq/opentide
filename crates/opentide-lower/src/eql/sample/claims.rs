//! What is claimed of the plan of a whole `sample`: that it gives a row for each sample that
//! Elasticsearch finds (`finds_sample`), or is a box for a reason that has a name
//! (`is_left_out_sample`).
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::Sample;
use opentide_semantics::env::{Fate, Scope, Stop, Table};
use opentide_semantics::formed::admits;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::sequence::{Found, Search, rows_of};
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use super::{all_alike, none_alike};
use crate::eql::Work;
use crate::eql::category_field;
use crate::eql::meaning::samples::{
    finds, is_optimized, is_paged, is_refused, is_refused_keys, is_retyped, is_signed_zero,
    is_untyped,
};
use crate::eql::meaning::sequences::Occurrence;
use crate::eql::meaning::steps::{Log, keys_at, names_of, parts_of, reads_only};
use crate::eql::mirrors::{are_apart, are_occurrences};
use crate::eql::nodes::name_of_step;
use crate::eql::nodes::tables::are_all_taken_apart;
use crate::eql::steps::{
    are_fields, are_paired, asks_no_time, has_optional_key, have_brackets, is_keyed, needed_of,
};
use crate::eql::whole::is_deep;
use crate::form::{Plan, Value as _};
use crate::made::says_plan;

verus! {

/// Whether something is claimed of what a sample finds in a log: events of an identity of
/// their own, none of the names of `meaning::samples` (a sample Elasticsearch refuses or may
/// rewrite, more keys than a page, keys of a mapping that is not spoken of, of fields of
/// unlike types, or a negative zero), and keys taken apart as an index does.
pub(in crate::eql) open(in crate::eql) spec fn is_claimed_sample(log: Log, q: Sample) -> bool {
    &&& are_apart(log)
    &&& !is_refused(q)
    &&& !is_refused_keys(log, q)
    &&& !is_optimized(q)
    &&& !is_paged(log, q)
    &&& !is_untyped(log, q)
    &&& !is_retyped(log, q)
    &&& !is_signed_zero(log, q)
    &&& forall|n: int|
        0 <= n < q.terms@.len() ==> are_all_taken_apart(log, keys_at(q.by@, #[trigger] q.terms@[n]))
}

/// Whether a table has one row for each of the samples that Elasticsearch finds, with the
/// columns of its events under the names of their steps.
pub(in crate::eql) open(in crate::eql) spec fn is_found_sample(
    of: Fate<Table>,
    log: Log,
    q: Sample,
) -> bool {
    exists|x: Search, found: Seq<Found>, occurrences: Seq<Occurrence>|
        {
            &&& of == Ok::<Table, Stop>(#[trigger] rows_of(x, found, q.terms@.len()))
            &&& #[trigger] are_occurrences(log, found, occurrences)
            &&& finds(log, q, occurrences)
            &&& x.seq.steps.len() == q.terms@.len()
            &&& forall|n: int|
                0 <= n < q.terms@.len() ==> (#[trigger] x.seq.steps[n]).name == name_of_step(n)
        }
}

/// Whether a draft gives the samples that Elasticsearch finds, in every run that something is
/// claimed of.
pub(in crate::eql) open(in crate::eql) spec fn finds_sample(
    work: Work,
    of: Plan,
    q: Sample,
) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        says_plan(of.formal(), p) && admits(w.module, w.env) && at.of == Map::<
            Text,
            Record,
        >::empty() && is_claimed_sample(work.log_of(w), q) ==> is_found_sample(
            #[trigger] table(w, p, at),
            work.log_of(w),
            q,
        )
}

/// Whether a draft is the box that a sample is left as: a call by the name `sample`.
pub(in crate::eql) open(in crate::eql) spec fn is_boxed_sample(of: Plan) -> bool {
    forall|p: means::Plan| #[trigger]
        says_plan(of.formal(), p) ==> (p matches means::Plan::Opaque { call, .. } && call.name
            == "sample"@)
}

// What the lowering says no module for.
/// Whether the steps are as every sample that Elasticsearch takes has them: each with its
/// brackets and an event, as many keys as any other, every key a field, and no category
/// asked of a key that is `@timestamp`.
pub(in crate::eql) open(in crate::eql) spec fn is_regular_sample(work: Work, q: Sample) -> bool {
    &&& have_brackets(q.terms@)
    &&& are_fields(q.by@, q.terms@)
    &&& are_paired(q.by@, q.terms@)
    &&& forall|n: int|
        0 <= n < q.terms@.len() ==> #[trigger] asks_no_time(
            category_field(work.context),
            q.by@,
            q.terms@,
            n,
        )
    &&& forall|n: int| 0 <= n < q.terms@.len() ==> !(#[trigger] q.terms@[n]).missing
}

/// Whether a key of the sample, or of one of its steps, may be missing.
pub(in crate::eql) open(in crate::eql) spec fn has_optional(q: Sample) -> bool {
    has_optional_key(q.by@, q.terms@)
}

/// Whether no key of any step has to have a value.
pub(in crate::eql) open(in crate::eql) spec fn needs_none(q: Sample) -> bool {
    forall|j: int, p: int|
        0 <= j < q.terms@.len() && 0 <= p < keys_at(q.by@, q.terms@[j]).len() ==> !(
        #[trigger] needed_of(q.by@, q.terms@, j)[p])
}

/// Whether a step with an event asks something of its keys: a category that is one of them, or
/// a part of its condition that reads nothing else.
pub(in crate::eql) open(in crate::eql) spec fn asks_of_keys(work: Work, q: Sample) -> bool {
    exists|j: int|
        0 <= j < q.terms@.len() && !(#[trigger] q.terms@[j]).missing && (is_keyed(
            category_field(work.context),
            q.by@,
            q.terms@[j],
        ) || exists|i: int|
            0 <= i < parts_of(q.terms@[j]).len() && reads_only(
                #[trigger] parts_of(q.terms@[j])[i].0,
                names_of(keys_at(q.by@, q.terms@[j])),
            ))
}

/// Whether there is a reason to leave a sample out.
pub(in crate::eql) open(in crate::eql) spec fn is_left_out_sample(work: Work, q: Sample) -> bool {
    ||| !is_regular_sample(work, q)
    ||| exists|n: int| 0 <= n < q.terms@.len() && is_deep(#[trigger] q.terms@[n])
    ||| !all_alike(q) && (has_optional(q) || !none_alike(q))
    ||| needs_none(q) && asks_of_keys(work, q)
}

} // verus!
