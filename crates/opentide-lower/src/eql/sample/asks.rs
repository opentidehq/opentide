//! What the plan of a step of a sample asks of an event is what makes it an event of the step.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::{Key, Sample, Term as Written};
use opentide_semantics::formed::admits;
use opentide_semantics::meaning::World;
use opentide_semantics::value::Record;
use vstd::prelude::*;

use super::joined::is_step_of_sample;
use crate::eql::Work;
use crate::eql::category_field;
use crate::eql::meaning::matches;
use crate::eql::meaning::samples::is_optimized;
use crate::eql::meaning::steps::{
    asked_at, has_required, is_event_of, is_of_step, is_rewritten, keys_at,
};
use crate::eql::nodes::is_numbered;
use crate::eql::read::Asks;
use crate::eql::read::drafts;
use crate::eql::steps::{
    By, KeyAsked, are_asked, are_fields, are_taken_apart, has_keys, have_brackets, is_named,
    lemma_every_of, lemma_meets_all, lemma_required_all, lemma_required_of, needed_of,
    none_optional, none_rewritten,
};
use crate::eql::whole::joined::are_read;
use crate::form::{Plan, Step, Value as _};

verus! {

impl Work<'_, '_> {
    /// What the plan of step `n` of a sample asks of an event: the step by itself, its category
    /// where that is a key of another step, and every part that the other steps ask of their
    /// keys. No time is asked: a sample reads events without one.
    pub(in crate::eql) open(in crate::eql) spec fn sample_asks(
        self,
        shared: Seq<Key>,
        terms: Seq<Written>,
        n: int,
        by: By,
        optional: bool,
    ) -> Asks {
        |w: World, row: Record|
            {
                &&& self.step_asks(terms[n], by, optional, false)(w, row)
                &&& self.of_asked(shared, terms, n)(w, row)
                &&& self.meets_all(shared, terms, n)(w, row)
            }
    }

    /// What the plan of step `n` asks of an event where `asked` are the parts that are asked
    /// of the keys: `sample_asks` where they are all that are carried.
    pub(in crate::eql) open(in crate::eql) spec fn sample_entry_asks(
        self,
        shared: Seq<Key>,
        terms: Seq<Written>,
        n: int,
        by: By,
        optional: bool,
        asked: Seq<KeyAsked>,
    ) -> Asks {
        |w: World, row: Record|
            {
                &&& self.step_asks(terms[n], by, optional, false)(w, row)
                &&& self.of_asked(shared, terms, n)(w, row)
                &&& self.meets_entries(shared, terms, asked, n)(w, row)
            }
    }
}

/// What the plan of a step of a sample asks of an event, with a value of every key, is what
/// makes it an event of the step.
pub(in crate::eql) proof fn lemma_is_sample_step(
    work: Work,
    w: World,
    row: Record,
    shared: Seq<Key>,
    terms: Seq<Written>,
    n: int,
    by: By,
    optional: bool,
)
    requires
        0 <= n < terms.len(),
        have_brackets(terms),
        are_fields(shared, terms),
        !terms[n].missing,
        !optional ==> none_optional(shared, terms),
        is_named(by.names@, keys_at(shared, terms[n])),
        by.needed@ == needed_of(shared, terms, n),
        are_taken_apart(work.log_of(w), keys_at(shared, terms[n]), row),
    ensures
        (work.sample_asks(shared, terms, n, by, optional)(w, row) && has_keys(
            work.log_of(w),
            keys_at(shared, terms[n]),
            row,
        )) == is_of_step(work.log_of(w), shared, terms, n, row),
{
    let log = work.log_of(w);
    let term = terms[n];
    let keys = keys_at(shared, term);
    assert(term.events is Some);
    assert(is_event_of(log, shared, term, row) == (matches(
        asked_at(log, Seq::empty(), row),
        category_field(work.context),
        term.events->0,
    ) && has_keys(log, keys, row)));
    if has_keys(log, keys, row) {
        if optional {
            if work.has_every(by)(w, row) {
                lemma_required_of(work, w, row, shared, terms, n, by);
            }
        } else {
            lemma_required_all(log, row, shared, terms, n);
        }
        if has_required(log, shared, terms, term, row) {
            lemma_every_of(work, w, row, shared, terms, n, by);
        }
    }
}

/// What the code knows of a step once its events are drafted and it is numbered.
pub(in crate::eql) proof fn lemma_step_known(
    was: Work,
    before: Work,
    q: Sample,
    optional: bool,
    n: int,
    by: By,
    entry: Asks,
    input: Plan,
    numbered: Step,
    asked: Seq<KeyAsked>,
)
    requires
        before.goes_on(was),
        0 <= n < q.terms@.len(),
        entry == before.sample_entry_asks(q.by@, q.terms@, n, by, optional, asked),
        drafts(input, was.names(), entry),
        is_numbered(numbered.formal(), n, input.formal(), by.terms@, None),
        is_named(by.names@, keys_at(q.by@, q.terms@[n])),
        by.needed@ == needed_of(q.by@, q.terms@, n),
        are_read(was, by.terms@, keys_at(q.by@, q.terms@[n])),
        have_brackets(q.terms@),
        are_fields(q.by@, q.terms@),
        !q.terms@[n].missing,
        !optional ==> none_optional(q.by@, q.terms@),
        none_rewritten(q.by@, q.terms@) ==> are_asked(asked, q.by@, q.terms@),
    ensures
        is_step_of_sample(was, q, optional, n, by, entry, input, numbered),
{
    assert(before.context == was.context);
    assert forall|w: World, row: Record|
        admits(w.module, w.env) && #[trigger] entry(w, row) implies was.step_asks(
        q.terms@[n],
        by,
        optional,
        false,
    )(w, row) by {
        assert(before.log_of(w) == was.log_of(w));
    }
    assert forall|w: World, row: Record|
        admits(w.module, w.env) && !is_optimized(q) && are_taken_apart(
            was.log_of(w),
            keys_at(q.by@, q.terms@[n]),
            row,
        ) implies (#[trigger] entry(w, row) && has_keys(
        was.log_of(w),
        keys_at(q.by@, q.terms@[n]),
        row,
    )) == is_of_step(was.log_of(w), q.by@, q.terms@, n, row) by {
        assert(before.log_of(w) == was.log_of(w));
        assert(none_rewritten(q.by@, q.terms@)) by {
            assert forall|j: int|
                0 <= j < q.terms@.len() && !q.terms@[j].missing implies !is_rewritten(
                q.by@,
                #[trigger] q.terms@[j],
            ) by {}
        }
        lemma_meets_all(before, w, row, asked, q.by@, q.terms@, n);
        lemma_is_sample_step(before, w, row, q.by@, q.terms@, n, by, optional);
    }
}

} // verus!
