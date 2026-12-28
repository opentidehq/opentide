//! `sample by ... [...] [...]`.
//!
//! Verus: `Work::sample` is proved (#5241): the plan it drafts gives the samples that Elasticsearch
//! finds (`claims::finds_sample`), or is one box for a reason that has a name
//! (`claims::is_left_out_sample`).
#[cfg(verus_keep_ghost)]
mod asks;
#[cfg(verus_keep_ghost)]
mod claims;
#[cfg(verus_keep_ghost)]
mod found;
#[cfg(verus_keep_ghost)]
mod joined;
#[cfg(verus_keep_ghost)]
mod key;
#[cfg(verus_keep_ghost)]
mod read;
#[cfg(verus_keep_ghost)]
mod said;

use std::collections::HashSet;

use opentide_core::ByteSpan;
use opentide_eql::reading::{Key, Sample, Term as Written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::PartialEqSpec;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::hash::hash_set_inv;

use super::Work;
#[cfg(verus_keep_ghost)]
use super::category_field;
#[cfg(verus_keep_ghost)]
use super::meaning::steps::is_of_asked;
#[cfg(verus_keep_ghost)]
use super::meaning::steps::keys_at;
#[cfg(verus_keep_ghost)]
use super::nodes::up_by;
use super::parts::too_deep;
#[cfg(verus_keep_ghost)]
use super::read::{Asks, both, drafts, lemma_placed, lemma_same};
use super::sequence::numbered;
#[cfg(verus_keep_ghost)]
use super::steps::name_is;
#[cfg(verus_keep_ghost)]
use super::steps::{
    _VERUS_VERIFIED_may_be_missing, _VERUS_VERIFIED_need_alike, _VERUS_VERIFIED_of_keys, and_until,
    are_asked, are_categories, are_fields, are_paired, are_parts, asks_no_time, have_brackets,
    is_by, is_category, is_named, is_part_as, lemma_asks_own, lemma_same_entries, needed_of,
    none_optional, none_rewritten, own_needed, reads, same_step,
};
use super::steps::{
    By, KeyAsked, KeyedCategory, may_be_missing, missing_key, name_of, need_alike, of_keys,
};
#[cfg(verus_keep_ghost)]
use super::whole::is_deep;
#[cfg(verus_keep_ghost)]
use super::whole::joined::are_read;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Choice, Order, Plan, Sequence, Step, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{lemma_box_says, says_order};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, each as each_of, lemma_dressed_plan, says_plan};
use crate::words::{BoxRows, Dir, ListKey, PickKind, Place, StepTies};
#[cfg(verus_keep_ghost)]
use asks::lemma_step_known;
#[cfg(verus_keep_ghost)]
use claims::{
    asks_of_keys, finds_sample, is_boxed_sample, is_claimed_sample, is_found_sample,
    is_left_out_sample, is_regular_sample, needs_none,
};
#[cfg(verus_keep_ghost)]
use joined::{is_step_of_sample, lemma_sample_run};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
#[cfg(verus_keep_ghost)]
use said::lemma_time_order;

#[verus_verify]
impl Work<'_, '_> {
    /// The events of a step of a sample, with what the other steps ask of their keys.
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
            !terms[n as int].missing,
            is_named(by.names@, keys_at(shared, terms[n as int])),
            by.needed@ == needed_of(shared, terms, n as int),
            are_categories(categories@, category_field(old(self).context), shared, terms),
            are_parts(of_keys@, shared, terms),
        ensures
            final(self).goes_on(*old(self)),
            drafts(
                r,
                old(self).names(),
                old(self).sample_entry_asks(shared, terms, n as int, *by, optional, of_keys@),
            ),
    )]
    fn events_of_sample_step(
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
            let ghost own = self.step_asks(*term, *by, optional, false);
        }
        proof! {
            assert(by.names@.len() == by.needed@.len());
            assert(term.events is Some);
            assert forall|w: World, row: Record| admits(w.module, w.env) implies #[trigger] own(w, row)
                == was.step_asks(terms[n as int], *by, optional, false)(w, row) by {}
        }
        let events = self.step(term, by, optional, false);
        proof_decl! { let ghost mid = *self; }
        proof! {
            assert forall|w: World, row: Record| admits(w.module, w.env) && #[trigger] own(w, row)
                implies is_of_asked(mid.log_of(w), shared, terms[n as int], terms[n as int], row) by {
                lemma_asks_own(was, w, row, shared, *term, *by, optional, false);
                assert(mid.log_of(w) == was.log_of(w));
            }
        }
        proof_with! { Ghost(shared), Ghost(terms), Ghost(own) }
        let events = self.with_categories(events, n, by, categories);
        proof_decl! { let ghost asked = both(own, mid.of_asked(shared, terms, n as int)); }
        proof_with! { Ghost(shared), Ghost(terms), Ghost(asked) }
        let events = self.with_keys(events, n, by, of_keys);
        proof_decl! { let ghost now = both(asked, mid.meets_entries(shared, terms, of_keys@, n as int)); }
        proof! {
            assert forall|w: World, row: Record| admits(w.module, w.env) implies #[trigger] now(w, row)
                == was.sample_entry_asks(shared, terms, n as int, *by, optional, of_keys@)(w, row) by {
                assert(mid.log_of(w) == was.log_of(w));
                assert(mid.of_asked(shared, terms, n as int)(w, row) == was.of_asked(shared, terms, n as int)(w, row));
                lemma_same_entries(mid, was, w, row, shared, terms, of_keys@, n as int);
            }
        }
        let r = self.placed(events, term.at);
        proof! {
            let entries = was.sample_entry_asks(shared, terms, n as int, *by, optional, of_keys@);
            lemma_same(events, names, now, entries);
            lemma_placed(r.formal(), events, names, entries);
        }
        r
    }
}

#[verus_verify]
impl Work<'_, '_> {
    /// The draft of a sample: one that gives what Elasticsearch finds, or a box.
    #[verus_spec(r =>
        requires
            old(self).lower.renamed is None,
        ensures
            final(self).goes_on(*old(self)),
            is_left_out_sample(*old(self), *sample) && is_boxed_sample(r) || finds_sample(
                *old(self),
                r,
                *sample,
            ),
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "most of it is what the proof keeps of the loop"
    )]
    pub(super) fn sample(&mut self, sample: &Sample, at: ByteSpan) -> Plan {
        proof_decl! {
            let ghost was = *self;
            let ghost q = *sample;
            let ghost shared = sample.by@;
            let ghost terms = sample.terms@;
            let ghost field = category_field(self.context);
        }
        let all = steps_of(sample);
        let list = all.as_slice();
        proof_with! { Ghost(terms) }
        let optional = may_be_missing(&sample.by, list);
        if any_missing(list) {
            proof! { assert(!is_regular_sample(was, q)); }
            return self.unread_sample(sample, at);
        }
        if any_deep(list) {
            proof! { assert(exists|n: int| 0 <= n < terms.len() && is_deep(#[trigger] terms[n])); }
            return self.unread_sample(sample, at);
        }
        let same = same_keys(sample);
        if !same {
            let unlike = unlike_keys(sample);
            if optional || !unlike {
                return self.unread_sample(sample, at);
            }
            proof! { assert(!optional && none_alike(q)); }
        }
        proof! { assert(same || (!optional && none_alike(q))); }
        let mut keys: Vec<By> = Vec::new();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= terms.len(),
                *self == was,
                was.lower.renamed is None,
                shared == sample.by@,
                terms == sample.terms@,
                reads(list@, terms),
                keys@.len() == n,
                forall|i: int|
                    0 <= i < n ==> is_by(was, #[trigger] keys@[i], keys_at(shared, terms[i])),
            decreases terms.len() - n,
        ))]
        while n < list.len() {
            let term = list[n];
            proof! { assert(term.by == terms[n as int].by); }
            keys.push(self.keys(&sample.by, &term.by));
            n += 1;
        }
        proof! {
            assert forall|j: int| 0 <= j < terms.len() implies is_named(
                (#[trigger] keys@[j]).names@,
                keys_at(shared, terms[j]),
            ) by {
                assert(is_by(was, keys@[j], keys_at(shared, terms[j])));
            }
        }
        proof_with! { Ghost(shared), Ghost(terms) }
        let irregular = self.is_irregular(list, &keys, None, None);
        if irregular {
            proof! {
                assert(and_until(terms, None) =~= terms);
                assert(!is_regular_sample(was, q));
            }
            return self.unread_sample(sample, at);
        }
        proof! {
            assert(and_until(terms, None) =~= terms);
            assert(is_regular_sample(was, q));
        }
        proof_decl! { let ghost plain = keys@; }
        proof! {
            assert forall|j: int| 0 <= j < terms.len() implies (#[trigger] plain[j]).needed@
                == own_needed(keys_at(shared, terms[j])) by {
                assert(is_by(was, plain[j], keys_at(shared, terms[j])));
            }
        }
        proof_with! { Ghost(shared), Ghost(terms) }
        need_alike(list, &mut keys);
        proof_decl! { let ghost bys = keys@; }
        proof! {
            assert forall|j: int| 0 <= j < terms.len() implies is_named(
                (#[trigger] bys[j]).names@,
                keys_at(shared, terms[j]),
            ) && bys[j].needed@ == needed_of(shared, terms, j) && are_read(
                was,
                bys[j].terms@,
                keys_at(shared, terms[j]),
            ) by {
                assert(is_by(was, plain[j], keys_at(shared, terms[j])));
                assert(bys[j].names == plain[j].names && bys[j].terms == plain[j].terms);
            }
        }
        proof_with! { Ghost(shared), Ghost(terms) }
        let of_keys = of_keys(list, &keys);
        proof_with! { Ghost(shared), Ghost(terms) }
        let categories = self.category_keys(list, &keys);
        let given = !categories.is_empty() || !of_keys.is_empty();
        if given && none_needed(&keys) {
            proof! {
                assert(needs_none(q)) by {
                    assert forall|j: int, p: int|
                        0 <= j < terms.len() && 0 <= p < keys_at(shared, terms[j]).len() implies !(
                    #[trigger] needed_of(shared, terms, j)[p]) by {
                        assert(bys[j].needed@ == needed_of(shared, terms, j));
                    }
                }
                assert(asks_of_keys(was, q)) by {
                    if categories@.len() > 0 {
                        assert(is_category(categories@[0], field, shared, terms));
                    } else {
                        assert(is_part_as(of_keys@[0], shared, terms));
                    }
                }
            }
            return self.unread_sample(sample, at);
        }
        let mut steps: Vec<Step> = Vec::new();
        let mut keyed = false;
        proof_decl! {
            let ghost mut asks: Seq<Asks> = Seq::empty();
            let ghost mut inputs: Seq<Plan> = Seq::empty();
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == bys,
                bys.len() == terms.len(),
                list@.len() == terms.len(),
                reads(list@, terms),
                q == *sample,
                shared == sample.by@,
                terms == sample.terms@,
                is_regular_sample(was, q),
                !optional ==> none_optional(shared, terms),
                field == category_field(was.context),
                forall|j: int|
                    0 <= j < terms.len() ==> is_named(
                        (#[trigger] bys[j]).names@,
                        keys_at(shared, terms[j]),
                    ) && bys[j].needed@ == needed_of(shared, terms, j) && are_read(
                        was,
                        bys[j].terms@,
                        keys_at(shared, terms[j]),
                    ),
                are_categories(categories@, field, shared, terms),
                are_parts(of_keys@, shared, terms),
                none_rewritten(shared, terms) ==> are_asked(of_keys@, shared, terms),
                was.lower.renamed is None,
                self.goes_on(was),
                steps@.len() == iter.index(),
                asks.len() == iter.index(),
                inputs.len() == iter.index(),
                keyed == exists|m: int|
                    0 <= m < iter.index() && (#[trigger] bys[m]).terms@.len() > 0,
                forall|m: int|
                    0 <= m < iter.index() ==> is_step_of_sample(
                        was,
                        q,
                        optional,
                        m,
                        #[trigger] bys[m],
                        asks[m],
                        inputs[m],
                        steps@[m],
                    ),
        ))]
        for by in keys {
            let n = steps.len();
            let term = list[n];
            proof_decl! {
                let ghost before = *self;
                let ghost one = by;
                let ghost asked_of_all = asks;
                let ghost inputs_of_all = inputs;
                let ghost steps_of_all = steps@;
            }
            proof! {
                assert(one == bys[n as int]);
                assert(same_step(*term, terms[n as int]));
                assert(asks_no_time(field, shared, terms, n as int));
            }
            if !by.terms.is_empty() {
                keyed = true;
            }
            proof_with! { Ghost(shared), Ghost(terms) }
            let events = self.events_of_sample_step(term, n, &by, optional, &categories, &of_keys);
            proof_decl! {
                let ghost input = events;
                let ghost entry = before.sample_entry_asks(shared, terms, n as int, one, optional, of_keys@);
            }
            let step = numbered(n, events, by.terms, None);
            proof_decl! { let ghost numbered_step = step; }
            steps.push(step);
            proof! {
                asks = asks.push(entry);
                inputs = inputs.push(input);
                assert(keyed == exists|m: int| 0 <= m < n + 1 && (#[trigger] bys[m]).terms@.len() > 0);
                lemma_step_known(was, before, q, optional, n as int, one, entry, input, numbered_step, of_keys@);
                assert forall|m: int| 0 <= m < n + 1 implies is_step_of_sample(
                    was,
                    q,
                    optional,
                    m,
                    #[trigger] bys[m],
                    asks[m],
                    inputs[m],
                    steps@[m],
                ) by {
                    if m < n {
                        assert(asks[m] == asked_of_all[m]);
                        assert(inputs[m] == inputs_of_all[m]);
                        assert(steps@[m] == steps_of_all[m]);
                    }
                }
            }
        }
        let order = by_time();
        proof_decl! { let ghost order_j = order.formal(); }
        let ties = Choice::of(StepTies::Together);
        proof_decl! { let ghost ties_j = ties.formal(); }
        let pick = Choice::of(PickKind::One);
        proof_decl! { let ghost pick_j = pick.formal(); }
        let missing = if keyed {
            Some(missing_key(optional))
        } else {
            None
        };
        proof_decl! {
            let ghost lacking = missing;
            let ghost all_steps = steps@;
        }
        let mut plan = Plan::sequence(
            steps,
            Sequence {
                order,
                ties,
                within: None,
                pick,
                missing_key: missing,
            },
        );
        proof_decl! { let ghost first = plan.formal(); }
        if keyed {
            plan = plan.with("list_key", ListKey::Each);
        }
        proof_decl! { let ghost second = plan.formal(); }
        plan = plan.with("in_order", false);
        proof_decl! { let ghost third = plan.formal(); }
        if !same {
            plan = plan.with("reuse", true);
        }
        proof_decl! { let ghost fourth = plan.formal(); }
        let r = self.placed(plan, at);
        proof! {
            assert forall|p: means::Plan, w: World, at: Scope|
                says_plan(r.formal(), p) && admits(w.module, w.env) && at.of
                    == Map::<Text, Record>::empty() && is_claimed_sample(was.log_of(w), q)
                    implies is_found_sample(#[trigger] table(w, p, at), was.log_of(w), q) by {
                lemma_sample_run(
                    was, q, optional, same, bys, asks, inputs, all_steps, lacking,
                    first, second, third, fourth, order_j, ties_j, pick_j, r, p, w, at,
                );
            }
        }
        r
    }

    /// A sample that is not lowered: one whose steps read keys that are alike in
    /// some and not in others, or unlike ones where one may be missing, one that asks
    /// something of its keys where each may be missing, one irregular, which Elasticsearch
    /// refuses, one with a missing event, or one with a step that nests too deep.
    #[verus_spec(r =>
        ensures
            *final(self) == *old(self),
            is_boxed_sample(r),
    )]
    fn unread_sample(&mut self, sample: &Sample, at: ByteSpan) -> Plan {
        let of = Argument::Of(Term::text(&sample.text));
        let of = Boxed::new("sample", Why::Unsupported, vec![of]);
        proof_decl! { let ghost called = of; }
        let inputs = vec![self.source()];
        proof_decl! { let ghost over = inputs@; }
        let plan = Plan::boxed(of, inputs, BoxRows::Any);
        proof_decl! { let ghost node = plan; }
        let r = self.placed(plan, at);
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies (
            p matches means::Plan::Opaque { call, .. } && call.name == "sample"@) by {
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

/// The steps of a sample, each by its place.
#[verus_spec(r =>
    ensures
        reads(r@, sample.terms@),
        forall|i: int| 0 <= i < sample.terms@.len() ==> *#[trigger] r@[i] == sample.terms@[i],
)]
fn steps_of(sample: &Sample) -> Vec<&Written> {
    let mut all: Vec<&Written> = Vec::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= sample.terms@.len(),
            all@.len() == n,
            forall|i: int| 0 <= i < n ==> *#[trigger] all@[i] == sample.terms@[i],
        decreases sample.terms@.len() - n,
    ))]
    while n < sample.terms.len() {
        all.push(&sample.terms[n]);
        n += 1;
    }
    all
}

/// Whether a step is a missing event.
#[verus_spec(r =>
    ensures
        r == exists|n: int| 0 <= n < all@.len() && (#[trigger] all@[n]).missing,
)]
fn any_missing(all: &[&Written]) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= all@.len(),
            forall|i: int| 0 <= i < n ==> !(#[trigger] all@[i]).missing,
        decreases all@.len() - n,
    ))]
    while n < all.len() {
        if all[n].missing {
            return true;
        }
        n += 1;
    }
    false
}

/// Whether the condition of a step nests too deep.
#[verus_spec(r =>
    ensures
        r == exists|n: int| 0 <= n < all@.len() && is_deep(*#[trigger] all@[n]),
)]
fn any_deep(all: &[&Written]) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= all@.len(),
            forall|i: int| 0 <= i < n ==> !is_deep(*#[trigger] all@[i]),
        decreases all@.len() - n,
    ))]
    while n < all.len() {
        if too_deep(all[n]) {
            return true;
        }
        n += 1;
    }
    false
}

/// Whether no key of any step has to have a value.
#[verus_spec(r =>
    ensures
        r == forall|n: int, p: int|
            0 <= n < keys@.len() && 0 <= p < keys@[n].needed@.len() ==> !(
            #[trigger] keys@[n].needed@[p]),
)]
fn none_needed(keys: &[By]) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= keys@.len(),
            forall|i: int, p: int|
                0 <= i < n && 0 <= p < keys@[i].needed@.len() ==> !(#[trigger] keys@[i].needed@[p]),
        decreases keys@.len() - n,
    ))]
    while n < keys.len() {
        let mut p = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n < keys@.len(),
                p <= keys@[n as int].needed@.len(),
                forall|i: int, q: int|
                    0 <= i < n && 0 <= q < keys@[i].needed@.len() ==> !(#[trigger] keys@[i].needed@[q]),
                forall|q: int| 0 <= q < p ==> !(#[trigger] keys@[n as int].needed@[q]),
            decreases keys@[n as int].needed@.len() - p,
        ))]
        while p < keys[n].needed.len() {
            if keys[n].needed[p] {
                return false;
            }
            p += 1;
        }
        n += 1;
    }
    true
}

/// The order of a sample: its events by their time, those without one first. It says nothing
/// of which sample is found.
#[verus_spec(r =>
    ensures
        forall|o: means::Choice<Seq<means::OrderKey>>| #[trigger]
            says_order(r.formal(), o) ==> o == means::Choice::Set(
                seq![up_by("$time"@, Place::First)],
            ),
)]
fn by_time() -> Order {
    let keys = vec![(
        Term::field("$time", None),
        Choice::of(Dir::Asc),
        Choice::of(Place::First),
    )];
    let r = Order(keys);
    proof! {
        assert forall|o: means::Choice<Seq<means::OrderKey>>| #[trigger]
            says_order(r.formal(), o) implies o == means::Choice::Set(
            seq![up_by("$time"@, Place::First)],
        ) by {
            lemma_time_order(r, o);
        }
    }
    r
}

/// Adds the fields that some keys are.
#[verus_spec(
    ensures
        texts_of(final(all)@) == texts_of(old(all)@) + names_in(keys@),
)]
fn add_fields<'s>(all: &mut Vec<&'s str>, keys: &'s [Key]) {
    proof_decl! { let ghost first = texts_of(all@); }
    proof! { assert(first + names_in(keys@.take(0)) =~= first); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= keys.len(),
            texts_of(all@) == first + names_in(keys@.take(n as int)),
        decreases keys.len() - n,
    ))]
    while n < keys.len() {
        proof_decl! { let ghost before = all@; }
        all.push(name_of(&keys[n]));
        n += 1;
        proof! {
            assert(texts_of(all@) =~= texts_of(before).push(name_is(keys@[n - 1])));
            assert(texts_of(all@) =~= first + names_in(keys@.take(n as int)));
        }
    }
    proof! { assert(keys@.take(n as int) =~= keys@); }
}

/// The key fields of a step of a sample: those of the query, then its own.
#[verus_spec(r =>
    ensures
        texts_of(r@) == fields_of(*sample, *term),
)]
fn key_fields<'s>(sample: &'s Sample, term: &'s Written) -> Vec<&'s str> {
    let mut all = Vec::new();
    add_fields(&mut all, &sample.by);
    add_fields(&mut all, &term.by);
    proof! { assert(texts_of(all@) =~= fields_of(*sample, *term)); }
    all
}

/// Whether each of some fields is one of others.
#[verus_spec(r =>
    ensures
        r == all_in(texts_of(names@), texts_of(others@)),
)]
fn are_among(names: &[&str], others: &[&str]) -> bool {
    proof! { broadcast use vstd::std_specs::hash::group_hash_axioms; }
    let mut held: HashSet<String> = HashSet::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= others.len(),
            hash_set_inv(&held),
            forall|t: Text| #[trigger]
                is_held(held@, t) <==> exists|k: int| 0 <= k < i && #[trigger] others@[k]@ == t,
        decreases others.len() - i,
    ))]
    while i < others.len() {
        proof! { broadcast use vstd::std_specs::hash::group_hash_axioms; }
        proof_decl! { let ghost before = held@; }
        let one = others[i].to_owned();
        proof_decl! { let ghost added = one; }
        held.insert(one);
        proof! {
            if held@ != before.insert(added) {
                let k = choose|k: String| #[trigger] before.contains(k) && added.eq_spec(&k);
                assert(before.contains(k) && k@ == added@);
                assert(is_held(before, added@));
            }
            lemma_held(before, held@, others@, i as int, added);
        }
        i += 1;
    }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= names.len(),
            hash_set_inv(&held),
            forall|t: Text| #[trigger]
                is_held(held@, t) <==> exists|k: int|
                    0 <= k < others.len() && #[trigger] others@[k]@ == t,
            forall|k: int| 0 <= k < n ==> is_held(held@, #[trigger] names@[k]@),
        decreases names.len() - n,
    ))]
    while n < names.len() {
        proof! { broadcast use vstd::std_specs::hash::group_hash_axioms; }
        let there = held.contains(names[n]);
        proof! { assert(there == is_held(held@, names@[n as int]@)); }
        if !there {
            proof! {
                let t = texts_of(names@)[n as int];
                assert(!texts_of(others@).contains(t));
            }
            return false;
        }
        n += 1;
    }
    proof! {
        assert forall|k: int| 0 <= k < names@.len() implies texts_of(others@).contains(
            #[trigger] texts_of(names@)[k],
        ) by {
            assert(is_held(held@, names@[k]@));
            let g = choose|g: int| 0 <= g < others.len() && #[trigger] others@[g]@ == names@[k]@;
            assert(texts_of(others@)[g] == texts_of(names@)[k]);
        }
    }
    true
}

/// Whether two steps of a sample read the same key fields, however often each and in
/// whichever order.
#[verus_spec(r =>
    ensures
        r == same_fields(fields_of(*sample, *one), fields_of(*sample, *other)),
)]
fn alike(sample: &Sample, one: &Written, other: &Written) -> bool {
    let (one, other) = (key_fields(sample, one), key_fields(sample, other));
    are_among(&one, &other) && are_among(&other, &one)
}

/// Whether every step of a sample reads the same key fields.
#[verus_spec(r =>
    ensures
        r == all_alike(*sample),
)]
fn same_keys(sample: &Sample) -> bool {
    let terms = sample.terms.as_slice();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= terms.len(),
            terms@ == sample.terms@,
            forall|k: int| 0 <= k < n ==> #[trigger] steps_alike(*sample, 0, k),
        decreases terms.len() - n,
    ))]
    while n < terms.len() {
        let same = alike(sample, &terms[0], &terms[n]);
        proof! { assert(same == steps_alike(*sample, 0, n as int)); }
        if !same {
            return false;
        }
        n += 1;
    }
    true
}

/// Whether no two steps of a sample read the same key fields. A sample has at most five
/// steps, so that each is held against each.
#[verus_spec(r =>
    ensures
        r == none_alike(*sample),
)]
fn unlike_keys(sample: &Sample) -> bool {
    let terms = sample.terms.as_slice();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= terms.len(),
            terms@ == sample.terms@,
            forall|j: int, k: int| 0 <= j < k < n ==> !#[trigger] steps_alike(*sample, j, k),
        decreases terms.len() - n,
    ))]
    while n < terms.len() {
        let mut m = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                m <= n < terms.len(),
                terms@ == sample.terms@,
                forall|j: int| 0 <= j < m ==> !#[trigger] steps_alike(*sample, j, n as int),
            decreases n - m,
        ))]
        while m < n {
            let same = alike(sample, &terms[m], &terms[n]);
            proof! { assert(same == steps_alike(*sample, m as int, n as int)); }
            if same {
                return false;
            }
            m += 1;
        }
        n += 1;
    }
    true
}

verus! {

/// The texts of some borrowed ones.
pub(super) open(super) spec fn texts_of(of: Seq<&str>) -> Seq<Text> {
    of.map_values(|t: &str| t@)
}

/// The fields that some keys are.
pub(super) open(super) spec fn names_in(keys: Seq<Key>) -> Seq<Text> {
    keys.map_values(|k: Key| name_is(k))
}

/// The key fields of a step of a sample: those of the query, then its own.
pub(super) open(super) spec fn fields_of(sample: Sample, term: Written) -> Seq<Text> {
    names_in(sample.by@) + names_in(term.by@)
}

/// Whether each of some texts is one of others.
pub(super) open(super) spec fn all_in(names: Seq<Text>, others: Seq<Text>) -> bool {
    forall|k: int| 0 <= k < names.len() ==> others.contains(#[trigger] names[k])
}

/// Whether two lists of fields hold the same ones.
pub(super) open(super) spec fn same_fields(one: Seq<Text>, other: Seq<Text>) -> bool {
    all_in(one, other) && all_in(other, one)
}

/// Whether two steps of a sample read the same key fields.
pub(super) open(super) spec fn steps_alike(sample: Sample, m: int, n: int) -> bool {
    same_fields(fields_of(sample, sample.terms@[m]), fields_of(sample, sample.terms@[n]))
}

/// Whether every step of a sample reads the same key fields.
pub(super) open(super) spec fn all_alike(sample: Sample) -> bool {
    forall|n: int| 0 <= n < sample.terms@.len() ==> #[trigger] steps_alike(sample, 0, n)
}

/// Whether no two steps of a sample do.
pub(super) open(super) spec fn none_alike(sample: Sample) -> bool {
    forall|m: int, n: int|
        0 <= m < n < sample.terms@.len() ==> !#[trigger] steps_alike(sample, m, n)
}

/// Whether a text is one of a set's.
spec fn is_held(held: Set<String>, t: Text) -> bool {
    exists|k: String| #[trigger] held.contains(k) && k@ == t
}

/// One more text is held, and those that were.
proof fn lemma_held(before: Set<String>, held: Set<String>, others: Seq<&str>, i: int, one: String)
    requires
        0 <= i < others.len(),
        one@ == others[i]@,
        forall|t: Text| #[trigger]
            is_held(before, t) <==> exists|k: int| 0 <= k < i && #[trigger] others[k]@ == t,
        held == before.insert(one) || (held == before && is_held(before, one@)),
    ensures
        forall|t: Text| #[trigger]
            is_held(held, t) <==> exists|k: int| 0 <= k < i + 1 && #[trigger] others[k]@ == t,
{
    assert forall|t: Text| #[trigger]
        is_held(held, t) <==> exists|k: int| 0 <= k < i + 1 && #[trigger] others[k]@ == t by {
        if is_held(held, t) && t != others[i]@ {
            let k = choose|k: String| #[trigger] held.contains(k) && k@ == t;
            assert(before.contains(k));
            assert(is_held(before, t));
        }
        if exists|k: int| 0 <= k < i + 1 && #[trigger] others[k]@ == t {
            let k = choose|k: int| 0 <= k < i + 1 && #[trigger] others[k]@ == t;
            if k < i {
                assert(is_held(before, t));
                let x = choose|x: String| #[trigger] before.contains(x) && x@ == t;
                assert(held.contains(x));
            } else if held == before.insert(one) {
                assert(held.contains(one));
            }
        }
    }
}

} // verus!
