//! `sample by ... [...] [...]`.
//!
//! Verus: pending #5241
#[cfg(verus_keep_ghost)]
mod found;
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
use super::parts::too_deep;
#[cfg(verus_keep_ghost)]
use super::steps::name_is;
use super::steps::{may_be_missing, missing_key, name_of, need_alike, of_keys};
use crate::form::{Argument, Boxed, Order, Plan, Sequence, Step, Term, Why};
use crate::words::{BoxRows, Dir, ListKey, PickKind, Place, StepTies};

impl Work<'_, '_> {
    // unproved(pending #5241)
    pub(super) fn sample(&mut self, sample: &Sample, at: ByteSpan) -> Plan {
        let terms: Vec<&Written> = sample.terms.iter().collect();
        let terms = terms.as_slice();
        let optional = may_be_missing(&sample.by, terms);
        let same = same_keys(sample);
        let deep = terms.iter().any(|term| too_deep(term));
        if deep || (!same && (optional || !unlike_keys(sample))) {
            return self.unread_sample(sample, at);
        }
        let mut keys = Vec::new();
        for term in terms {
            keys.push(self.keys(&sample.by, &term.by));
        }
        need_alike(terms, &mut keys);
        let of_keys = of_keys(terms, &keys);
        let categories = self.category_keys(terms, &keys);
        let given = !categories.is_empty() || !of_keys.is_empty();
        if given && !keys.iter().any(|by| by.needed.contains(&true)) {
            // Where every key may be missing, how each step is written decides whether
            // Elasticsearch asks it what another asks of a key.
            return self.unread_sample(sample, at);
        }
        let mut steps = Vec::new();
        let mut keyed = false;
        for (n, (term, by)) in terms.iter().zip(keys).enumerate() {
            keyed |= !by.terms.is_empty();
            let events = self.step(term, &by, optional, false);
            let events = self.with_categories(events, n, &by, &categories);
            let events = self.with_keys(events, n, &by, &of_keys);
            let events = self.placed(events, term.at);
            let step = Step::new(&(n + 1).to_string(), events, by.terms);
            steps.push(step);
        }
        let plan = Plan::sequence(
            steps,
            Sequence {
                // A sample has no order: it reads events without a time too.
                order: Order(vec![(
                    Term::field("$time", None),
                    Dir::Asc.into(),
                    Place::First.into(),
                )]),
                ties: StepTies::Together.into(),
                within: None,
                pick: PickKind::One.into(),
                missing_key: keyed.then(|| missing_key(optional)),
            },
        )
        .with("in_order", false);
        // An event is two of the steps only where their key fields differ.
        let plan = if same { plan } else { plan.with("reuse", true) };
        let plan = if keyed {
            plan.with("list_key", ListKey::Each)
        } else {
            plan
        };
        self.placed(plan, at)
    }

    /// A sample that is not lowered: one whose steps read keys that are alike in
    /// some and not in others, or unlike ones where one may be missing, one that asks
    /// something of its keys where each may be missing, or one with a step that nests too
    /// deep.
    // unproved(pending #5241)
    fn unread_sample(&mut self, sample: &Sample, at: ByteSpan) -> Plan {
        let of = Argument::Of(Term::text(&sample.text));
        let of = Boxed::new("sample", Why::Unsupported, vec![of]);
        let plan = Plan::boxed(of, vec![self.source()], BoxRows::Any);
        self.placed(plan, at)
    }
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
