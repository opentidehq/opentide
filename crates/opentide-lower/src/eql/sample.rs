//! `sample by ... [...] [...]`.
//!
//! Verus: pending #5241
use std::collections::BTreeSet;

use opentide_core::ByteSpan;
use opentide_eql::reading::{Sample, Term as Written};

use super::Work;
use super::parts::too_deep;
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

/// The key fields of a step of a sample.
fn key_set<'s>(sample: &'s Sample, term: &'s Written) -> BTreeSet<&'s str> {
    sample.by.iter().chain(&term.by).map(name_of).collect()
}

/// Whether every step of a sample reads the same key fields.
// unproved(pending #5241)
fn same_keys(sample: &Sample) -> bool {
    let mut sets = sample.terms.iter().map(|term| key_set(sample, term));
    let first = sets.next();
    sets.all(|set| Some(&set) == first.as_ref())
}

/// Whether no two steps of a sample read the same key fields.
// unproved(pending #5241)
fn unlike_keys(sample: &Sample) -> bool {
    let mut seen = BTreeSet::new();
    sample
        .terms
        .iter()
        .all(|term| seen.insert(key_set(sample, term)))
}
