//! The steps of a sequence or a sample: their events, their keys, and what the other
//! steps ask of those.
//!
//! Verus: pending #5241

use opentide_eql::reading::{Expr, Key, Term as Written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
use vstd::prelude::*;

use super::condition::fields_in;
#[cfg(verus_keep_ghost)]
use super::nodes::{lemma_order_said, order_said, time_column};
use super::parts::{alternative, conjuncts};
use super::{Work, in_category};
use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Choice, Op, Order, Plan, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::says_order;
use crate::words::{Dir, MissingKey, Place, Truth};

/// The keys of a sequence or a sample.
pub(super) struct By {
    /// What they are.
    pub(super) terms: Vec<Term>,
    /// Whether an event has to have each.
    pub(super) needed: Vec<bool>,
    /// The field of each.
    pub(super) names: Vec<Option<String>>,
}

/// A condition of a step that reads nothing but its keys: the first it names.
pub(super) struct KeyAsked<'e> {
    pub(super) step: usize,
    pub(super) place: usize,
    pub(super) name: String,
    pub(super) part: &'e Expr,
}

/// The category of a step that is one of its keys.
pub(super) struct KeyedCategory<'e> {
    pub(super) step: usize,
    pub(super) place: usize,
    pub(super) name: &'e str,
}

impl Work<'_, '_> {
    /// The steps whose category is one of their keys: its place among them.
    // unproved(pending #5241)
    pub(super) fn category_keys<'e>(
        &self,
        terms: &'e [Written],
        keys: &[By],
    ) -> Vec<KeyedCategory<'e>> {
        let field = self.category();
        let mut all = Vec::new();
        for (step, (term, by)) in terms.iter().zip(keys).enumerate() {
            let category = term.events.as_ref().and_then(|e| e.category.as_ref());
            let place = by.names.iter().position(|n| n.as_deref() == Some(field));
            if let (false, Some(category), Some(place)) = (term.missing, category, place) {
                all.push(KeyedCategory {
                    step,
                    place,
                    name: &category.name,
                });
            }
        }
        all
    }

    /// The events of a step that are of the categories the other steps ask of
    /// this key.
    // unproved(pending #5241)
    pub(super) fn with_categories(
        &self,
        mut plan: Plan,
        step: usize,
        by: &By,
        asked: &[KeyedCategory<'_>],
    ) -> Plan {
        let mut done: Vec<(usize, &str)> = Vec::new();
        let own = asked.iter().filter(|one| one.step == step);
        done.extend(own.map(|one| (one.place, one.name)));
        for of in asked {
            let key = by.names.get(of.place).and_then(Option::as_deref);
            if let Some(key) = key
                && !done.contains(&(of.place, of.name))
            {
                done.push((of.place, of.name));
                plan = plan.filter(in_category(self.lower.column(key), of.name));
            }
        }
        plan
    }

    /// Whether a row is of another time than those of some steps.
    // unproved(pending #5241)
    pub(super) fn at_other_times(&self, steps: &[Option<usize>]) -> Predicate {
        let time = self.time();
        let each = steps.iter().flatten().map(|n| {
            let other = Term::field(&time, Some(&(n + 1).to_string()));
            let own = Term::field(&time, None);
            let same = Predicate::test(own, Op::Eq(None), vec![other], Truth::False);
            Predicate::not(same)
        });
        Predicate::all(each.collect())
    }
}

#[verus_verify]
impl Work<'_, '_> {
    /// The column of the time.
    #[verus_spec(r =>
        ensures
            r@ == time_column(self.context),
    )]
    pub(super) fn time(&self) -> String {
        match self.context.timestamp {
            Some(other) if other != "@timestamp" => stored(other),
            _ => "$time".to_owned(),
        }
    }

    /// The order of the events: their time, and the field that breaks ties. The events
    /// that lack that field are first or last among those of their time.
    #[verus_spec(r =>
        ensures
            forall|o: means::Choice<Seq<means::OrderKey>>| #[trigger]
                says_order(r.formal(), o) ==> o == means::Choice::Set(order_said(self.context, untied)),
    )]
    pub(super) fn ordered(&self, untied: Place) -> Order {
        let mut keys = vec![(
            Term::field(&self.time(), None),
            Choice::of(Dir::Asc),
            Choice::of(Place::First),
        )];
        proof_decl! { let ghost first = keys@[0]; }
        if let Some(name) = self.context.tiebreaker {
            let by = Term::field(&stored(name), None);
            keys.push((by, Choice::of(Dir::Asc), Choice::of(untied)));
        }
        let r = Order(keys);
        proof! {
            assert forall|o: means::Choice<Seq<means::OrderKey>>| #[trigger]
                says_order(r.formal(), o) implies o == means::Choice::Set(order_said(self.context, untied)) by {
                lemma_order_said(r, self.context, untied, o);
            }
        }
        r
    }
}

impl Work<'_, '_> {
    /// The keys of a step: those of the whole query first, then its own.
    // unproved(pending #5241)
    pub(super) fn keys(&self, shared: &[Key], own: &[Key]) -> By {
        let mut by = By {
            terms: Vec::new(),
            needed: Vec::new(),
            names: Vec::new(),
        };
        for key in shared.iter().chain(own) {
            let term = match &key.field {
                Some(field) => {
                    let term = self.lower.column(&field.name);
                    by.needed.push(!field.optional);
                    by.names.push(Some(field.name.clone()));
                    term
                }
                // Elasticsearch takes only fields.
                None => {
                    by.needed.push(false);
                    by.names.push(None);
                    Term::boxed(Boxed::new(
                        "by",
                        Why::Unsupported,
                        vec![Argument::Of(Term::text(&key.text))],
                    ))
                }
            };
            by.terms.push(term.at(key.at, &[]));
        }
        by
    }

    /// The events of a step, with the keys the query says each has.
    // unproved(pending #5241)
    pub(super) fn step(&mut self, term: &Written, by: &By, optional: bool, timed: bool) -> Plan {
        let plan = match &term.events {
            Some(events) => self.events(events),
            None => self.source(),
        };
        let plan = match self.context.timestamp {
            // Only a sequence needs the time of its events.
            Some(name) if timed && name != "@timestamp" => {
                plan.filter(Predicate::present(self.lower.column(name)))
            }
            _ => plan,
        };
        let have = self.has_needed(by);
        if !optional || have.is_empty() {
            return plan;
        }
        plan.filter(Predicate::all(have))
    }

    /// Whether an event has each key it needs.
    // unproved(pending #5241)
    pub(super) fn has_needed(&self, by: &By) -> Vec<Predicate> {
        let mut have = Vec::new();
        for (name, needed) in by.names.iter().zip(&by.needed) {
            if let (Some(name), true) = (name, *needed) {
                have.push(Predicate::present(self.lower.column(name)));
            }
        }
        have
    }

    /// The events of a step that meet what the others ask of their keys.
    // unproved(pending #5241)
    pub(super) fn with_keys(
        &mut self,
        mut plan: Plan,
        step: usize,
        by: &By,
        asked: &[KeyAsked<'_>],
    ) -> Plan {
        let mut done: Vec<(&Expr, usize)> = Vec::new();
        for of in asked {
            if let Some(Some(own)) = by.names.get(of.place) {
                let says = |part: &Expr, place| place == of.place && part.same(of.part);
                let known = done.iter().any(|&(part, place)| says(part, place));
                done.push((of.part, of.place));
                let mine = |one: &KeyAsked<'_>| one.step == step && says(one.part, one.place);
                if of.step == step || known || asked.iter().any(mine) {
                    continue;
                }
                self.lower.renamed = Some((of.name.clone(), own.clone()));
                plan = plan.filter(self.lower.filter(of.part));
                self.lower.renamed = None;
            }
        }
        plan
    }
}

/// Asks each step with an event for the keys that one of them needs: Elasticsearch takes the
/// `?` of a key only where each of them has it.
// unproved(pending #5241)
pub(super) fn need_alike(terms: &[Written], keys: &mut [By]) {
    let count = keys.iter().map(|by| by.needed.len()).min().unwrap_or(0);
    for place in 0..count {
        let mut steps = terms.iter().zip(keys.iter());
        if steps.any(|(term, by)| !term.missing && by.needed[place]) {
            for (term, by) in terms.iter().zip(keys.iter_mut()) {
                if !term.missing {
                    by.needed[place] = true;
                }
            }
        }
    }
}

/// What the steps ask of nothing but their keys. Elasticsearch asks each of every
/// step, which matters where an event has several values of a key. Where it reads
/// several keys, the first it names is the other step's own there, and the others
/// keep their names. A missing event asks nothing.
// unproved(pending #5241)
pub(super) fn of_keys<'e>(terms: &'e [Written], keys: &[By]) -> Vec<KeyAsked<'e>> {
    let mut all = Vec::new();
    for (step, (term, by)) in terms.iter().zip(keys).enumerate() {
        if term.missing {
            continue;
        }
        for part in conjuncts(term.events.as_ref()) {
            // What has an `or` is asked of its own step only.
            if alternative(part) {
                continue;
            }
            let fields = fields_in(part);
            let place_of = |name: &String| by.names.iter().position(|n| n.as_ref() == Some(name));
            if fields.iter().any(|(name, _)| place_of(name).is_none()) {
                continue;
            }
            let Some((name, _)) = fields.first() else {
                continue;
            };
            let place = place_of(name);
            all.extend(place.map(|place| KeyAsked {
                step,
                place,
                name: name.clone(),
                part,
            }));
        }
    }
    all
}

/// The field a key is.
// unproved(pending #5241)
pub(super) fn name_of(key: &Key) -> &str {
    key.field.as_ref().map_or(&key.text, |field| &field.name)
}

/// `?field`: a key that an event may be without.
// unproved(pending #5241)
pub(super) fn optional_key(key: &Key) -> bool {
    key.field.as_ref().is_some_and(|field| field.optional)
}

/// Whether one of some keys may be missing (`?user.id`).
// unproved(pending #5241)
pub(super) fn any_optional(keys: &[Key]) -> bool {
    keys.iter()
        .any(|key| key.field.as_ref().is_some_and(|field| field.optional))
}

/// Whether a key of the query or of one of some steps may be missing.
// unproved(pending #5241)
pub(super) fn may_be_missing(shared: &[Key], terms: &[Written]) -> bool {
    any_optional(shared) || terms.iter().any(|term| any_optional(&term.by))
}

// unproved(pending #5241)
pub(super) fn missing_key(optional: bool) -> Choice<MissingKey> {
    if optional {
        MissingKey::Same.into()
    } else {
        MissingKey::Drop.into()
    }
}
