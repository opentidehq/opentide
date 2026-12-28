//! `sequence by ... with maxspan=... [...] [...] until [...]`.
//!
//! Verus: pending #5241
use opentide_core::ByteSpan;
use opentide_eql::reading::{Key, Length, Sequence as Matched, Term as Written};

use super::Work;
use super::parts::{conjuncts, is_shared, open_or, too_deep};
use super::steps::{
    By, KeyAsked, KeyedCategory, any_optional, may_be_missing, missing_key, name_of, need_alike,
    of_keys, optional_key,
};
use crate::esql::value::{DAY, stored};
use crate::form::{
    Argument, Boxed, Choice, Duration, Keys, Limit, Plan, Predicate, Sequence, Step, Term, Value,
    Why, int, list, object,
};
use crate::words::{
    BoxRows, Edge, Edges, JoinKind, ListKey, MissingKey, PickKind, Place, StepTies, Truth,
};

/// The most runs Elasticsearch takes of a step.
const MOST_RUNS: i64 = 100;

impl Work<'_, '_> {
    // unproved(pending #5241)
    pub(super) fn sequence(&mut self, sequence: &Matched, at: ByteSpan) -> Plan {
        let all = stages_of(sequence);
        let terms = all.as_slice();
        let optional = may_be_missing(&sequence.by, terms)
            || sequence.until.iter().any(|term| any_optional(&term.by));
        if self.not_said(sequence, terms) {
            return self.unread_sequence(sequence, at);
        }
        let mut keys = Vec::new();
        for term in terms {
            keys.push(self.keys(&sequence.by, &term.by));
        }
        let last = sequence
            .until
            .as_ref()
            .map(|term| self.keys(&sequence.by, &term.by));
        if !pair_up(&keys, last.as_ref()) {
            return self.unread_sequence(sequence, at);
        }
        need_alike(terms, &mut keys);
        let of_keys = of_keys(terms, &keys);
        let categories = self.category_keys(terms, &keys);
        let mut steps = Vec::new();
        let mut keyed = false;
        let mut first = None;
        for (n, (term, by)) in terms.iter().zip(keys).enumerate() {
            keyed |= !by.terms.is_empty();
            let mut events = self.events_of_step(term, n, &by, optional, &categories, &of_keys);
            if n == 0 && sequence.until.is_some() {
                (events, first) = self.first_of(events, &by);
            }
            let step = numbered(n, events, by.terms, term.runs);
            let step = self.beside(step, terms, n);
            steps.push(step);
        }
        let last_missing = terms.last().is_some_and(|term| term.missing);
        let within = sequence.within.as_ref();
        let missing = keyed.then(|| missing_key(optional));
        let mut plan = self.in_turn(steps, within, missing, last_missing);
        if let (Some(term), Some(by)) = (&sequence.until, last) {
            // `until` is read without a value of a key too.
            let events = self.step(term, &by, false, true);
            let events = self.placed(events, term.at);
            let events = match first {
                Some(first) => but_for(events, first),
                None => events,
            };
            plan = with_until(plan, events, by.terms);
        }
        self.placed(plan, at)
    }

    /// The events of a step, of which each other step asks what it asks of their keys.
    // unproved(pending #5241)
    fn events_of_step(
        &mut self,
        term: &Written,
        n: usize,
        by: &By,
        optional: bool,
        categories: &[KeyedCategory<'_>],
        of_keys: &[KeyAsked<'_>],
    ) -> Plan {
        let events = self.step(term, by, optional, true);
        // A missing event is not asked what the others ask of their keys.
        let events = if term.missing {
            events
        } else {
            let events = self.with_categories(events, n, by, categories);
            self.with_keys(events, n, by, of_keys)
        };
        self.placed(events, term.at)
    }

    /// A step with what is asked of it beside the others.
    // unproved(pending #5241)
    fn beside(&self, step: Step, terms: &[Written], n: usize) -> Step {
        if terms[n].missing {
            return self.forbidden(step, terms, n);
        }
        let before = terms[..n].iter().rposition(|t| !t.missing);
        match self.follows(before) {
            Some(follows) => step.only(follows),
            None => step,
        }
    }

    /// The steps one after the other, as far apart as `maxspan` lets them.
    // unproved(pending #5241)
    fn in_turn(
        &self,
        steps: Vec<Step>,
        within: Option<&Length>,
        missing_key: Option<Choice<MissingKey>>,
        last_missing: bool,
    ) -> Plan {
        let within = within.map(|written| {
            let within = match nanoseconds(written) {
                Some(length) => Limit::stated(Duration(length)),
                None => Limit::any(&self.lower.unknown("maxspan", None), None),
            };
            (within, Edge::Stays.into())
        });
        let keyed = missing_key.is_some();
        let ties = self.lower.unknown("ties", None);
        let mut plan = Plan::sequence(
            steps,
            Sequence {
                order: self.ordered(Place::Last),
                ties: Choice::open(&ties, StepTies::Pick, StepTies::Apart),
                within,
                pick: PickKind::Pending.into(),
                missing_key,
            },
        );
        if keyed {
            plan = plan.with("list_key", ListKey::Each);
        }
        if last_missing {
            plan = plan.with("settled", false);
        }
        plan
    }

    /// Whether no sequence of a module says what a sequence finds.
    // unproved(pending #5241)
    fn not_said(&self, sequence: &Matched, terms: &[Written]) -> bool {
        let first_missing = sequence.terms.first().is_some_and(|term| term.missing);
        // Only a missing event at each end rules out such a sequence together, which
        // no forbidden step says.
        let ends = sequence.terms.last().is_some_and(|t| t.missing);
        // After a missing event, Elasticsearch forgets each `until` event that comes before
        // the last event of the first step that finds one.
        (first_missing && (ends || sequence.until.is_some()))
            // A forbidden step reads the last row of a step of several, and the time
            // of its first is what a missing event before it is told apart by.
            || (self.context.tiebreaker.is_some() && missing_before_runs(terms))
            // What a step that nests too deep asks of its keys is not known.
            || terms.iter().chain(&sequence.until).any(too_deep)
            // A step that loses its alternatives reads every event.
            || self.loses_or(sequence, terms)
    }

    /// Whether a step or `until` loses its alternatives: Elasticsearch puts what
    /// else it asks of a step beside them, and they then need not hold.
    // unproved(pending #5241)
    fn loses_or(&self, sequence: &Matched, terms: &[Written]) -> bool {
        let by = sequence.by.as_slice();
        let step = terms.iter().enumerate().any(|(n, term)| {
            open_or(term.events.as_ref())
                && by.iter().chain(&term.by).all(optional_key)
                && !self.asked_of_step(by, terms, n)
        });
        let until = sequence.until.as_ref();
        step || until.is_some_and(|until| open_or(until.events.as_ref()))
    }

    /// Whether another step's category or condition is asked of step `n` too.
    // unproved(pending #5241)
    fn asked_of_step(&self, by: &[Key], terms: &[Written], n: usize) -> bool {
        !terms[n].missing
            && terms.iter().enumerate().any(|(m, term)| {
                if m == n || term.missing {
                    return false;
                }
                let keys: Vec<&str> = by.iter().chain(&term.by).map(name_of).collect();
                let events = term.events.as_ref();
                events.is_some_and(|e| e.category.is_some() && keys.contains(&self.category()))
                    || conjuncts(events)
                        .into_iter()
                        .any(|part| is_shared(part, &keys))
            })
    }

    /// A sequence that is not lowered, whole: one that only both ends rule out,
    /// one with `until` after a missing event, one whose steps have keys that do not
    /// pair up, which Elasticsearch refuses, one with a step that nests too deep or
    /// loses its `or`, or one with a tiebreaker and a missing event before several
    /// runs.
    // unproved(pending #5241)
    fn unread_sequence(&mut self, sequence: &Matched, at: ByteSpan) -> Plan {
        let of = Argument::Of(Term::text(&sequence.text));
        let of = Boxed::new("sequence", Why::Unsupported, vec![of]);
        let plan = Plan::boxed(of, vec![self.source()], BoxRows::Any);
        self.placed(plan, at)
    }

    /// Whether a row can follow that of the step before it: of two events of one
    /// time of which one lacks the field that breaks ties, Elasticsearch may miss
    /// the second. `None` where no field breaks ties, or no step is before it.
    // unproved(pending #5241)
    fn follows(&self, before: Option<usize>) -> Option<Predicate> {
        let (name, n) = (self.context.tiebreaker?, before?);
        let step = (n + 1).to_string();
        let has = |side| Predicate::present(Term::field(&stored(name), side));
        let found = Predicate::literal(Truth::True);
        let missed = Predicate::literal(Truth::False);
        Some(Predicate::some_of(vec![
            self.at_other_times(&[before]),
            Predicate::all(vec![has(None), has(Some(&step))]),
            Predicate::open(&self.lower.unknown("tiebreaker", None), found, missed),
        ]))
    }

    /// The step of a missing event. It is looked for by time alone, so one at
    /// the time of an event beside it is not between them.
    // unproved(pending #5241)
    fn forbidden(&self, step: Step, terms: &[Written], n: usize) -> Step {
        let step = step.forbidden().with("ties", StepTies::Apart);
        // The field that breaks ties does not put it between them either. A step
        // that finds nothing has no time, so these are the nearest that find an
        // event. Of a step of several, a forbidden step reads the last row,
        // which is the one beside it on this side.
        let before = terms[..n].iter().rposition(|t| !t.missing);
        let after = terms[n..].iter().position(|t| !t.missing).map(|k| n + k);
        match self.context.tiebreaker {
            Some(_) => step.only(self.at_other_times(&[before, after])),
            None => step,
        }
    }

    /// The events of the first step, by a name, and the first of all that have its
    /// keys: Elasticsearch looks for `until` after that one.
    // unproved(pending #5241)
    fn first_of(&mut self, events: Plan, by: &By) -> (Plan, Option<Plan>) {
        let events = self.lower.s.plan("first_step", events, false);
        let mut keyed = events.again();
        for has in self.has_needed(by) {
            keyed = keyed.filter(has);
        }
        let first = keyed.keep(Limit::stated(1), Keys::None, self.ordered(Place::Last));
        (events, Some(first))
    }
}

/// The steps that are matched: `until [..] with runs=n` is that many steps less
/// one, and then `until`.
// unproved(pending #5241)
fn stages_of(sequence: &Matched) -> Vec<Written> {
    let mut all = sequence.terms.clone();
    if let Some(until) = &sequence.until {
        let mut one = until.clone();
        one.runs = None;
        // beyond: Elasticsearch refuses more than 100 runs.
        for _ in 1..until.runs.unwrap_or(1).min(MOST_RUNS) {
            all.push(one.clone());
        }
    }
    all
}

/// Whether a missing event stands before a step of several runs.
// unproved(pending #5241)
fn missing_before_runs(terms: &[Written]) -> bool {
    let mut missing = false;
    for term in terms {
        if term.missing {
            missing = true;
        } else if missing && term.runs.is_some_and(|runs| runs > 1) {
            return true;
        } else {
            missing = false;
        }
    }
    false
}

/// Whether every step has as many keys as every other, the one after `until`
/// too.
// unproved(pending #5241)
fn pair_up(steps: &[By], until: Option<&By>) -> bool {
    let count = steps.first().or(until).map(|by| by.terms.len());
    let mut steps = steps.iter().chain(until);
    steps.all(|by| Some(by.terms.len()) == count)
}

/// The nanoseconds of a `maxspan`.
// unproved(pending #5241)
fn nanoseconds(length: &Length) -> Option<i64> {
    let count: i64 = length.count.parse().ok()?;
    let unit = length.unit.as_deref()?;
    let unit = if unit == "ms" {
        1_000_000
    } else if unit == "s" {
        1_000_000_000
    } else if unit == "m" {
        60_000_000_000
    } else if unit == "h" {
        DAY / 24
    } else if unit == "d" {
        DAY
    } else {
        return None;
    };
    count.checked_mul(unit)
}

/// Some events but for one.
// unproved(pending #5241)
fn but_for(events: Plan, one: Plan) -> Plan {
    let id = || Term::field("$id", None);
    let same = Keys::by(vec![(id(), id())], MissingKey::Drop);
    Plan::join(JoinKind::Anti, events, one, same)
}

/// A step by its number, from 1, and how many times it stands.
// unproved(pending #5241)
fn numbered(n: usize, events: Plan, by: Vec<Term>, runs: Option<i64>) -> Step {
    let step = Step::new(&(n + 1).to_string(), events, by);
    match runs {
        Some(runs) if runs > 1 => step.with("times", int(runs)),
        _ => step,
    }
}

/// A sequence that ends before some events of its key.
// unproved(pending #5241)
fn with_until(plan: Plan, events: Plan, by: Vec<Term>) -> Plan {
    let by = list(by.into_iter().map(Value::json).collect());
    let until = object(vec![
        ("input", events.json()),
        ("by", by),
        ("edges", Edges::RightOpen.json()),
    ]);
    plan.with("until", until)
}
