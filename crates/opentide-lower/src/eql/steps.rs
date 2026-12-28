//! The steps of a sequence or a sample: their events, their keys, and what the other
//! steps ask of those.
//!
//! Verus: pending #5241

use opentide_eql::reading::{Expr, Key, Term as Written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::decimal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::column_of;
#[cfg(verus_keep_ghost)]
use super::meaning::steps::{Log, asked_at};
#[cfg(verus_keep_ghost)]
use super::nodes::{
    apart_from, apart_from_one, held, is_apart_from, is_same_time, lemma_apart, lemma_order_said,
    lemma_side_gives, name_of_step, order_said, row_at, tells_always, tie_column, time_column, time_field,
};
use super::parts::{asked_place, conjuncts, is_same};
#[cfg(verus_keep_ghost)]
use super::condition::asked_of;
#[cfg(verus_keep_ghost)]
use super::read::events_of;
#[cfg(verus_keep_ghost)]
use super::category_field;
use super::{Work, in_category};
use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Choice, Op, Order, Plan, Predicate, Term, Why};
use crate::index::test;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::says_order;
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_all_tells, lemma_plain_gives, tells, tests};
use crate::words::{Dir, MissingKey, Place};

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
}

#[verus_verify]
impl Work<'_, '_> {
    /// Whether a row is of another time than those of some steps.
    #[verus_spec(r =>
        requires
            forall|i: int| 0 <= i < steps@.len() ==> (#[trigger] steps@[i] matches Some(n) ==> n < usize::MAX),
        ensures
            tells_always(r.formal(), apart_from(time_column(self.context), steps@)),
    )]
    #[expect(clippy::too_many_lines, reason = "most of it is the proof of the loop")]
    pub(super) fn at_other_times(&self, steps: &[Option<usize>]) -> Predicate {
        let time = self.time();
        let mut each: Vec<Predicate> = Vec::new();
        proof_decl! { let ghost mut seen = Seq::<usize>::empty(); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= steps@.len(),
                time@ == time_column(self.context),
                forall|k: int| 0 <= k < steps@.len() ==> (#[trigger] steps@[k] matches Some(n) ==> n < usize::MAX),
                each@.len() == seen.len(),
                forall|k: int| 0 <= k < each@.len() ==> tells_always(
                    (#[trigger] each@[k]).formal(),
                    apart_from_one(time@, seen[k] as int),
                ),
                forall|k: int| 0 <= k < seen.len() ==> steps@.take(i as int).contains(Some(#[trigger] seen[k])),
                forall|j: int| 0 <= j < i ==> (#[trigger] steps@[j] matches Some(n) ==> seen.contains(n)),
            decreases steps@.len() - i,
        ))]
        while i < steps.len() {
            proof_decl! { let ghost was = seen; }
            if let Some(n) = steps[i] {
                let other = Term::field(&time, Some(&step_name(n + 1)));
                let own = Term::field(&time, None);
                proof_decl! { let ghost (theirs, mine) = (other, own); }
                let same = test(own, Op::Eq(None), vec![other]);
                proof_decl! { let ghost equal = same; }
                let apart = Predicate::not(same);
                proof_decl! { let ghost holds = apart_from_one(time@, n as int); }
                proof! {
                    assert forall|p: means::Predicate, w: World, at: Scope|
                        #![trigger says(apart.formal(), p), tells(w, p, at, holds(w, at))]
                        says(apart.formal(), p) implies tells(w, p, at, holds(w, at)) by {
                        let q = *p->Not_0;
                        assert(says(equal.formal(), q));
                        assert(tests(q, mine, Op::Eq(None), seq![theirs]));
                        let t = q->Test_0;
                        let (a, b) = (held(at.row, time@), held(row_at(at, n as int), time@));
                        assert(says_term(mine.formal(), t.test));
                        lemma_plain_gives(w, t.test, at, a);
                        assert(says_term(seq![theirs][0].formal(), t.values[0]));
                        lemma_side_gives(w, t.values[0], at, time@, name_of_step(n as int), b);
                        lemma_apart(w, t, at, a, b);
                    }
                    assert(tells_always(apart.formal(), holds));
                    seen = seen.push(n);
                }
                each.push(apart);
                proof! {
                    assert(steps@.take(i + 1) =~= steps@.take(i as int).push(Some(n)));
                    assert forall|k: int| 0 <= k < seen.len() implies steps@.take(i + 1).contains(Some(#[trigger] seen[k])) by {
                        if k < was.len() {
                            let j = steps@.take(i as int).index_of(Some(was[k]));
                            assert(steps@.take(i + 1)[j] == Some(seen[k]));
                        } else {
                            assert(steps@.take(i + 1)[i as int] == Some(seen[k]));
                        }
                    }
                    assert forall|j: int| 0 <= j < i + 1 implies (#[trigger] steps@[j] matches Some(m) ==> seen.contains(m)) by {
                        if j < i {
                            if let Some(m) = steps@[j] {
                                let k = was.index_of(m);
                                assert(seen[k] == m);
                            }
                        } else {
                            assert(seen[was.len() as int] == n);
                        }
                    }
                }
            } else {
                proof! {
                    assert(steps@.take(i + 1) =~= steps@.take(i as int).push(None));
                    assert forall|k: int| 0 <= k < seen.len() implies steps@.take(i + 1).contains(Some(#[trigger] seen[k])) by {
                        let j = steps@.take(i as int).index_of(Some(seen[k]));
                        assert(steps@.take(i + 1)[j] == Some(seen[k]));
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost parts = each@; }
        let r = Predicate::all(each);
        proof! {
            let time = time_column(self.context);
            assert forall|p: means::Predicate, w: World, at: Scope|
                #![trigger says(r.formal(), p), tells(w, p, at, apart_from(time, steps@)(w, at))]
                says(r.formal(), p) implies tells(w, p, at, apart_from(time, steps@)(w, at)) by {
                let ps = p->All_0;
                let hold = Seq::new(parts.len(), |k: int| !is_same_time(w, held(at.row, time), held(row_at(at, seen[k] as int), time)));
                assert forall|k: int| 0 <= k < ps.len() implies tells(w, #[trigger] ps[k], at, hold[k]) by {
                    assert(says(parts[k].formal(), ps[k]));
                    assert(tells(w, ps[k], at, apart_from_one(time, seen[k] as int)(w, at)));
                }
                lemma_all_tells(w, ps, at, hold);
                assert((forall|k: int| 0 <= k < hold.len() ==> hold[k]) == is_apart_from(w, at, time, steps@)) by {
                    if forall|k: int| 0 <= k < hold.len() ==> hold[k] {
                        assert forall|j: int| 0 <= j < steps@.len() && (#[trigger] steps@[j]) is Some implies !is_same_time(
                            w, held(at.row, time), held(row_at(at, steps@[j]->0 as int), time)) by {
                            let k = seen.index_of(steps@[j]->0);
                            assert(hold[k]);
                        }
                    }
                    if is_apart_from(w, at, time, steps@) {
                        assert forall|k: int| 0 <= k < hold.len() implies hold[k] by {
                            assert(steps@.take(i as int).contains(Some(seen[k])));
                            let j = steps@.take(i as int).index_of(Some(seen[k]));
                            assert(steps@[j] is Some);
                        }
                    }
                }
            }
        }
        r
    }

    /// The column of the time.
    #[verus_spec(r =>
        ensures
            r@ == time_column(self.context),
    )]
    pub(super) fn time(&self) -> String {
        column_named(self.context.timestamp.unwrap_or("@timestamp"))
    }

    /// The column of the field that breaks ties, where the request names one.
    #[verus_spec(r =>
        ensures
            match r {
                Some(name) => Some(name@),
                None => None,
            } == tie_column(self.context),
    )]
    #[expect(
        clippy::manual_map,
        reason = "the proof reads the match, not a closure"
    )]
    pub(super) fn breaker(&self) -> Option<String> {
        match self.context.tiebreaker {
            Some(name) => Some(column_named(name)),
            None => None,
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
        if let Some(name) = self.breaker() {
            let by = Term::field(&name, None);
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
        for of in asked {
            if let Some(Some(own)) = by.names.get(of.place) {
                // What the step asks itself is not asked again.
                let mine = |one: &KeyAsked<'_>| {
                    one.step == step && one.place == of.place && is_same(one.part, of.part)
                };
                if asked.iter().any(mine) {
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

/// The name of a step: its number, from 1.
#[verus_spec(r =>
    ensures
        r@ == decimal(n as nat),
)]
pub(super) fn step_name(n: usize) -> String {
    let mut out = String::new();
    super::value::decimal(n as u64, &mut out);
    proof! { assert(out@ =~= decimal(n as nat)); }
    out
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
        for part in conjuncts(term) {
            if let Some(place) = asked_place(part, &by.names)
                && let Some(Some(name)) = by.names.get(place)
            {
                all.push(KeyAsked {
                    step,
                    place,
                    name: name.clone(),
                    part,
                });
            }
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

/// What an event without a key does: it has the key "none" where a key may be missing.
#[verus_spec(r =>
    ensures
        r.formal() == if optional {
            MissingKey::Same.formal()
        } else {
            MissingKey::Drop.formal()
        },
)]
pub(super) fn missing_key(optional: bool) -> Choice<MissingKey> {
    if optional {
        Choice::of(MissingKey::Same)
    } else {
        Choice::of(MissingKey::Drop)
    }
}

/// The column of a field of the request.
#[verus_spec(r =>
    ensures
        r@ == column_of(name@),
)]
fn column_named(name: &str) -> String {
    if name == "@timestamp" {
        "$time".to_owned()
    } else {
        stored(name)
    }
}

verus! {

// The log of a run.
impl Work<'_, '_> {
    /// The log that a run shows this query.
    pub(super) open(super) spec fn log_of(self, w: World) -> Log {
        Log {
            env: w.env,
            own: w.module.tokenizers,
            now: w.run.now,
            ecs: self.lower.of_ecs(),
            query: self.lower.source@,
            events: events_of(w, self.names()),
            category: category_field(self.context),
            timestamp: time_field(self.context),
            tiebreaker: match self.context.tiebreaker {
                Some(name) => Some(name@),
                None => None,
            },
        }
    }
}

/// A condition is asked of the same by the log of a run as where a module reads the row.
pub(super) proof fn lemma_asked_in_log(
    work: Work,
    w: World,
    renamed: Seq<(Seq<char>, Seq<char>)>,
    row: Record,
)
    ensures
        asked_at(work.log_of(w), renamed, row) == asked_of(
            w,
            work.lower.of_ecs(),
            work.lower.source@,
            renamed,
            row,
        ),
{
}

} // verus!
