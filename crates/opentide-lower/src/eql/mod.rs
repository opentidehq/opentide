//! EQL (#4520): an event query, a sequence or a sample, and its pipes. Its
//! profile is `data/catalogs/eql/mir/`. It reads the plain tree of
//! `opentide_eql::reading`.
//!
//! Verus: pending #5241

mod condition;
#[cfg(verus_keep_ghost)]
pub mod meaning;
#[cfg(verus_keep_ghost)]
mod read;
pub(crate) mod value;

use std::collections::BTreeSet;
use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_eql::reading::{
    Asks, Events, Expr, How, Key, Length, Pipe, Query, Sample, Says, Sequence as Matched, Sign,
    Term as Written, read,
};

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one};
use vstd::prelude::*;

use self::condition::{Lower, Settled, fields_in, literal_of, settled};
#[cfg(verus_keep_ghost)]
use self::condition::{asked_of, renamed};
#[cfg(verus_keep_ghost)]
use self::meaning::{is_of, matches, selects, value_of};
#[cfg(verus_keep_ghost)]
use self::read::{
    both, drafts, every, lemma_filter, lemma_placed_test, lemma_same, lemma_source, passes,
};
use crate::eql::value::{Literal, wild};
#[cfg(verus_keep_ghost)]
use crate::esql::value::doubled;
use crate::esql::value::{DAY, stored};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{
    Agg, Aggregate, Argument, Boxed, Choice, Constant, Duration, Frame, Keys, Limit, Op, Order,
    Plan, Predicate, Sequence, Step, Term, Why, int, object,
};
use crate::index::test;
use crate::kuery::sources;
#[cfg(verus_keep_ghost)]
use crate::kuery::{meaning as kibana, reads_all};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, says, says_plan, says_term};
use crate::profile::Profile;
use crate::seal::Connective;
use crate::session::{Lowered, Refused, Session};
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_plain_gives, lemma_tests_tell, lemma_text_worth, one_meets, tells, true_when,
    worth,
};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
use crate::words::{
    BoxRows, Dir, Edge, Edges, JoinKind, ListKey, MissingKey, PickKind, Place, StepTies, Truth,
};

/// What EQL means.
static PROFILE: LazyLock<Profile> = LazyLock::new(|| {
    Profile::read(&[
        opentide_dataset::text!("data/catalogs/eql/mir/answers.toml"),
        opentide_dataset::text!("data/catalogs/eql/mir/functions.toml"),
    ])
    .unwrap_or_else(|wrong| unreachable!("a test reads the profile: {wrong}"))
});

/// The profile of the language.
#[must_use]
pub fn profile() -> &'static Profile {
    &PROFILE
}

/// What is known of a query beside its text: what a request of it says.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, Default)]
pub struct Context<'c> {
    /// The indices it reads; `events` when nobody says.
    pub indices: &'c [&'c str],
    /// The field of the event category; `event.category` when left out.
    pub category: Option<&'c str>,
    /// The field that orders events; `@timestamp` when left out.
    pub timestamp: Option<&'c str>,
    /// The field that orders events of one time.
    pub tiebreaker: Option<&'c str>,
}

/// An EQL query as a module.
///
/// # Errors
///
/// When it does not parse, or is no query.
// unproved(pending #5241)
pub fn lower(source: &str, context: Context<'_>) -> Result<Lowered, Refused> {
    let query = read(source).map_err(|e| Refused::Syntax(Some(e.at), e.says))?;
    let Some(query) = query else {
        return Err(Refused::Empty);
    };
    if source.len() > i32::MAX as usize {
        return Err(Refused::Long);
    }
    let mut s = Session::new(profile(), source);
    connectives(&mut s, &query);
    stages(&mut s, &query);
    let ecs = !context.indices.is_empty() && opentide_ecs::indices_are_ecs(context.indices);
    if !context.indices.is_empty() {
        s.used("index".to_owned());
    }
    for (name, given) in [
        ("event_category_override", context.category),
        ("timestamp_field", context.timestamp),
        ("tiebreaker_field", context.tiebreaker),
    ] {
        if given.is_some() {
            s.used(name.to_owned());
        }
    }
    let mut work = Work {
        lower: Lower::new(s, source, ecs),
        context,
    };
    let plan = match &query.asks {
        Asks::Events(events) => {
            let plan = work.events(events);
            work.placed(plan, query.at)
        }
        Asks::Sequence(sequence) => work.sequence(sequence, query.at),
        Asks::Sample(sample) => work.sample(sample, query.at),
        Asks::Join(text) => {
            let of = vec![Argument::Of(Term::text(text))];
            let of = Boxed::new("join", Why::Unsupported, of);
            let plan = Plan::boxed(of, vec![work.source()], BoxRows::Any);
            work.placed(plan, query.at)
        }
    };
    let of = match &query.asks {
        Asks::Events(events) => match asks(events) {
            Settled::Is(true) => Rows::Everything,
            Settled::Unsure => Rows::Unsure,
            _ => Rows::Events,
        },
        _ => Rows::Sequences,
    };
    let plan = work.pipes(plan, of, &query.pipes);
    work.lower.s.finish_boxing(plan)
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

/// Tells the session of every connective of a query, in the order of the query.
/// A `join` is one box.
// unproved(pending #5241)
fn connectives(s: &mut Session<'_>, query: &Query) {
    match &query.asks {
        Asks::Events(events) => in_events(s, events),
        Asks::Sequence(sequence) => {
            in_keys(s, &sequence.by);
            for term in sequence.terms.iter().chain(&sequence.until) {
                in_term(s, term);
            }
        }
        Asks::Sample(sample) => {
            in_keys(s, &sample.by);
            for term in &sample.terms {
                in_term(s, term);
            }
        }
        Asks::Join(_) => {}
    }
    for pipe in &query.pipes {
        for arg in &pipe.args {
            in_expr(s, &arg.of);
        }
    }
}

// unproved(pending #5241)
fn in_events(s: &mut Session<'_>, events: &Events) {
    if let Some(condition) = &events.condition {
        in_expr(s, condition);
    }
}

// unproved(pending #5241)
fn in_keys(s: &mut Session<'_>, keys: &[Key]) {
    for key in keys {
        in_expr(s, &key.of);
    }
}

// unproved(pending #5241)
fn in_term(s: &mut Session<'_>, term: &Written) {
    if let Some(events) = &term.events {
        in_events(s, events);
    }
    in_keys(s, &term.by);
}

// unproved(pending #5241)
fn in_expr(s: &mut Session<'_>, node: &Expr) {
    match &node.says {
        Says::And(parts) => s.connective(node.at, Connective::All, &places(parts)),
        Says::Or(parts) => s.connective(node.at, Connective::Any, &places(parts)),
        Says::Not(of) => s.connective(node.at, Connective::Not, &[of.at]),
        _ => {}
    }
    for part in node.parts() {
        in_expr(s, part);
    }
}

/// Where each of some expressions is.
// unproved(pending #5241)
fn places(of: &[Expr]) -> Vec<ByteSpan> {
    of.iter().map(|part| part.at).collect()
}

/// Tells the session of every stage: the query, its pipes and its steps.
// unproved(pending #5241)
fn stages(s: &mut Session<'_>, query: &Query) {
    s.stage(query.at);
    for pipe in &query.pipes {
        s.stage(pipe.at);
    }
    match &query.asks {
        Asks::Sequence(sequence) => {
            for term in sequence.terms.iter().chain(&sequence.until) {
                s.stage(term.at);
            }
        }
        Asks::Sample(sample) => {
            for term in &sample.terms {
                s.stage(term.at);
            }
        }
        Asks::Events(_) | Asks::Join(_) => {}
    }
}

/// What a pipe reads.
#[derive(Clone, Copy, PartialEq)]
enum Rows {
    Sequences,
    Events,
    /// The events of a query that asks for no category and nothing else.
    Everything,
    /// The events of one of which it isn't said whether it does.
    Unsure,
}

/// Whether an event query asks for anything: `any where true` does not.
// unproved(pending #5241)
fn asks(events: &Events) -> Settled {
    if events.category.is_some() {
        return Settled::No;
    }
    events.condition.as_ref().map_or(Settled::Is(true), settled)
}

verus! {

/// The field of the event category: the request's, or `event.category`.
pub open spec fn category_field(context: Context<'_>) -> Text {
    match context.category {
        Some(name) => name@,
        None => "event.category"@,
    }
}

impl Work<'_, '_> {
    /// The indices it reads.
    spec fn names(self) -> Seq<Text> {
        kibana::sources(self.context.indices@)
    }

    /// Whether an event meets `category where condition`.
    spec fn met(self, events: Events) -> read::Asks {
        |w: World, row: Record|
            matches(
                asked_of(
                    w,
                    self.lower.of_ecs(),
                    self.lower.source@,
                    renamed(self.lower.renamed),
                    row,
                ),
                category_field(self.context),
                events,
            )
    }

    /// Whether an event is of a category.
    spec fn in_category(self, name: Text) -> read::Asks {
        |w: World, row: Record|
            is_of(
                asked_of(
                    w,
                    self.lower.of_ecs(),
                    self.lower.source@,
                    renamed(self.lower.renamed),
                    row,
                ),
                category_field(self.context),
                name,
            )
    }

    /// Whether a condition selects an event.
    spec fn selected(self, condition: Expr) -> read::Asks {
        |w: World, row: Record|
            selects(
                asked_of(
                    w,
                    self.lower.of_ecs(),
                    self.lower.source@,
                    renamed(self.lower.renamed),
                    row,
                ),
                condition,
            )
    }

    /// Whether it lowers the same query as another, in the same way.
    spec fn goes_on(self, of: Self) -> bool {
        self.lower.goes_on(of.lower) && self.context == of.context
    }
}

} // verus!
/// One query at work.
#[verus_verify]
struct Work<'q, 'c> {
    lower: Lower<'q>,
    context: Context<'c>,
}

/// A condition of a step that reads nothing but its keys: the first it names.
struct KeyAsked<'e> {
    step: usize,
    place: usize,
    name: String,
    part: &'e Expr,
}

/// The category of a step that is one of its keys.
struct KeyedCategory<'e> {
    step: usize,
    place: usize,
    name: &'e str,
}

/// Whether a field holds a category.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, field, at, v)]
            worth(w, field, at, v) ==> true_when(w, r, at, one_meets(w.env, w.module.tokenizers, means::Op::Eq, Case::Exact, v, seq![Value::Str(name@)])),
)]
fn in_category(field: Term, name: &str) -> Predicate {
    let is = vec![Term::text(name)];
    proof_decl! { let ghost given = is@; }
    let r = test(field, Op::Eq(None), is);
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, field, at, v)]
            worth(w, field, at, v) implies true_when(w, r, at, one_meets(w.env, w.module.tokenizers, means::Op::Eq, Case::Exact, v, seq![Value::Str(name@)])) by {
            lemma_text_worth(w, given[0], at, name@);
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies
                tells(w, p, at, one_meets(w.env, w.module.tokenizers, means::Op::Eq, Case::Exact, v, seq![Value::Str(name@)])) by {
                lemma_tests_tell(w, p, field, Op::Eq(None), given, at, v, seq![Value::Str(name@)]);
            }
        }
    }
    r
}

/// The keys of a sequence or a sample.
struct By {
    /// What they are.
    terms: Vec<Term>,
    /// Those an event has to have.
    needed: Vec<Term>,
    /// The field of each.
    names: Vec<Option<String>>,
}

#[verus_verify]
impl Work<'_, '_> {
    /// The same plan with its place.
    #[verus_spec(r => ensures dressed(r.formal(), plan.formal()))]
    fn placed(&self, plan: Plan, at: ByteSpan) -> Plan {
        plan.at(self.lower.s.place(at), self.lower.s.via())
    }

    /// Every event of the indices.
    #[verus_spec(r =>
        ensures
            forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> reads_all(p, kibana::sources(self.context.indices@)),
    )]
    fn source(&self) -> Plan {
        Plan::source(&sources(self.context.indices))
    }

    /// `category where condition`, in a query or in brackets.
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            drafts(r, old(self).names(), old(self).met(*events)),
    )]
    fn events(&mut self, events: &Events) -> Plan {
        let mut plan = self.source();
        proof_decl! {
            let ghost names = self.names();
            let ghost met = self.met(*events);
            let ghost mut so = every();
        }
        proof! { lemma_source(plan, names); }
        if let Some(category) = &events.category {
            let is = self.of_category(&category.name);
            proof_decl! { let ghost own = is; }
            let is = is.at(self.lower.s.place(category.at), self.lower.s.via());
            proof_decl! { let ghost (input, meets) = (plan, is); }
            plan = plan.filter(is);
            proof! {
                let of = self.in_category(category.name@);
                lemma_placed_test(meets, own, of);
                lemma_filter(plan, input, meets, names, so, of);
                so = both(so, of);
            }
        }
        if let Some(condition) = &events.condition {
            proof_decl! { let ghost was = *self; }
            let holds = self.lower.filter(condition);
            proof_decl! { let ghost (input, meets) = (plan, holds); }
            plan = plan.filter(holds);
            proof! {
                let of = was.selected(*condition);
                assert forall|p: means::Predicate, w: World, at: Scope|
                    #![trigger says(meets.formal(), p), tells(w, p, at, of(w, at.row))]
                    says(meets.formal(), p) && admits(w.module, w.env) implies tells(w, p, at, of(w, at.row)) by {
                    let q = asked_of(w, was.lower.of_ecs(), was.lower.source@, renamed(was.lower.renamed), at.row);
                    assert(was.lower.fits(q, w, at));
                }
                lemma_filter(plan, input, meets, names, so, of);
                so = both(so, of);
            }
        }
        proof! { lemma_same(plan, names, so, met); }
        plan
    }

    /// Whether an event is of a category.
    #[verus_spec(r =>
        ensures
            passes(r, self.in_category(name@)),
    )]
    fn of_category(&self, name: &str) -> Predicate {
        let of = Term::field(&stored(self.category()), None);
        proof_decl! { let ghost given = of; }
        let r = in_category(of, name);
        proof! {
            let is = self.in_category(name@);
            assert forall|p: means::Predicate, w: World, at: Scope|
                #![trigger says(r.formal(), p), tells(w, p, at, is(w, at.row))]
                says(r.formal(), p) && admits(w.module, w.env) implies tells(w, p, at, is(w, at.row)) by {
                let v = one(column(Value::Map(at.row), doubled(category_field(self.context))));
                assert forall|x: means::Term| #[trigger] says_term(given.formal(), x) implies gives(w, x, at, v) by {
                    lemma_plain_gives(w, x, at, v);
                }
                assert(worth(w, given, at, v));
            }
        }
        r
    }

    /// The field of the event category.
    #[verus_spec(r => ensures r@ == category_field(self.context))]
    fn category(&self) -> &str {
        self.context.category.unwrap_or("event.category")
    }
}

impl Work<'_, '_> {
    /// The steps whose category is one of their keys: its place among them.
    // unproved(pending #5241)
    fn category_keys<'e>(&self, terms: &'e [Written], keys: &[By]) -> Vec<KeyedCategory<'e>> {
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
    fn with_categories(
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
    fn at_other_times(&self, steps: &[Option<usize>]) -> Predicate {
        let time = self.time();
        let each = steps.iter().flatten().map(|n| {
            let other = Term::field(&time, Some(&(n + 1).to_string()));
            let own = Term::field(&time, None);
            let same = Predicate::test(own, Op::Eq(None), vec![other], Truth::False);
            Predicate::not(same)
        });
        Predicate::all(each.collect())
    }

    /// The column of the time.
    // unproved(pending #5241)
    fn time(&self) -> String {
        match self.context.timestamp {
            None | Some("@timestamp") => "$time".to_owned(),
            Some(other) => stored(other),
        }
    }

    /// The order of the events: their time, and the field that breaks ties. The events
    /// that lack that field are first or last among those of their time.
    // unproved(pending #5241)
    fn ordered(&self, untied: Place) -> Order {
        let mut keys = vec![(
            Term::field(&self.time(), None),
            Dir::Asc.into(),
            Place::First.into(),
        )];
        if let Some(name) = self.context.tiebreaker {
            let by = Term::field(&stored(name), None);
            keys.push((by, Dir::Asc.into(), untied.into()));
        }
        Order(keys)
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

    /// The keys of a step: those of the whole query first, then its own.
    // unproved(pending #5241)
    fn keys(&self, shared: &[Key], own: &[Key]) -> By {
        let mut by = By {
            terms: Vec::new(),
            needed: Vec::new(),
            names: Vec::new(),
        };
        for key in shared.iter().chain(own) {
            let term = match &key.field {
                Some(field) => {
                    let term = self.lower.column(&field.name);
                    if !field.optional {
                        by.needed.push(term.again());
                    }
                    by.names.push(Some(field.name.clone()));
                    term
                }
                // Elasticsearch takes only fields.
                None => {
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
    fn step(&mut self, term: &Written, by: &By, optional: bool, timed: bool) -> Plan {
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
        if !optional || by.needed.is_empty() {
            return plan;
        }
        let have = by.needed.iter().map(|key| Predicate::present(key.again()));
        plan.filter(Predicate::all(have.collect()))
    }

    /// The events of a step that meet what the others ask of their keys.
    // unproved(pending #5241)
    fn with_keys(&mut self, mut plan: Plan, step: usize, by: &By, asked: &[KeyAsked<'_>]) -> Plan {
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

    /// The events of the first step, by a name, and the first of all that have its
    /// keys: Elasticsearch looks for `until` after that one.
    // unproved(pending #5241)
    fn first_of(&mut self, events: Plan, by: &By) -> (Plan, Option<Plan>) {
        let events = self.lower.s.plan("first_step", events, false);
        let mut keyed = events.again();
        for key in &by.needed {
            keyed = keyed.filter(Predicate::present(key.again()));
        }
        let first = keyed.keep(Limit::stated(1), Keys::None, self.ordered(Place::Last));
        (events, Some(first))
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

    // unproved(pending #5241)
    fn sequence(&mut self, sequence: &Matched, at: ByteSpan) -> Plan {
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
        let of_keys = of_keys(terms, &keys);
        let categories = self.category_keys(terms, &keys);
        let mut steps = Vec::new();
        let mut keyed = false;
        let mut first = None;
        for (n, (term, by)) in terms.iter().zip(keys).enumerate() {
            keyed |= !by.terms.is_empty();
            let events = self.step(term, &by, optional, true);
            // A missing event is not asked what the others ask of their keys.
            let events = if term.missing {
                events
            } else {
                let events = self.with_categories(events, n, &by, &categories);
                self.with_keys(events, n, &by, &of_keys)
            };
            let mut events = self.placed(events, term.at);
            if n == 0 && sequence.until.is_some() {
                (events, first) = self.first_of(events, &by);
            }
            let step = Step::new(&(n + 1).to_string(), events, by.terms);
            let step = match term.runs {
                Some(runs) if runs > 1 => step.with("times", int(runs)),
                _ => step,
            };
            let before = terms[..n].iter().rposition(|t| !t.missing);
            let step = if term.missing {
                self.forbidden(step, terms, n)
            } else if let Some(follows) = self.follows(before) {
                step.only(follows)
            } else {
                step
            };
            steps.push(step);
        }
        let within = sequence.within.as_ref().map(|written| {
            let within = match nanoseconds(written) {
                Some(length) => Limit::stated(Duration(length)),
                None => Limit::any(&self.lower.unknown("maxspan", None), None),
            };
            (within, Edge::Stays.into())
        });
        let last_missing = terms.last().is_some_and(|term| term.missing);
        let ties = self.lower.unknown("ties", None);
        let mut plan = Plan::sequence(
            steps,
            Sequence {
                order: self.ordered(Place::Last),
                ties: Choice::open(&ties, StepTies::Pick, StepTies::Apart),
                within,
                pick: PickKind::Pending.into(),
                missing_key: keyed.then(|| missing_key(optional)),
            },
        );
        if keyed {
            plan = plan.with("list_key", ListKey::Each);
        }
        if last_missing {
            plan = plan.with("settled", false);
        }
        if let (Some(term), Some(by)) = (&sequence.until, last) {
            // `until` is read without a value of a key too.
            let events = self.step(term, &by, false, true);
            let events = self.placed(events, term.at);
            let events = match first {
                Some(first) => but_for(events, first),
                None => events,
            };
            let by =
                crate::form::list(by.terms.into_iter().map(crate::form::Value::json).collect());
            let until = object(vec![
                ("input", crate::form::Value::json(events)),
                ("by", by),
                ("edges", crate::form::Value::json(Edges::RightOpen)),
            ]);
            plan = plan.with("until", until);
        }
        self.placed(plan, at)
    }

    // unproved(pending #5241)
    fn sample(&mut self, sample: &Sample, at: ByteSpan) -> Plan {
        let terms = sample.terms.as_slice();
        let optional = may_be_missing(&sample.by, terms);
        let same = same_keys(sample);
        let deep = terms.iter().any(too_deep);
        if deep || (!same && (optional || !unlike_keys(sample))) {
            return self.unread_sample(sample, at);
        }
        let mut keys = Vec::new();
        for term in terms {
            keys.push(self.keys(&sample.by, &term.by));
        }
        let of_keys = of_keys(terms, &keys);
        let categories = self.category_keys(terms, &keys);
        let given = !categories.is_empty() || !of_keys.is_empty();
        if given && keys.iter().all(|by| by.needed.is_empty()) {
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

    /// `| head 5` and `| tail 5`.
    ///
    /// Sequences are in the order they ended. Of events, a pipe that is not of
    /// the first one's kind counts from where the first would have stopped, also
    /// where there are fewer events: `head 10 | tail 2` is the ninth and the
    /// tenth. Where the query asks for nothing, the first pipe keeps the latest
    /// events whichever it is.
    // unproved(pending #5241)
    fn pipes(&mut self, mut plan: Plan, of: Rows, pipes: &[Pipe]) -> Plan {
        let events = of != Rows::Sequences;
        let mut kind = None;
        let mut first: Option<(bool, u32)> = None;
        for pipe in pipes {
            let name = pipe.name.as_str();
            let keeps = name == "head" || name == "tail";
            let same = *kind.get_or_insert(name) == name;
            let next = match (pipe.count, first) {
                (_, None) if of == Rows::Unsure => boxed(plan, pipe),
                (Some(count), Some((latest, most))) if keeps && events && !same && count < most => {
                    first = Some((latest, count));
                    self.after_place(plan, latest, most - count)
                }
                (Some(count), _) if keeps => {
                    let latest = match of {
                        Rows::Everything => same,
                        _ => name == "tail",
                    };
                    let (_, most) = *first.get_or_insert((latest, count));
                    first = first.map(|(latest, _)| (latest, most.min(count)));
                    let order = if events {
                        self.towards(latest)
                    } else {
                        let by = Term::field("last", None);
                        Order(vec![(by, towards(latest).into(), Place::Last.into())])
                    };
                    plan.keep(Limit::stated(count), Keys::None, order)
                }
                _ => boxed(plan, pipe),
            };
            plan = self.placed(next, pipe.at);
            plan = self.lower.s.eased(plan);
        }
        plan
    }

    /// The order of events, or the same from the latest.
    // unproved(pending #5241)
    fn towards(&self, latest: bool) -> Order {
        let mut order = self.ordered(Place::First);
        for (_, dir, place) in &mut order.0 {
            *dir = towards(latest).into();
            *place = if latest { Place::Last } else { Place::First }.into();
        }
        order
    }

    /// The events after the first `skip`.
    // unproved(pending #5241)
    fn after_place(&self, plan: Plan, latest: bool, skip: u32) -> Plan {
        const PLACE: &str = "$place";
        let place = Aggregate::new(PLACE, Agg::RowNumber);
        let place = plan.window(Keys::None, self.towards(latest), Frame::All, vec![place]);
        let of = Term::field(PLACE, None);
        let skip = Term::constant(Constant::Int(i64::from(skip)));
        let after = Predicate::test(of, Op::Gt, vec![skip], Truth::False);
        place.filter(after).without(vec![PLACE.to_owned()])
    }
}

/// The most runs Elasticsearch takes of a step.
const MOST_RUNS: i64 = 100;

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

/// The field a key is.
// unproved(pending #5241)
fn name_of(key: &Key) -> &str {
    key.field.as_ref().map_or(&key.text, |field| &field.name)
}

/// `?field`: a key that an event may be without.
// unproved(pending #5241)
fn optional_key(key: &Key) -> bool {
    key.field.as_ref().is_some_and(|field| field.optional)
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

/// The parts of a step's condition that `and` joins.
// unproved(pending #5241)
fn conjuncts(events: Option<&Events>) -> Vec<&Expr> {
    let mut all = Vec::new();
    if let Some(condition) = events.and_then(|e| e.condition.as_ref()) {
        gather_conjuncts(condition, &mut all);
    }
    all
}

/// Adds the parts of a condition that `and` joins, also those of a part.
// unproved(pending #5241)
fn gather_conjuncts<'e>(node: &'e Expr, all: &mut Vec<&'e Expr>) {
    let node = unwrapped(node);
    if let Says::And(parts) = &node.says {
        for part in parts {
            gather_conjuncts(part, all);
        }
    } else {
        all.push(node);
    }
}

/// What a condition is without the `== true` and the like that stand beside it, and
/// without a `not` of a `not`.
// unproved(pending #5241)
fn unwrapped(node: &Expr) -> &Expr {
    let (mut same, mut at, mut holds) = (node, node, true);
    loop {
        let (of, truth) = match &at.says {
            Says::Not(of) => (&**of, false),
            Says::Compare(left, sign, right) => match beside_truth(left, *sign, right) {
                Some(inner) => inner,
                None => return same,
            },
            _ => return same,
        };
        at = of;
        holds = holds == truth;
        if holds {
            same = at;
        }
    }
}

/// Whether Elasticsearch asks a part of a step's condition of the other steps
/// too: one that reads nothing but their keys, and has no `or`.
// unproved(pending #5241)
fn is_shared(part: &Expr, keys: &[&str]) -> bool {
    let fields = fields_in(part);
    !fields.is_empty()
        && !alternative(part)
        && fields.iter().all(|(name, _)| keys.contains(&name.as_str()))
}

/// Whether a list is one that Elasticsearch writes as an `or`: of `:`, `in~` and
/// `like~` any of two or more, of `like` one with a wildcard.
// unproved(pending #5241)
fn several(how: How, values: &[Expr]) -> bool {
    values.len() > 1
        && match how {
            How::Is | How::InFold | How::LikeFold => true,
            How::Like => values
                .iter()
                .any(|v| matches!(&v.says, Says::Text(text) if wild(text))),
            _ => false,
        }
}

/// Whether an `or` is left in a condition as Elasticsearch rewrites it.
// unproved(pending #5241)
fn alternative(node: &Expr) -> bool {
    match &node.says {
        Says::Or(arms) => !is_one_in(arms),
        Says::Among { how, values, .. } if several(*how, values) => true,
        _ => node.parts().into_iter().any(alternative),
    }
}

/// The field that `name == literal` or `name in (...)` compares, and whether it is `?name`:
/// Elasticsearch takes `name` and `?name` for two.
// unproved(pending #5241)
fn equated(node: &Expr) -> Option<(&str, bool)> {
    let literal = |e: &Expr| literal_of(e).is_some_and(|l| l != Literal::Null);
    match &node.says {
        Says::Compare(left, Sign::Eq, right) => match (&left.says, &right.says) {
            (Says::Field { name, optional }, _) if literal(right) => Some((name, *optional)),
            (_, Says::Field { name, optional }) if literal(left) => Some((name, *optional)),
            _ => None,
        },
        Says::Among {
            of,
            negated: false,
            how: How::In,
            ..
        } => match &of.says {
            Says::Field { name, optional } => Some((name, *optional)),
            _ => None,
        },
        _ => None,
    }
}

/// Whether the arms of an `or` are one `in`: each is never true or an equality of
/// one field.
// unproved(pending #5241)
fn is_one_in(arms: &[Expr]) -> bool {
    let mut field = None;
    for arm in arms {
        if settled(arm) == Settled::Is(false) {
            continue;
        }
        let Some(name) = equated(arm) else {
            return false;
        };
        if *field.get_or_insert(name) != name {
            return false;
        }
    }
    true
}

/// The condition that `== true` and the like stand beside, and whether it is to hold.
// unproved(pending #5241)
fn beside_truth<'e>(left: &'e Expr, sign: Sign, right: &'e Expr) -> Option<(&'e Expr, bool)> {
    let (of, truth) = match (&left.says, &right.says) {
        (_, Says::Bool(truth)) => (left, *truth),
        (Says::Bool(truth), _) => (right, *truth),
        _ => return None,
    };
    match sign {
        Sign::Eq => Some((of, truth)),
        Sign::Ne => Some((of, !truth)),
        _ => None,
    }
}

/// Whether Elasticsearch asks a condition, or where it is not to `hold` its negation, as
/// alternatives and nothing else.
// unproved(pending #5241)
fn bare_or(node: &Expr, hold: bool) -> bool {
    match &node.says {
        Says::Not(of) => bare_or(of, !hold),
        Says::And(parts) | Says::Or(parts) => {
            let or = matches!(node.says, Says::Or(_)) == hold;
            // A part that is the same for every event, and decides nothing, goes.
            let gone = Settled::Is(hold != or);
            let left: Vec<&Expr> = parts.iter().filter(|p| settled(p) != gone).collect();
            match left.as_slice() {
                [] => false,
                [one] => bare_or(one, hold),
                _ if or => !(hold && is_one_in(parts)),
                all => {
                    leaves_or(all, hold) || {
                        // An optional field without a mapping may make a part one that goes.
                        let sure: Vec<&Expr> = parts.iter().filter(|p| !may_go(p, hold)).collect();
                        match sure.as_slice() {
                            [] => parts.iter().any(|part| bare_or(part, hold)),
                            [one] => bare_or(one, hold),
                            all => leaves_or(all, hold),
                        }
                    }
                }
            }
        }
        Says::Compare(left, sign, right) => {
            beside_truth(left, *sign, right).is_some_and(|(of, truth)| bare_or(of, hold == truth))
        }
        Says::Among {
            negated,
            how,
            values,
            ..
        } => *negated != hold && several(*how, values),
        _ => false,
    }
}

/// Whether a part of what is all asked may be true for every event, or false where it is
/// not to `hold`.
// unproved(pending #5241)
fn may_go(part: &Expr, hold: bool) -> bool {
    match settled(part) {
        Settled::Is(is) => is == hold,
        Settled::No => false,
        Settled::Unsure => match &part.says {
            Says::Not(of) => may_go(of, !hold),
            Says::And(parts) | Says::Or(parts) => {
                let unsure = parts.iter().filter(|p| settled(p) == Settled::Unsure);
                let or = matches!(part.says, Says::Or(_)) == hold;
                // What two such parts make together is not said by either.
                unsure.count() > 1
                    || (or && parts.iter().any(|part| may_go(part, hold)))
                    || parts.iter().all(|part| may_go(part, hold))
            }
            _ => may_hold_unread(part, hold),
        },
    }
}

/// Whether a condition, or where it is not to `hold` its negation, may be true for every
/// event where the field it compares has no mapping: of a field and a literal only `!=` is.
// unproved(pending #5241)
fn may_hold_unread(node: &Expr, hold: bool) -> bool {
    let field = |e: &Expr| matches!(e.says, Says::Field { .. });
    let literal = |e: &Expr| literal_of(e).is_some_and(|l| l != Literal::Null);
    match &node.says {
        Says::Compare(left, sign, right)
            if field(left) && literal(right) || literal(left) && field(right) =>
        {
            match sign {
                Sign::Ne => hold,
                Sign::Eq => !hold,
                _ => false,
            }
        }
        Says::Among { of, values, .. } if field(of) && values.iter().all(literal) => false,
        _ => true,
    }
}

/// Whether parts that are all asked leave alternatives: `(a or b) and (a or c)` is
/// `a or (b and c)` for Elasticsearch, which takes out what the parts share.
// unproved(pending #5241)
fn leaves_or(parts: &[&Expr], hold: bool) -> bool {
    let arms: Vec<Vec<Arm>> = parts.iter().map(|part| arms_of(part, hold)).collect();
    arms.iter().all(|arms| arms.len() > 1)
        && arms.iter().enumerate().any(|(n, one)| {
            let mut others = arms[n + 1..].iter().flatten();
            others.any(|other| one.iter().any(|arm| arm.may_be(other)))
        })
}

/// One alternative of a condition, by what it reads and compares with.
struct Arm {
    /// The fields.
    fields: BTreeSet<String>,
    /// The literals, or nothing where one is worked out.
    literals: Option<BTreeSet<String>>,
}

impl Arm {
    // unproved(pending #5241)
    fn of(nodes: &[&Expr]) -> Self {
        let mut arm = Self {
            fields: BTreeSet::new(),
            literals: Some(BTreeSet::new()),
        };
        for node in nodes {
            arm.read(node);
        }
        arm
    }

    // unproved(pending #5241)
    fn read(&mut self, node: &Expr) {
        match &node.says {
            Says::Field { name, .. } => {
                self.fields.insert(name.clone());
            }
            Says::Text(_) | Says::Number(_) => {
                // `01` is 1 and `1.50` is 1.5.
                let value = match literal_of(node) {
                    Some(Literal::Text(text)) => Some(text),
                    Some(Literal::Int(n)) => Some(n.to_string()),
                    Some(Literal::Real(x, _)) => Some(x.to_string()),
                    _ => None,
                };
                match (&mut self.literals, value) {
                    (Some(literals), Some(value)) => {
                        literals.insert(value);
                    }
                    _ => self.literals = None,
                }
            }
            // `a == 1 + 1` is `a == 2`.
            Says::Math(..) | Says::Signed { .. } | Says::Call { .. } | Says::Other(_) => {
                self.literals = None;
            }
            _ => {}
        }
        for part in node.parts() {
            self.read(part);
        }
    }

    /// Whether the two may be one condition for Elasticsearch, once it has left out what is
    /// always so and what another part says: then they read a field and a literal in common.
    // unproved(pending #5241)
    fn may_be(&self, other: &Self) -> bool {
        let one = match (&self.literals, &other.literals) {
            (Some(one), Some(two)) => one.is_empty() || two.is_empty() || !one.is_disjoint(two),
            _ => true,
        };
        one && !self.fields.is_disjoint(&other.fields)
    }
}

/// The alternatives of a condition, or of its negation; itself where it has none.
// unproved(pending #5241)
fn arms_of(node: &Expr, hold: bool) -> Vec<Arm> {
    match &node.says {
        Says::Not(of) => arms_of(of, !hold),
        Says::And(parts) | Says::Or(parts) => {
            let or = matches!(node.says, Says::Or(_)) == hold;
            if or || bare_or(node, hold) {
                parts.iter().flat_map(|part| arms_of(part, hold)).collect()
            } else {
                vec![Arm::of(&[node])]
            }
        }
        Says::Compare(left, sign, right) => match beside_truth(left, *sign, right) {
            Some((of, truth)) => arms_of(of, hold == truth),
            None => vec![Arm::of(&[node])],
        },
        Says::Among {
            of,
            negated,
            how,
            values,
        } if *negated != hold && several(*how, values) => {
            values.iter().map(|value| Arm::of(&[of, value])).collect()
        }
        _ => vec![Arm::of(&[node])],
    }
}

/// Whether the brackets name no category and ask alternatives alone.
// unproved(pending #5241)
fn open_or(events: Option<&Events>) -> bool {
    events.is_some_and(|events| {
        events.category.is_none() && events.condition.as_ref().is_some_and(|c| bare_or(c, true))
    })
}

/// Whether the condition of a step is only its text.
// unproved(pending #5241)
fn too_deep(term: &Written) -> bool {
    let condition = term.events.as_ref().and_then(|e| e.condition.as_ref());
    condition.is_some_and(|c| matches!(c.says, Says::Other(_)))
}

/// What the steps ask of nothing but their keys. Elasticsearch asks each of every
/// step, which matters where an event has several values of a key. Where it reads
/// several keys, the first it names is the other step's own there, and the others
/// keep their names. A missing event asks nothing.
// unproved(pending #5241)
fn of_keys<'e>(terms: &'e [Written], keys: &[By]) -> Vec<KeyAsked<'e>> {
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

/// Some events but for one.
// unproved(pending #5241)
fn but_for(events: Plan, one: Plan) -> Plan {
    let id = || Term::field("$id", None);
    let same = Keys::by(vec![(id(), id())], MissingKey::Drop);
    Plan::join(JoinKind::Anti, events, one, same)
}

/// A pipe that is not lowered.
// unproved(pending #5241)
fn boxed(plan: Plan, pipe: &Pipe) -> Plan {
    let args = pipe.args.iter();
    let args = args.map(|arg| Argument::Of(Term::text(&arg.text)));
    let of = Boxed::new(&pipe.name, Why::Unsupported, args.collect());
    Plan::boxed(of, vec![plan], BoxRows::Any)
}

/// Whether one of some keys may be missing (`?user.id`).
// unproved(pending #5241)
fn any_optional(keys: &[Key]) -> bool {
    keys.iter()
        .any(|key| key.field.as_ref().is_some_and(|field| field.optional))
}

/// Whether a key of the query or of one of some steps may be missing.
// unproved(pending #5241)
fn may_be_missing(shared: &[Key], terms: &[Written]) -> bool {
    any_optional(shared) || terms.iter().any(|term| any_optional(&term.by))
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

/// Whether every step has as many keys as every other, the one after `until`
/// too.
// unproved(pending #5241)
fn pair_up(steps: &[By], until: Option<&By>) -> bool {
    let count = steps.first().or(until).map(|by| by.terms.len());
    let mut steps = steps.iter().chain(until);
    steps.all(|by| Some(by.terms.len()) == count)
}

const fn towards(latest: bool) -> Dir {
    if latest { Dir::Desc } else { Dir::Asc }
}

// unproved(pending #5241)
fn missing_key(optional: bool) -> Choice<MissingKey> {
    if optional {
        MissingKey::Same.into()
    } else {
        MissingKey::Drop.into()
    }
}
