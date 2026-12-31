//! EQL (#4520): an event query, a sequence or a sample, and its pipes. Its
//! profile is `data/catalogs/eql/mir/`. It reads the plain tree of
//! `opentide_eql::reading`.
//!
//! Verus: pending #5241
mod condition;
#[cfg(verus_keep_ghost)]
mod machine;
#[cfg(verus_keep_ghost)]
pub mod meaning;
#[cfg(verus_keep_ghost)]
mod mirrors;
#[cfg(verus_keep_ghost)]
mod nodes;
mod parts;
mod pipes;
#[cfg(verus_keep_ghost)]
mod read;
mod sample;
mod sequence;
mod steps;
pub(crate) mod value;
#[cfg(verus_keep_ghost)]
mod whole;
#[cfg(verus_keep_ghost)]
mod written;

use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_eql::reading::{Asks, Events, Expr, Key, Query, Says, Term as Written, read};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{lemma_parts_smaller, parts_of};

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

use self::condition::{Lower, Settled};
#[cfg(verus_keep_ghost)]
use self::condition::{asked_of, renamed};
#[cfg(verus_keep_ghost)]
use self::meaning::{is_of, matches, selects, value_of};
use self::pipes::{Rows, asks};
#[cfg(verus_keep_ghost)]
use self::read::{
    both, drafts, every, lemma_filter, lemma_placed_test, lemma_same, lemma_source, passes,
};
#[cfg(verus_keep_ghost)]
use crate::esql::value::doubled;
use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Op, Plan, Predicate, Term, Why};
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
use crate::words::BoxRows;
#[cfg(verus_keep_ghost)]
use crate::words::Case;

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

/// Tells the session of every connective of a query, in the order of the query.
/// A `join` is one box.
#[verus_spec(
    ensures
        final(s).keeps(*old(s)),
)]
fn connectives(s: &mut Session<'_>, query: &Query) {
    match &query.asks {
        Asks::Events(events) => in_events(s, events),
        Asks::Sequence(sequence) => {
            in_keys(s, &sequence.by);
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    s.keeps(*old(s)),
            ))]
            for term in &sequence.terms {
                in_term(s, term);
            }
            if let Some(term) = &sequence.until {
                in_term(s, term);
            }
        }
        Asks::Sample(sample) => {
            in_keys(s, &sample.by);
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    s.keeps(*old(s)),
            ))]
            for term in &sample.terms {
                in_term(s, term);
            }
        }
        Asks::Join(_) => {}
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s.keeps(*old(s)),
    ))]
    for pipe in &query.pipes {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                s.keeps(*old(s)),
        ))]
        for arg in &pipe.args {
            in_expr(s, &arg.of);
        }
    }
}

#[verus_spec(
    ensures
        final(s).keeps(*old(s)),
)]
fn in_events(s: &mut Session<'_>, events: &Events) {
    if let Some(condition) = &events.condition {
        in_expr(s, condition);
    }
}

#[verus_spec(
    ensures
        final(s).keeps(*old(s)),
)]
fn in_keys(s: &mut Session<'_>, keys: &[Key]) {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s.keeps(*old(s)),
    ))]
    for key in keys {
        in_expr(s, &key.of);
    }
}

#[verus_spec(
    ensures
        final(s).keeps(*old(s)),
)]
fn in_term(s: &mut Session<'_>, term: &Written) {
    if let Some(events) = &term.events {
        in_events(s, events);
    }
    in_keys(s, &term.by);
}

#[verus_spec(
    ensures
        final(s).keeps(*old(s)),
    decreases *node,
)]
fn in_expr(s: &mut Session<'_>, node: &Expr) {
    match &node.says {
        Says::And(parts) => s.connective(node.at, Connective::All, &places(parts)),
        Says::Or(parts) => s.connective(node.at, Connective::Any, &places(parts)),
        Says::Not(of) => s.connective(node.at, Connective::Not, &[of.at]),
        _ => {}
    }
    let parts = node.parts();
    proof! { lemma_parts_smaller(*node); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            s.keeps(*old(s)),
            iter.seq() == parts@,
            parts@.len() == parts_of(*node).len(),
            forall|i: int| 0 <= i < parts@.len() ==> *#[trigger] parts@[i] == parts_of(*node)[i],
            forall|i: int| 0 <= i < parts_of(*node).len() ==> is_smaller_than(#[trigger] parts_of(*node)[i], *node),
    ))]
    for part in parts {
        proof! {
            let i = iter.index() as int;
            assert(*part == parts_of(*node)[i]);
        }
        in_expr(s, part);
    }
}

/// Where each of some expressions is.
#[verus_spec(r =>
    ensures
        r@ == of@.map_values(|part: Expr| part.at),
)]
fn places(of: &[Expr]) -> Vec<ByteSpan> {
    let mut all = Vec::with_capacity(of.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@.map_values(|part: Expr| &part),
            all@ == of@.take(iter.index() as int).map_values(|part: Expr| part.at),
    ))]
    for part in of {
        all.push(part.at);
        proof! { assert(all@ =~= of@.take(iter.index() + 1).map_values(|part: Expr| part.at)); }
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    all
}

/// Tells the session of every stage: the query, its pipes and its steps.
#[verus_spec(
    ensures
        final(s).keeps(*old(s)),
)]
fn stages(s: &mut Session<'_>, query: &Query) {
    s.stage(query.at);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s.keeps(*old(s)),
    ))]
    for pipe in &query.pipes {
        s.stage(pipe.at);
    }
    match &query.asks {
        Asks::Sequence(sequence) => {
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    s.keeps(*old(s)),
            ))]
            for term in &sequence.terms {
                s.stage(term.at);
            }
            if let Some(term) = &sequence.until {
                s.stage(term.at);
            }
        }
        Asks::Sample(sample) =>
        {
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    s.keeps(*old(s)),
            ))]
            for term in &sample.terms {
                s.stage(term.at);
            }
        }
        Asks::Events(_) | Asks::Join(_) => {}
    }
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
