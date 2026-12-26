//! What every part of a filter is made with: what the query says of an event, the names
//! of what is open, and the box of what no page gives a meaning.
//!
//! What is proved: each of these is true of an event exactly when `meaning` says so, in
//! every world a module is read in.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, one};
use vstd::prelude::*;

use super::kind::Kind;
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, open_name, other, source_at, steady, unsaid, unsaid_so};
#[cfg(verus_keep_ghost)]
use crate::called::all_worth;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Choice, Constant, Predicate, Term, Unknown, Why};
use crate::placed::{put, term};
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::{answer, true_when, value_in, worth};
use crate::words::{Case, Depends, OnFailure, Repeats};

/// What lowers a filter.
#[verus_verify]
pub struct Lower<'l, 'q> {
    /// What it is told and asks for places.
    pub s: &'l Session<'q>,
    /// The text of the query.
    pub query: &'q str,
    /// The language that the names of what is open begin with.
    pub language: &'static str,
}

verus! {

impl Lower<'_, '_> {
    /// Whether a filter is asked of the row that a module reads there.
    pub open spec fn fits(self, q: Asked, w: World, here: Scope) -> bool {
        &&& q.env == w.env
        &&& q.own == w.module.tokenizers
        &&& admits(w.module, w.env)
        &&& steady(w.env)
        &&& q.query == self.query@
        &&& q.language == self.language@
        &&& q.row == here.row
    }

    /// Whether a term has this value, of every event.
    pub open spec fn gives(self, r: Term, v: spec_fn(Asked) -> Value) -> bool {
        forall|q: Asked, w: World, here: Scope| #[trigger]
            self.fits(q, w, here) ==> worth(w, r, here, v(q))
    }

    /// Whether a predicate is true of just these events.
    pub open spec fn finds(self, r: Predicate, so: spec_fn(Asked) -> bool) -> bool {
        forall|q: Asked, w: World, here: Scope| #[trigger]
            self.fits(q, w, here) ==> true_when(w, r, here, so(q))
    }
}

} // verus!

/// What the profile says of an open value.
// unproved(no-promise): a sentence of the profile, for a person
#[verus_verify(external_body)]
fn because(name: &str) -> String {
    super::profile().map_or_else(|wrong| wrong.0.clone(), |of| of.unknown(name).reason)
}

/// The text of a place of a query.
// unproved(library): it cuts the text at bytes, which the parser gave
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == source_at(query@, at))]
pub fn source(query: &str, at: ByteSpan) -> &str {
    query.get(at.start..at.end).unwrap_or_default()
}

#[verus_verify]
impl Lower<'_, '_> {
    /// Why a value is open.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) ==> r.name() == open_name(q, name@),
    )]
    pub fn unknown(&self, name: &str) -> Unknown {
        let mut id = self.language.to_owned();
        id.push_str(":");
        id.push_str(name);
        proof! { assert(id@ =~= self.language@ + ":"@ + name@); }
        Unknown::new(&id, &because(name))
    }

    /// Letter case as written, or ignored by a folding no page names.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, c: means::Choice<Case>|
                #![trigger self.fits(q, w, here), taken(w.env, c)]
                self.fits(q, w, here) && form::option::<Case>(r.formal()) == Some(c) ==> taken(w.env, c) == meaning::case_of(q, exact),
    )]
    pub fn folding(&self, exact: bool) -> Choice<Case> {
        if exact {
            Case::Exact.into()
        } else {
            Choice::open(&self.unknown("fold"), Case::Ascii, Case::Simple)
        }
    }

    /// A constant.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            value_in(of) matches Some(v) ==> self.gives(r, |q: Asked| v),
    )]
    pub fn constant(&self, of: Constant, at: ByteSpan) -> Term {
        term(self.s, Term::constant(of), at)
    }

    /// A text.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures self.gives(r, |q: Asked| Value::Str(of@)))]
    pub fn text(&self, of: &str, at: ByteSpan) -> Term {
        term(self.s, Term::text(of), at)
    }

    /// A field of the event.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures self.gives(r, |q: Asked| meaning::read(q, name@)))]
    pub fn read(&self, name: &str, at: ByteSpan) -> Term {
        let column = if name == "timestamp" { "$time" } else { name };
        term(self.s, Term::field(column, None), at)
    }

    /// A time as the number SentinelOne has for it, where a value is computed with.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> worth(w, r, here, meaning::computed(w.env, kind, v)),
    )]
    pub fn computed(&self, kind: Option<Kind>, of: Term, at: ByteSpan) -> Term {
        if matches!(kind, Some(Kind::Time)) {
            let made = Term::call("cast", vec![of])
                .with("to", "int")
                .with("unit", "1ns");
            term(self.s, made, at)
        } else {
            of
        }
    }

    /// A form that a module does not say: what it gives is for SentinelOne to say, from
    /// the event and the query's own text.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures self.gives(r, |q: Asked| unsaid(q, name@, at)))]
    pub fn boxed(&self, name: &str, why: Why, at: ByteSpan) -> Term {
        let text = self.text(source(self.query, at), at);
        self.opaque(
            name,
            why,
            Depends::Args,
            vec![Argument::Row, Argument::Of(text)],
            at,
        )
    }

    /// What a function that a module does not compute gives for these: its arguments
    /// decide it, or what is outside of the query.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            reads is Args || reads is Outside,
        ensures
            forall|q: Asked, w: World, here: Scope, vs: Seq<Value>|
                #![trigger self.fits(q, w, here), all_worth(w, args@, here, vs)]
                self.fits(q, w, here) && all_worth(w, args@, here, vs) ==> worth(
                    w, r, here,
                    if reads is Args { answer(q.env, name@, vs) } else { meaning::located(q.env, name@, vs) },
                ),
    )]
    pub fn answered(
        &self,
        name: &str,
        why: Why,
        reads: Depends,
        args: Vec<Term>,
        at: ByteSpan,
    ) -> Term {
        let args = args.into_iter().map(Argument::Of).collect();
        self.opaque(name, why, reads, args, at)
    }

    /// A box, which gives the same for the same.
    #[verus_verify(external_body)]
    fn opaque(
        &self,
        name: &str,
        why: Why,
        reads: Depends,
        args: Vec<Argument>,
        at: ByteSpan,
    ) -> Term {
        let mut of = Boxed::new(name, why, args);
        of.reads = Some(reads);
        of.same_answer = Some(Repeats::Always);
        of.on_failure = Some(OnFailure::Missing);
        term(self.s, Term::boxed(of), at)
    }

    /// Whether a value is `true`.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> true_when(w, r, here, one(v) == Value::Bool(true)),
    )]
    pub fn so(&self, of: Term, at: ByteSpan) -> Predicate {
        put(self.s, Predicate::truth(of), at)
    }

    /// A condition that a module does not say.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures self.finds(r, |q: Asked| unsaid_so(q, name@, at)))]
    pub fn boxed_so(&self, name: &str, why: Why, at: ByteSpan) -> Predicate {
        let of = self.boxed(name, why, at);
        self.so(of, at)
    }

    /// One of two, nobody says which. Of the one that is not meant nothing is asked.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, x: bool|
                #![trigger self.fits(q, w, here), true_when(w, a, here, x)]
                self.fits(q, w, here) && !other(q, name@) && true_when(w, a, here, x) ==> true_when(w, r, here, x),
            forall|q: Asked, w: World, here: Scope, y: bool|
                #![trigger self.fits(q, w, here), true_when(w, b, here, y)]
                self.fits(q, w, here) && other(q, name@) && true_when(w, b, here, y) ==> true_when(w, r, here, y),
    )]
    pub fn either(&self, name: &str, a: Predicate, b: Predicate, at: ByteSpan) -> Predicate {
        put(self.s, Predicate::open(&self.unknown(name), a, b), at)
    }

    /// The same of two terms.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, a, here, v)]
                self.fits(q, w, here) && !other(q, name@) && worth(w, a, here, v) ==> worth(w, r, here, v),
            forall|q: Asked, w: World, here: Scope, u: Value|
                #![trigger self.fits(q, w, here), worth(w, b, here, u)]
                self.fits(q, w, here) && other(q, name@) && worth(w, b, here, u) ==> worth(w, r, here, u),
    )]
    pub fn either_term(&self, name: &str, a: Term, b: Term, at: ByteSpan) -> Term {
        term(self.s, Term::open(&self.unknown(name), a, b), at)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_text_of_a_place_is_the_querys() {
        assert_eq!(source("a:é b", ByteSpan::new(2, 4)), "é");
        // A place that no parser gives: past the end, or inside a character.
        assert_eq!(source("a:é b", ByteSpan::new(2, 9)), "");
        assert_eq!(source("a:é b", ByteSpan::new(3, 4)), "");
    }
}
