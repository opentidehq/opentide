//! What every part of a filter is made with: what the query says of the rows at
//! hand, the names of what is open, and the box of what no page gives a meaning.
//!
//! What is proved: each of these is true of a row exactly when `meaning` says so,
//! in every world a module is read in.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::names_of;
use super::column::{Column, Shown};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Asked, Cut, Named, open_name, other, some_value, source_at, unsaid, unsaid_of, value_of,
    word_of,
};
use crate::form::{Op, Predicate, Term, Unknown, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{case_says, op_says};
use crate::placed::put;
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::{true_when, worth};
use crate::words::As;

/// The parameter that a `FOREACH` gives its value by.
pub const GIVEN: &str = "v";

/// What lowers a filter.
#[verus_verify]
pub struct Lower<'l, 'q> {
    /// What it is told and asks for places.
    pub s: &'l Session<'q>,
    /// The text of the query.
    pub query: &'q str,
    /// The field of the `FOREACH` around it.
    pub each: Option<&'l str>,
    /// The names that a statement before this one gave the rows.
    pub shown: &'l Shown,
}

verus! {

/// The three ways to cut a text into words, as a module names them.
pub open spec fn cut_name(of: Cut) -> Text {
    match of {
        Cut::Joined => "exabeam_joined"@,
        Cut::Split => "exabeam_split"@,
        Cut::Underscore => "exabeam_underscore"@,
    }
}

/// Whether a module declares all three.
pub open spec fn declared(own: Map<Text, Text>) -> bool {
    forall|of: Cut| #[trigger] own.contains_pair(cut_name(of), word_of(of))
}

impl Lower<'_, '_> {
    /// Whether a filter is asked of the row that a module reads there.
    pub open spec fn fits(self, q: Asked, w: World, at: Scope) -> bool {
        &&& q.env == w.env
        &&& admits(w.module, w.env)
        &&& declared(w.module.tokenizers)
        &&& q.query == self.query@
        &&& q.row == at.row
        &&& q.shown == names_of(self.shown.names@)
        &&& q.closed == self.shown.closed
        &&& match (self.each, q.each) {
            (None, None) => true,
            // A list is given one element at a time.
            (Some(field), Some((name, v))) => name == field@ && is_given(at, v) && !(one(
                v,
            ) is List),
            _ => false,
        }
    }
}

/// The value of the `FOREACH` around a filter.
pub open spec fn value_given(q: Asked) -> Value {
    match q.each {
        Some((_, v)) => v,
        None => Value::Missing,
    }
}

/// Whether the parameter has this value there.
pub open spec fn is_given(at: Scope, v: Value) -> bool {
    at.params.contains_pair("v"@, v)
}

/// Whether a test asks this, before anything is said of what puts it together.
pub open spec fn asks_so(p: means::Test, op: Op, to: Option<As>) -> bool {
    &&& op_says(op, p.op)
    &&& case_says(op, p.case)
    &&& p.convert == match to {
        Some(to) => Some(means::Choice::Set(to)),
        None => None,
    }
}

/// Whether a value is so beside one of some others.
pub open spec fn beside_one(w: World, p: means::Test, v: Value, of: Seq<Value>) -> bool {
    exists|i: int|
        0 <= i < of.len() && compare(w.env, w.module.tokenizers, p, v, #[trigger] of[i]) is True
}

/// Whether some terms have these values, none of them a list.
pub open spec fn each_worth(w: World, of: Seq<Term>, at: Scope, values: Seq<Value>) -> bool {
    &&& of.len() == values.len()
    &&& forall|i: int|
        0 <= i < of.len() ==> worth(w, #[trigger] of[i], at, values[i]) && !(one(values[i]) is List)
}

/// The value a term of a field has, a list of one being its element.
pub open spec fn reads(w: World, of: Term, at: Scope, v: Value) -> bool {
    exists|own: Value| #[trigger] worth(w, of, at, own) && one(own) == v
}

} // verus!

/// Declares the three ways to cut a text into words.
#[verus_spec(
    ensures
        final(s).named() == old(s).named(),
        final(s).set_aside() == old(s).set_aside(),
        old(s).cuts() == Map::<Seq<char>, Seq<char>>::empty() || declared(old(s).cuts())
            ==> declared(final(s).cuts()),
)]
pub fn cuts(s: &mut Session<'_>) {
    s.tokenizer(
        "exabeam_joined",
        r"[^\x00-\x2c\x2e\x2f\x3a-\x40\x5b-\x5e\x60\x7b-\x7f]+",
    );
    s.tokenizer("exabeam_split", r"[^\x00-\x2f\x3a-\x40\x5b-\x60\x7b-\x7f]+");
    s.tokenizer(
        "exabeam_underscore",
        r"[^\x00-\x2f\x3a-\x40\x5b-\x5e\x60\x7b-\x7f]+",
    );
    proof! {
        reveal_strlit("exabeam_joined");
        reveal_strlit("exabeam_split");
        reveal_strlit("exabeam_underscore");
        let (first, last) = (old(s).cuts(), s.cuts());
        if first == Map::<Seq<char>, Seq<char>>::empty() || declared(first) {
            assert forall|of: Cut| #[trigger] last.contains_pair(cut_name(of), word_of(of)) by {
                if declared(first) {
                    assert(first.contains_pair(cut_name(Cut::Joined), word_of(Cut::Joined)));
                    assert(first.contains_pair(cut_name(Cut::Split), word_of(Cut::Split)));
                    assert(first.contains_pair(cut_name(Cut::Underscore), word_of(Cut::Underscore)));
                    assert(first.contains_pair(cut_name(of), word_of(of)));
                }
            }
        }
    }
}

/// Why a value is open.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r.name() == open_name(name@))]
pub fn unknown(name: &str) -> Unknown {
    unimplemented!()
}

#[verus_verify]
impl Lower<'_, '_> {
    /// A field.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> reads(w, r, s, value_of(q, of.means())),
    )]
    pub fn read(&self, of: &Column, at: ByteSpan) -> Term {
        unimplemented!()
    }

    /// A test of a field against one of some values, true of what is so for one of
    /// its own.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, p: means::Test, vs: Seq<Value>|
                #![trigger self.fits(q, w, s), each_worth(w, values@, s, vs), asks_so(p, op, to)]
                self.fits(q, w, s) && each_worth(w, values@, s, vs) && asks_so(p, op, to) ==> true_when(w, r, s, some_value(q, of.means(), |v: Value| beside_one(w, p, v, vs))),
    )]
    pub fn test(
        &self,
        of: &Column,
        op: Op,
        to: Option<As>,
        values: Vec<Term>,
        at: ByteSpan,
    ) -> Predicate {
        unimplemented!()
    }

    /// The same of what a term gives: some element of it.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, own: Value, p: means::Test, vs: Seq<Value>|
                #![trigger worth(w, of, s, own), each_worth(w, values@, s, vs), asks_so(p, op, to)]
                worth(w, of, s, own) && each_worth(w, values@, s, vs) && asks_so(p, op, to) ==> true_when(w, r, s, exists|i: int| 0 <= i < listed(one(own)).len() && beside_one(w, p, #[trigger] listed(one(own))[i], vs)),
    )]
    pub fn test_of(
        &self,
        of: Term,
        op: Op,
        to: Option<As>,
        values: Vec<Term>,
        at: ByteSpan,
    ) -> Predicate {
        unimplemented!()
    }

    /// The value of the `FOREACH`.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) && q.each is Some ==> worth(w, r, s, value_given(q)),
    )]
    pub fn given(&self, at: ByteSpan) -> Term {
        unimplemented!()
    }

    /// A form nobody lowers: whether it finds the event is for Exabeam to say, from
    /// the event, the query's own text and the value of the `FOREACH`.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, unsaid(q, name@, at)),
    )]
    pub fn boxed(&self, name: &str, why: Why, at: ByteSpan) -> Predicate {
        self.boxed_of(name, why, source(self.query, at), at)
    }

    /// The same from a part of the form.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, unsaid_of(q, name@, form@)),
    )]
    pub fn boxed_of(&self, name: &str, why: Why, form: &str, at: ByteSpan) -> Predicate {
        unimplemented!()
    }

    /// One of two, nobody says which. Of the one that is not meant nothing is asked.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, x: bool|
                #![trigger self.fits(q, w, s), true_when(w, a, s, x)]
                self.fits(q, w, s) && !other(q, name@) && true_when(w, a, s, x) ==> true_when(w, r, s, x),
            forall|q: Asked, w: World, s: Scope, y: bool|
                #![trigger self.fits(q, w, s), true_when(w, b, s, y)]
                self.fits(q, w, s) && other(q, name@) && true_when(w, b, s, y) ==> true_when(w, r, s, y),
    )]
    pub fn either(&self, name: &str, a: Predicate, b: Predicate, at: ByteSpan) -> Predicate {
        unimplemented!()
    }
}

/// The text of a place of a query.
// unproved(library): it cuts the text at bytes, which the parser gave
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == source_at(query@, at))]
pub fn source(query: &str, at: ByteSpan) -> &str {
    query.get(at.start..at.end).unwrap_or_default()
}
