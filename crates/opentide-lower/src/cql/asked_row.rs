//! The box of `match()` for a key with more rows than are taken, and what it answers.
//!
//! What is proved: the term that `asked_row` writes is LogScale's answer to `match row`, asked
//! with the text of the call, the column's name and the event's fields of the key
//! ([`row_inputs`]), which is what the written meaning asks (`row_answer`).

use opentide_core::ByteSpan;
use opentide_cql::reading::Call;
use vstd::prelude::*;

use super::{Flow, Lowerer};
use crate::form::{Argument, Boxed, Term, Why};
use crate::placed;
use crate::words::{Depends, OnFailure, Repeats};

#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, field, source_at};
#[cfg(verus_keep_ghost)]
use super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::seen::lemma_seen;
#[cfg(verus_keep_ghost)]
use super::stages::joins::row_inputs;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{argument_says, box_says, plainly, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{answer, argument_gives, gives, lemma_box_gives, lemma_text_worth, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};

verus! {

/// What the box is told, of the values that are asked of a row.
pub open spec fn asked_inputs(q: Asked, at: ByteSpan, column: Text, fields: Seq<Text>) -> Seq<
    Value,
> {
    row_inputs(source_at(q.query, at), column, |name: Text| field(q, name), fields)
}

/// Whether each argument gives its value in every row that sees what is asked of it.
#[verifier::opaque]
spec fn told_so(
    l: Lowerer<'_>,
    flow: Flow,
    args: Seq<Argument>,
    values: spec_fn(Asked) -> Seq<Value>,
) -> bool {
    forall|q: Asked, w: World, s: Scope, i: int|
        #![trigger l.place(flow.cols).sees(q, w, s), args[i]]
        l.place(flow.cols).sees(q, w, s) && 0 <= i < args.len() ==> match args[i] {
            Argument::Of(t) => plainly(t.formal()) && worth(w, t, s, values(q)[i]),
            Argument::Named(_, t) => worth(w, t, s, values(q)[i]),
            Argument::Row => false,
        }
}

/// The text of the call and the column's name are told as they are.
proof fn lemma_told_texts(
    l: Lowerer<'_>,
    flow: Flow,
    args: Seq<Argument>,
    values: spec_fn(Asked) -> Seq<Value>,
    first: Term,
    second: Term,
    written: Text,
    column: Text,
)
    requires
        args == seq![Argument::Of(first), Argument::Of(second)],
        plainly(first.formal()),
        plainly(second.formal()),
        forall|x: means::Term| #[trigger]
            says_term(first.formal(), x) ==> x == means::Term::Const(Value::Str(written)),
        forall|x: means::Term| #[trigger]
            says_term(second.formal(), x) ==> x == means::Term::Const(Value::Str(column)),
        forall|q: Asked| q.query == l.query@ ==> (#[trigger] values(q))[1] == Value::Str(column),
        forall|q: Asked| q.query == l.query@ ==> (#[trigger] values(q))[0] == Value::Str(written),
    ensures
        told_so(l, flow, args, values),
{
    reveal(told_so);
    assert forall|q: Asked, w: World, s: Scope, i: int|
        #![trigger l.place(flow.cols).sees(q, w, s), args[i]]
        l.place(flow.cols).sees(q, w, s) && 0 <= i < args.len() implies match args[i] {
        Argument::Of(t) => plainly(t.formal()) && worth(w, t, s, values(q)[i]),
        Argument::Named(_, t) => worth(w, t, s, values(q)[i]),
        Argument::Row => false,
    } by {
        lemma_asked_of(l, flow, q, w, s);
        if i == 0 {
            lemma_text_worth(w, first, s, written);
        } else {
            assert(args[i] == Argument::Of(second));
            lemma_text_worth(w, second, s, column);
        }
    }
}

/// What sees a row is asked in the text of the query.
proof fn lemma_asked_of(l: Lowerer<'_>, flow: Flow, q: Asked, w: World, s: Scope)
    requires
        l.place(flow.cols).sees(q, w, s),
    ensures
        q.query == l.query@,
{
}

/// One more argument that gives its value.
proof fn lemma_told_push(
    l: Lowerer<'_>,
    flow: Flow,
    had: Seq<Argument>,
    args: Seq<Argument>,
    values: spec_fn(Asked) -> Seq<Value>,
    name: String,
    term: Term,
)
    requires
        told_so(l, flow, had, values),
        args == had.push(Argument::Named(name, term)),
        forall|q: Asked, w: World, s: Scope| #[trigger]
            l.place(flow.cols).sees(q, w, s) ==> worth(w, term, s, values(q)[had.len() as int]),
    ensures
        told_so(l, flow, args, values),
{
    reveal(told_so);
    assert forall|q: Asked, w: World, s: Scope, i: int|
        #![trigger l.place(flow.cols).sees(q, w, s), args[i]]
        l.place(flow.cols).sees(q, w, s) && 0 <= i < args.len() implies match args[i] {
        Argument::Of(t) => plainly(t.formal()) && worth(w, t, s, values(q)[i]),
        Argument::Named(_, t) => worth(w, t, s, values(q)[i]),
        Argument::Row => false,
    } by {
        if i < had.len() {
            assert(args[i] == had[i]);
        }
    }
}

/// A box of `match row` whose arguments give these values is the answer to them.
proof fn lemma_row_box(r: Term, made: Term, of: Boxed, w: World, s: Scope, values: Seq<Value>)
    requires
        admits(w.module, w.env),
        of.name@ == "match row"@,
        of.reads == Some(Depends::Args),
        of.same_answer == Some(Repeats::Always),
        of.on_failure == Some(OnFailure::Missing),
        of.args@.len() == values.len(),
        forall|i: int|
            0 <= i < of.args@.len() ==> match #[trigger] of.args@[i] {
                Argument::Of(t) => plainly(t.formal()) && worth(w, t, s, values[i]),
                Argument::Named(_, t) => worth(w, t, s, values[i]),
                Argument::Row => false,
            },
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> (x matches means::Term::Opaque(call) && box_says(
                of,
                call,
            )),
        forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> says_term(made.formal(), x),
    ensures
        worth(w, r, s, answer(w.env, "match row"@, values)),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        s,
        answer(w.env, "match row"@, values),
    ) by {
        assert(says_term(made.formal(), x));
        let call = x->Opaque_0;
        assert(box_says(of, call));
        assert forall|i: int| 0 <= i < values.len() implies argument_gives(
            w,
            #[trigger] call.args[i],
            s,
            values[i],
        ) by {
            assert(argument_says(of.args@[i], call.args[i]));
        }
        lemma_box_gives(w, call, s, values);
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// What LogScale answers for one name a match adds, where the key has more
    /// rows than are taken. The answer depends on the call, the name and the
    /// event's keys, and on nothing else that the event holds.
    #[verus_spec(r =>
        ensures
            same ==> forall|q: Asked, w: World, s: Scope| #[trigger] self.place(flow.cols).sees(q, w, s) ==>
                worth(w, r, s, answer(q.env, "match row"@, asked_inputs(q, call.at, name@, texts_of(fields@)))),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn asked_row(
        &self,
        call: &Call,
        flow: &Flow,
        name: &str,
        fields: &[String],
        same: bool,
        at: ByteSpan,
    ) -> Term {
        proof_decl! {
            let ghost values = |q: Asked| asked_inputs(q, call.at, name@, texts_of(fields@));
        }
        let written = Term::text(self.source(call.at));
        let text = placed::plain_term(&self.s, written, at);
        let written = Term::text(name);
        let named = placed::plain_term(&self.s, written, at);
        proof_decl! { let ghost (first, second) = (text, named); }
        let mut args = vec![Argument::Of(text), Argument::Of(named)];
        proof! {
            assert(args@ =~= seq![Argument::Of(first), Argument::Of(second)]);
            lemma_told_texts(*self, *flow, args@, values, first, second, source_at(self.query@, call.at), name@);
        }
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= fields@.len(),
                args@.len() == 2 + next,
                values == (|q: Asked| asked_inputs(q, call.at, name@, texts_of(fields@))),
                told_so(*self, *flow, args@, values),
            decreases fields@.len() - next,
        ))]
        while next < fields.len() {
            let read = self.read(fields[next].as_str(), &flow.cols, at).0;
            proof_decl! { let ghost (term, had) = (read, args@); }
            let named_by = fields[next].clone();
            proof_decl! { let ghost called = named_by; }
            args.push(Argument::Named(named_by, read));
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(flow.cols).sees(q, w, s)
                    implies worth(w, term, s, values(q)[had.len() as int]) by {
                    assert(values(q)[had.len() as int] == field(q, fields@[next as int]@));
                }
                lemma_told_push(*self, *flow, had, args@, values, called, term);
            }
            next += 1;
        }
        let mut of = Boxed::new("match row", Why::Unsupported, args);
        of.reads = Some(Depends::Args);
        // Where several rows are taken, the events they make hold the same
        // keys and each gets its own row, so the answers may differ.
        of.same_answer = if same { Some(Repeats::Always) } else { None };
        of.on_failure = Some(OnFailure::Missing);
        proof_decl! { let ghost asked = of; }
        let made = Term::boxed(of);
        proof_decl! { let ghost b = made; }
        let r = placed::term(&self.s, made, call.at);
        proof! {
            if same {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(flow.cols).sees(q, w, s)
                    implies worth(w, r, s, answer(q.env, "match row"@, values(q))) by {
                    lemma_seen(self.place(flow.cols), q, w, s);
                    reveal(told_so);
                    assert(asked.args@.len() == values(q).len());
                    assert forall|i: int| 0 <= i < asked.args@.len() implies match #[trigger] asked.args@[i] {
                        Argument::Of(t) => plainly(t.formal()) && worth(w, t, s, values(q)[i]),
                        Argument::Named(_, t) => worth(w, t, s, values(q)[i]),
                        Argument::Row => false,
                    } by {}
                    lemma_row_box(r, b, asked, w, s, values(q));
                }
            }
        }
        r
    }
}
