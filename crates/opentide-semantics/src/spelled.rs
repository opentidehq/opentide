//! What a term or a predicate made of several parts gives, said again as an
//! equation over what each part gives, by its number: `equation.rs` does the
//! same for plans. A program that computes the parts one by one is compared
//! with these, and never opens `each` itself.

use vstd::prelude::*;

use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::equation::saying;
#[cfg(verus_keep_ghost)]
use crate::function::call;
use crate::keys::Says;
#[cfg(verus_keep_ghost)]
use crate::lineage::{call_same, each_same};
use crate::meaning::World;
#[cfg(verus_keep_ghost)]
use crate::meaning::*;
use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::test::test;
use crate::truth::Truth;
#[cfg(verus_keep_ghost)]
use crate::truth::{all, any, not, settle};
use crate::value::*;

verus! {

/// What the term with this number gives.
pub open spec fn nth_term(w: World, of: Seq<Term>, at: Scope) -> spec_fn(int) -> Fate<Value> {
    |i: int| term(w, of[i], at.part(i as nat))
}

/// What the predicate with this number says.
pub open spec fn nth_pred(w: World, of: Seq<Predicate>, at: Scope) -> spec_fn(int) -> Fate<Truth> {
    |i: int| pred(w, of[i], at.part(i as nat))
}

/// What the argument with this number is.
pub open spec fn nth_argument(w: World, of: Seq<Argument>, at: Scope) -> spec_fn(int) -> Fate<
    Value,
> {
    |i: int|
        match of[i] {
            Argument::Row => Ok(Value::Map(visible(at.row))),
            Argument::Term(_, x) => term(w, x, at.part(i as nat)),
        }
}

/// What the value with this number of some columns' terms is.
pub open spec fn nth_set(w: World, of: Seq<(Text, Term)>, at: Scope) -> spec_fn(int) -> Fate<
    Value,
> {
    |i: int| term(w, of[i].1, at.part(i as nat))
}

/// What a function's own term or predicate gives for an element.
pub open spec fn inner_of(w: World, f: Function, own: Scope) -> spec_fn(int, Value) -> Fate<Value> {
    |i: int, v: Value|
        match f {
            Function::ListMap { name, make } => term(w, *make, own.element(i as nat, name, v)),
            Function::ListFilter { name, condition } => match pred(
                w,
                *condition,
                own.element(i as nat, name, v),
            ) {
                Ok(t) => Ok(Value::Bool(t is True)),
                Err(stop) => Err(stop),
            },
            Function::Bin { origin: Some(origin), .. } => term(w, *origin, own),
            _ => Ok(Value::Missing),
        }
}

/// Some terms.
#[verifier::spinoff_prover]
pub proof fn lemma_terms(w: World, of: Seq<Term>, at: Scope)
    ensures
        terms(w, of, at) == each(of.len(), nth_term(w, of, at)),
{
    reveal(terms);
    broadcast use each_same;

}

/// Some predicates.
#[verifier::spinoff_prover]
pub proof fn lemma_preds(w: World, of: Seq<Predicate>, at: Scope)
    ensures
        preds(w, of, at) == each(of.len(), nth_pred(w, of, at)),
{
    reveal(preds);
    broadcast use each_same;

}

/// Some arguments.
#[verifier::spinoff_prover]
pub proof fn lemma_arguments(w: World, of: Seq<Argument>, at: Scope)
    ensures
        arguments(w, of, at) == each(of.len(), nth_argument(w, of, at)),
{
    reveal(arguments);
    broadcast use each_same;

}

/// A call.
#[verifier::spinoff_prover]
pub proof fn lemma_call(w: World, f: Function, args: Seq<Term>, each_element: bool, at: Scope)
    ensures
        term(w, Term::Call(f, args, each_element), at) == match each(
            args.len(),
            nth_term(w, args, at),
        ) {
            Ok(values) => call(w.env, f, values, each_element, inner_of(w, f, at.part(args.len()))),
            Err(Stop::Row) => match f {
                Function::Bin { origin: Some(origin), .. } => match term(
                    w,
                    *origin,
                    at.part(args.len()),
                ) {
                    Err(stop) => Err(stop),
                    Ok(_) => Err(Stop::Row),
                },
                _ => Err(Stop::Row),
            },
            Err(stop) => Err(stop),
        },
{
    reveal(term);
    reveal(pred);
    broadcast use {each_same, call_same};

}

/// "The row's value."
#[verifier::spinoff_prover]
pub broadcast proof fn lemma_field(w: World, name: Text, of: Option<Text>, at: Scope)
    ensures
        #[trigger] term(w, Term::Field(name, of), at) == Ok::<Value, Stop>(
            one(
                column(
                    Value::Map(
                        match of {
                            None => at.row,
                            Some(side) => if at.of.contains_key(side) {
                                at.of[side]
                            } else {
                                Seq::empty()
                            },
                        },
                    ),
                    name,
                ),
            ),
        ),
{
    reveal(term);
}

/// "The value of the same column as the row has it."
#[verifier::spinoff_prover]
pub broadcast proof fn lemma_held(w: World, name: Text, of: Option<Text>, at: Scope)
    ensures
        #[trigger] term(w, Term::Held(name, of), at) == Ok::<Value, Stop>(
            column(
                Value::Map(
                    match of {
                        None => at.row,
                        Some(side) => if at.of.contains_key(side) {
                            at.of[side]
                        } else {
                            Seq::empty()
                        },
                    },
                ),
                name,
            ),
        ),
{
    reveal(term);
}

/// A constant.
#[verifier::spinoff_prover]
pub broadcast proof fn lemma_const(w: World, v: Value, at: Scope)
    ensures
        #[trigger] term(w, Term::Const(v), at) == Ok::<Value, Stop>(v),
{
    reveal(term);
}

/// "The first t whose p is true."
#[verifier::spinoff_prover]
pub broadcast proof fn lemma_choose(
    w: World,
    cases: Seq<(Predicate, Term)>,
    otherwise: Option<Box<Term>>,
    at: Scope,
)
    ensures
        #[trigger] term(w, Term::Choose(cases, otherwise), at) == match first_case(
            w,
            cases,
            at,
            0,
        ) {
            Err(stop) => Err(stop),
            Ok(Some(v)) => Ok(v),
            Ok(None) => match otherwise {
                Some(x) => term(w, *x, at.part(cases.len())),
                None => Ok(Value::Missing),
            },
        },
{
    reveal(term);
}

/// A predicate as a value.
#[verifier::spinoff_prover]
pub broadcast proof fn lemma_bool(w: World, p: Box<Predicate>, at: Scope)
    ensures
        #[trigger] term(w, Term::Bool(p), at) == match pred(w, *p, at) {
            Err(stop) => Err(stop),
            Ok(Truth::True) => Ok(Value::Bool(true)),
            Ok(Truth::False) => Ok(Value::Bool(false)),
            Ok(Truth::Unknown) => Ok(Value::Missing),
        },
{
    reveal(term);
}

/// A parameter.
#[verifier::spinoff_prover]
pub broadcast proof fn lemma_param(w: World, name: Text, at: Scope)
    ensures
        #[trigger] term(w, Term::Param(name), at) == Ok::<Value, Stop>(
            if at.params.contains_key(name) {
                at.params[name]
            } else {
                Value::Missing
            },
        ),
{
    reveal(term);
}

/// An element.
#[verifier::spinoff_prover]
pub broadcast proof fn lemma_element(w: World, name: Text, at: Scope)
    ensures
        #[trigger] term(w, Term::Element(name), at) == Ok::<Value, Stop>(
            if at.elements.contains_key(name) {
                at.elements[name]
            } else {
                Value::Missing
            },
        ),
{
    reveal(term);
}

/// The terms that have no parts.
#[verifier::spinoff_prover]
pub broadcast proof fn lemma_run(w: World, x: Term, at: Scope)
    requires
        x is Now || x is Start || x is End || x is Row || x is Columns,
    ensures
        #[trigger] term(w, x, at) == Ok::<Value, Stop>(
            match x {
                Term::Now => Value::Time(w.run.now),
                Term::Start => time_or_missing(w.run.start),
                Term::End => time_or_missing(w.run.end),
                Term::Columns => Value::List(each_value(visible(at.row))),
                _ => Value::List(leaves(Value::Map(at.row.filter(|c: (Text, Value)| !own(c.0))))),
            },
        ),
{
    reveal(term);
}

/// An open term.
#[verifier::spinoff_prover]
pub broadcast proof fn lemma_open_term(w: World, open: Open<Term>, at: Scope)
    ensures
        open.candidates is None ==> #[trigger] term(w, Term::Open(open), at) == Ok::<Value, Stop>(
            (w.env.opened)(open.id).value,
        ),
        open.candidates matches Some(all) ==> all.len() > 0 ==> term(w, Term::Open(open), at) == ({
            let nth = (w.env.opened)(open.id).nth;
            term(
                w,
                all[if nth < all.len() {
                    nth as int
                } else {
                    0
                }],
                at,
            )
        }),
{
    reveal(term);
}

/// The truth value that a value stands for.
pub open spec fn as_truth(v: Value) -> Truth {
    match v {
        Value::Bool(true) => Truth::True,
        Value::Bool(false) => Truth::False,
        _ => Truth::Unknown,
    }
}

/// An open predicate.
#[verifier::spinoff_prover]
pub broadcast proof fn lemma_open_pred(w: World, open: Open<Predicate>, at: Scope)
    ensures
        open.candidates is None ==> #[trigger] pred(w, Predicate::Open(open), at) == Ok::<
            Truth,
            Stop,
        >(as_truth((w.env.opened)(open.id).value)),
        open.candidates matches Some(all) ==> all.len() > 0 ==> pred(w, Predicate::Open(open), at)
            == ({
            let nth = (w.env.opened)(open.id).nth;
            pred(
                w,
                all[if nth < all.len() {
                    nth as int
                } else {
                    0
                }],
                at,
            )
        }),
{
    reveal(pred);
}

/// A box that is answered.
#[verifier::spinoff_prover]
pub proof fn lemma_box(w: World, ask: Opaque, at: Scope)
    ensures
        match each(ask.args.len(), nth_argument(w, ask.args, at)) {
            Err(stop) => term(w, Term::Opaque(ask), at) == Err::<Value, Stop>(stop),
            Ok(args) => (w.env.boxes)(
                Ask { call: ask, args, inputs: Seq::empty(), site: at.site },
            ) matches Reply::Gives(v) ==> term(w, Term::Opaque(ask), at) == Ok::<Value, Stop>(v),
        },
{
    reveal(term);
    reveal(reply);
    lemma_arguments(w, ask.args, at);
}

/// The cases from one on: that one's, or those behind it.
#[verifier::spinoff_prover]
pub proof fn lemma_case(w: World, cases: Seq<(Predicate, Term)>, at: Scope, i: nat)
    ensures
        i >= cases.len() ==> first_case(w, cases, at, i) == Ok::<Option<Value>, Stop>(None),
        i < cases.len() ==> first_case(w, cases, at, i) == match pred(
            w,
            cases[i as int].0,
            at.part(i),
        ) {
            Err(stop) => Err(stop),
            Ok(Truth::True) => match term(w, cases[i as int].1, at.part(i)) {
                Err(stop) => Err(stop),
                Ok(v) => Ok(Some(v)),
            },
            Ok(_) => first_case(w, cases, at, i + 1),
        },
{
    reveal(first_case);
}

/// What a predicate of parts, of one, or of none, says, over what these give.
pub open spec fn spelled_pred(w: World, p: Predicate, at: Scope) -> Fate<Truth> {
    match p {
        Predicate::All(of) => match each(of.len(), nth_pred(w, of, at)) {
            Ok(said) => Ok(all(said)),
            Err(stop) => Err(stop),
        },
        Predicate::Any(of) => match each(of.len(), nth_pred(w, of, at)) {
            Ok(said) => Ok(any(said)),
            Err(stop) => Err(stop),
        },
        Predicate::Not(of) => match pred(w, *of, at) {
            Ok(t) => Ok(not(t)),
            Err(stop) => Err(stop),
        },
        Predicate::Settle(of) => match pred(w, *of, at) {
            Ok(t) => Ok(settle(t)),
            Err(stop) => Err(stop),
        },
        Predicate::Lit(t) => Ok(t),
        Predicate::Present(x, empty_list) => match term(w, x, at) {
            Err(stop) => Err(stop),
            Ok(v) => Ok(
                if v is Missing || (v == Value::List(Seq::empty()) && !taken(w.env, empty_list)) {
                    Truth::False
                } else {
                    Truth::True
                },
            ),
        },
        Predicate::Truth(x) => match term(w, x, at) {
            Err(stop) => Err(stop),
            Ok(v) => Ok(as_truth(one(v))),
        },
        Predicate::Some(x, name, p) => match term(w, x, at.part(0)) {
            Err(stop) => Err(stop),
            Ok(v) => match over_elements(Ok(v), name, saying(w, *p), at) {
                Err(stop) => Err(stop),
                Ok(None) => Ok(Truth::Unknown),
                Ok(Some(said)) => Ok(any(said)),
            },
        },
        Predicate::Every(x, name, p) => match term(w, x, at.part(0)) {
            Err(stop) => Err(stop),
            Ok(v) => match over_elements(Ok(v), name, saying(w, *p), at) {
                Err(stop) => Err(stop),
                Ok(None) => Ok(Truth::Unknown),
                Ok(Some(said)) => Ok(all(said)),
            },
        },
        Predicate::Test(p) => match both(
            term(w, p.test, at.part(0)),
            each(p.values.len(), nth_term(w, p.values, at.part(1))),
        ) {
            Err(stop) => Err(stop),
            Ok((v, values)) => Ok(test(w.env, w.module.tokenizers, p, v, values)),
        },
        Predicate::Open(_) => pred(w, p, at),
    }
}

/// A predicate, but for an open one.
#[verifier::spinoff_prover]
pub proof fn lemma_pred(w: World, p: Predicate, at: Scope)
    ensures
        pred(w, p, at) == spelled_pred(w, p, at),
{
    match p {
        Predicate::All(of) | Predicate::Any(of) => {
            reveal(pred);
            lemma_preds(w, of, at);
        },
        Predicate::Some(x, name, p) => {
            reveal(over_elements);
            lemma_some(w, x, name, p, at);
        },
        Predicate::Every(x, name, p) => {
            reveal(over_elements);
            lemma_every(w, x, name, p, at);
        },
        Predicate::Test(p) => lemma_test(w, p, at),
        Predicate::Open(_) => {},
        _ => {
            reveal(pred);
        },
    }
}

/// A test.
#[verifier::spinoff_prover]
proof fn lemma_test(w: World, p: Test, at: Scope)
    ensures
        pred(w, Predicate::Test(p), at) == match both(
            term(w, p.test, at.part(0)),
            each(p.values.len(), nth_term(w, p.values, at.part(1))),
        ) {
            Err(stop) => Err(stop),
            Ok((v, values)) => Ok(test(w.env, w.module.tokenizers, p, v, values)),
        },
{
    reveal(pred);
    lemma_terms(w, p.values, at.part(1));
}

/// `some`.
proof fn lemma_some(w: World, x: Term, name: Text, p: Box<Predicate>, at: Scope)
    ensures
        pred(w, Predicate::Some(x, name, p), at) == match over_elements(
            term(w, x, at.part(0)),
            name,
            saying(w, *p),
            at,
        ) {
            Err(stop) => Err(stop),
            Ok(None) => Ok(Truth::Unknown),
            Ok(Some(said)) => Ok(any(said)),
        },
{
    reveal(term);
    reveal(pred);
    broadcast use elements_said;

}

/// `every`.
proof fn lemma_every(w: World, x: Term, name: Text, p: Box<Predicate>, at: Scope)
    ensures
        pred(w, Predicate::Every(x, name, p), at) == match over_elements(
            term(w, x, at.part(0)),
            name,
            saying(w, *p),
            at,
        ) {
            Err(stop) => Err(stop),
            Ok(None) => Ok(Truth::Unknown),
            Ok(Some(said)) => Ok(all(said)),
        },
{
    reveal(term);
    reveal(pred);
    broadcast use elements_said;

}

/// The elements of a list are asked the same.
broadcast proof fn elements_said(v: Fate<Value>, name: Text, p: Says, q: Says, at: Scope)
    requires
        forall|x: Scope| #[trigger] p(x) == q(x),
    ensures
        #[trigger] over_elements(v, name, p, at) == #[trigger] over_elements(v, name, q, at),
{
    assert(p =~= q);
}

} // verus!
