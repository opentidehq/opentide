//! What a `summarize` makes of an aggregate's column after the group: a module's aggregate of no
//! value is null, or a word that says so, where KQL's is a value of its own (#5243).
//!
//! Verus: every function here is proved.

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::test;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth as Said;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, lemma_one_is_settled, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Boxed, Constant, Op, Predicate, Term, Why};
use crate::kql::calls::or_else;
#[cfg(verus_keep_ghost)]
use crate::kql::grouped::Rest;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::values::anything;
#[cfg(verus_keep_ghost)]
use crate::made::{cases_say, dressed, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::{
    lemma_choose_worth_any, lemma_constant_worth_any, lemma_dressed_worth, lemma_usual_test_may_be,
    lemma_wider_worth_any, usual_test,
};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{
    chooses, chosen, comes, compared, drawn, in_order, just, tried, worth_any,
};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_each, value_in};
use crate::words::Truth;

verus! {

/// The value of a constant, where there is one.
pub(in crate::kql) open spec fn rest_said(rest: Option<Constant>) -> Option<Value> {
    match rest {
        Some(rest) => value_in(rest),
        None => None,
    }
}

/// Whether a column has a value at a place.
pub(in crate::kql) open spec fn has_there(w: World, at: Scope, name: Text, v: Value) -> bool {
    one(column(Value::Map(at.row), name)) == v
}

/// Whether a term gives what is made of a column.
pub(in crate::kql) open spec fn finishes(r: Term, name: Text, rest: Rest) -> bool {
    forall|w: World, at: Scope, v: Value| #[trigger]
        has_there(w, at, name, v) && rest.takes(v) ==> worth_any(w, r, at, just(rest.made(v)))
}

/// Where it is and how it was written changes nothing of it.
pub(in crate::kql) proof fn lemma_finishes_at(r: Term, from: Term, name: Text, rest: Rest)
    requires
        dressed(r.formal(), from.formal()),
        finishes(from, name, rest),
    ensures
        finishes(r, name, rest),
{
    assert forall|w: World, at: Scope, v: Value| #[trigger]
        has_there(w, at, name, v) && rest.takes(v) implies worth_any(
        w,
        r,
        at,
        just(rest.made(v)),
    ) by {
        lemma_dressed_worth(w, r, from, at, just(rest.made(v)));
    }
}

/// A column by its name comes to what it has there.
proof fn lemma_read(w: World, r: Term, at: Scope, name: Text, v: Value)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> x == means::Term::Field(name, None),
        has_there(w, at, name, v),
    ensures
        worth_any(w, r, at, just(v)),
{
    reveal(comes);
    reveal(opentide_semantics::meaning::term);
}

/// A text that is written comes to itself.
proof fn lemma_text(w: World, r: Term, at: Scope, s: Text)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> x == means::Term::Const(Value::Str(s)),
    ensures
        worth_any(w, r, at, just(Value::Str(s))),
{
    reveal(comes);
    reveal(opentide_semantics::meaning::term);
}

/// The test for a text, of a value that is no list.
proof fn lemma_is_word(e: Env, own: Map<Text, Text>, v: Value, s: Text)
    requires
        !(v is List),
        one(v) == v,
    ensures
        (test(
            e,
            own,
            usual_test(means::Op::Eq, Case::Exact, Said::False),
            v,
            seq![Value::Str(s)],
        ) is True) == (v == Value::Str(s)),
{
    reveal(opentide_semantics::test::test);
    let word = Value::Str(s);
    let p = usual_test(means::Op::Eq, Case::Exact, Said::False);
    opentide_semantics::test::lemma_compared_plain(
        seq![word],
        opentide_semantics::env::taken(e, p.elements),
    );
    lemma_is_word_alone(e, own, v, s);
    let each = seq![word].map_values(|x: Value| opentide_semantics::test::compare(e, own, p, v, x));
    assert(each =~= seq![opentide_semantics::test::compare(e, own, p, v, word)]);
    assert(each[0] == opentide_semantics::test::compare(e, own, p, v, word));
}

/// The same of the one comparison that it makes.
proof fn lemma_is_word_alone(e: Env, own: Map<Text, Text>, v: Value, s: Text)
    requires
        !(v is List),
        one(v) == v,
    ensures
        (opentide_semantics::test::compare(
            e,
            own,
            usual_test(means::Op::Eq, Case::Exact, Said::False),
            v,
            Value::Str(s),
        ) is True) == (v == Value::Str(s)),
{
    hide(opentide_semantics::text::read_number);
    reveal(opentide_semantics::test::compare);
}

/// The choice between a column and what stands for the word.
proof fn lemma_word_or(
    w: World,
    at: Scope,
    name: Text,
    v: Value,
    rest: Option<Value>,
    a: Term,
    b: Term,
    c: Term,
    p: Predicate,
    cases: Seq<(Predicate, Term)>,
    r: Term,
)
    requires
        has_there(w, at, name, v),
        Rest::Word(rest).takes(v),
        worth_any(w, a, at, just(v)),
        worth_any(w, b, at, just(Value::Str("nothing"@))),
        rest matches Some(z) ==> worth_any(w, c, at, just(z)),
        crate::made::compares(
            p.formal(),
            a.formal(),
            Op::Eq(None),
            crate::made::each(seq![b]),
            Said::False.formal(),
        ),
        cases == seq![(p, c)],
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, o) && cases_say(
                cases,
                ps,
            ) && (o matches Some(y) && says_term(a.formal(), *y))),
    ensures
        worth_any(w, r, at, just(Rest::Word(rest).made(v))),
{
    let s = Value::Str("nothing"@);
    let b_may = seq![just(s)];
    let shape = usual_test(means::Op::Eq, Case::Exact, Said::False);
    let when = tried(w.env, w.module.tokenizers, shape, just(v), b_may);
    lemma_one_is_settled(column(Value::Map(at.row), name));
    assert forall|i: int| 0 <= i < 1 implies worth_any(w, #[trigger] seq![b][i], at, b_may[i]) by {}
    lemma_usual_test_may_be(
        w,
        p,
        a,
        Op::Eq(None),
        seq![b],
        Said::False,
        means::Op::Eq,
        Case::Exact,
        at,
        just(v),
        b_may,
    );
    assert forall|t: Fate<Said>| #[trigger] when(t) implies (t matches Ok(t) && (t is True) == (v
        == s)) by {
        let (f, fates) = choose|f: Fate<Value>, fates: Seq<Fate<Value>>|
            #![trigger just(v)(f), drawn(b_may, fates)]
            just(v)(f) && drawn(b_may, fates) && t == compared(
                w.env,
                w.module.tokenizers,
                shape,
                f,
                in_order(fates),
            );
        assert(b_may[0](fates[0]));
        lemma_each(fates.len(), |i: int| fates[i]);
        assert(in_order(fates)->Ok_0 =~= seq![s]);
        lemma_is_word(w.env, w.module.tokenizers, v, "nothing"@);
    }
    let then = match rest {
        Some(z) => just(z),
        None => anything(),
    };
    if rest is None {
        reveal(comes);
    }
    let may = seq![(when, then)];
    lemma_choose_worth_any(w, r, cases, Some(a), at, may, Some(just(v)));
    let out = just(Rest::Word(rest).made(v));
    assert forall|f: Fate<Value>| #[trigger] chosen(may, Some(just(v)))(f) implies out(f) by {
        reveal_with_fuel(chooses, 2);
        assert(may.drop_first() =~= Seq::empty());
    }
    lemma_wider_worth_any(w, r, at, chosen(may, Some(just(v))), out);
}

} // verus!

/// A column with a value where it is null.
#[verus_spec(r =>
    requires
        value_in(rest) is Some,
    ensures
        finishes(r, name@, Rest::Null(value_in(rest)->0)),
)]
pub(in crate::kql) fn unless_null(name: &str, rest: Constant) -> Term {
    proof_decl! { let ghost z = value_in(rest)->0; }
    let read = Term::field(name, None);
    proof_decl! { let ghost said = rest; }
    let of = Term::constant(rest);
    proof_decl! { let ghost (a, b) = (read, of); }
    let r = or_else(read, of);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] has_there(w, at, name@, v)
            implies worth_any(w, r, at, just(Rest::Null(z).made(v))) by {
            lemma_read(w, a, at, name@, v);
            lemma_constant_worth_any(w, said, b, at);
            assert(worth_any(w, a, at, just(v)) && worth_any(w, b, at, just(z)));
        }
    }
    r
}

/// A column with a value where it is the word that says that there was none; with none given,
/// a box that says so.
#[verus_spec(r =>
    requires
        rest matches Some(rest) ==> value_in(rest) is Some,
    ensures
        finishes(r, name@, Rest::Word(rest_said(rest))),
)]
pub(in crate::kql) fn unless_nothing(name: &str, rest: Option<Constant>) -> Term {
    proof_decl! {
        let ghost (said, z) = (rest, rest_said(rest));
    }
    let read = Term::field(name, None);
    let word = Term::text("nothing");
    proof_decl! { let ghost (a, b) = (read, word); }
    let words = vec![word];
    proof! { assert(words@ =~= seq![b]); }
    let none = Predicate::test(read.again(), Op::Eq(None), words, Truth::False);
    let of = match rest {
        Some(rest) => Term::constant(rest),
        None => Term::boxed(Boxed::new("the mean of no value", Why::Unsupported, vec![])),
    };
    proof_decl! { let ghost (p, c) = (none, of); }
    let cases = vec![(none, of)];
    proof_decl! { let ghost all = cases@; }
    let r = Term::choose(cases, Some(read));
    proof! {
        assert(all =~= seq![(p, c)]);
        assert forall|w: World, at: Scope, v: Value| #[trigger] has_there(w, at, name@, v)
            && Rest::Word(z).takes(v) implies worth_any(w, r, at, just(Rest::Word(z).made(v))) by {
            lemma_read(w, a, at, name@, v);
            lemma_text(w, b, at, "nothing"@);
            if let Some(rest) = said {
                lemma_constant_worth_any(w, rest, c, at);
            }
            lemma_word_or(w, at, name@, v, z, a, b, c, p, all, r);
        }
    }
    r
}
