//! What `beside_star` makes of the row's own column: a test that is true of no value,
//! and the choice that it stands in.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Stop, each};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, first_case, pred};
use opentide_semantics::module as means;
use opentide_semantics::spelled::{lemma_choose, lemma_pred, nth_term};
use opentide_semantics::test::{compare, compared_with, test};
use opentide_semantics::truth::{Truth, any};
use opentide_semantics::value::{Value, lemma_one_is_settled, one};
use vstd::prelude::*;

use crate::form::{Op, Predicate, Term, Value as _};
use crate::made::{
    Reads as _, cases_say, compares, each as written_each, lemma_plain_options, lemma_test, put_in,
    says, says_term, terms_say,
};
use crate::told::{alike, gives, lemma_each, tells, true_when, worth};
use crate::words::{Elements, Quantor};

verus! {

/// Whether a test is equality of the whole of a value with no value, which is true
/// where both are none and false otherwise.
pub open spec fn asks_for_none(p: means::Test) -> bool {
    &&& p.op is Eq
    &&& p.elements == means::Choice::Set(Elements::Whole)
    &&& p.matches == means::Choice::Set(Quantor::Any)
    &&& p.negated == means::Choice::Set(false)
    &&& p.missing == means::Choice::Set(Truth::False)
    &&& p.both_missing == means::Choice::Set(Truth::True)
}

/// What is written so is read as such a test.
pub proof fn lemma_written_for_none(
    first: formal::Json,
    middle: formal::Json,
    last: formal::Json,
    of: formal::Json,
    values: formal::Json,
    p: means::Predicate,
)
    requires
        compares(first, of, Op::Eq(None), values, Truth::False.formal()),
        put_in(first, "elements"@, Elements::Whole.formal(), middle),
        put_in(middle, "both_missing"@, Truth::True.formal(), last),
        says(last, p),
    ensures
        p matches means::Predicate::Test(t) && asks_for_none(t) && says_term(of, t.test)
            && terms_say(values, t.values),
{
    reveal_strlit("match");
    reveal_strlit("as");
    reveal_strlit("elements");
    reveal_strlit("negated");
    reveal_strlit("both_missing");
    reveal_strlit("from");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    let (op, missing) = (Op::Eq(None), Truth::False.formal());
    lemma_plain_options(first, of, op, values, missing);
    lemma_test(first, last, of, op, values, missing, p);
    Truth::False.lemma_reads();
    Truth::True.lemma_reads();
    Elements::Whole.lemma_reads();
}

/// Such a test with a value that is none is true where the tested value is none.
pub proof fn lemma_none_tells(w: World, p: means::Test, at: Scope, v: Value)
    requires
        asks_for_none(p),
        gives(w, p.test, at, v),
        p.values.len() == 1,
        gives(w, p.values[0], at, Value::Missing),
    ensures
        tells(w, means::Predicate::Test(p), at, one(v) is Missing),
{
    reveal(tells);
    reveal(gives);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(
        w,
        means::Predicate::Test(p),
        here,
    ) matches Ok(t) && (t is True <==> one(v) is Missing)) by {
        lemma_pred(w, means::Predicate::Test(p), here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        assert(alike(here.part(1).part(0), at));
        let f = nth_term(w, p.values, here.part(1));
        lemma_each(1, f);
        assert(f(0) == Ok::<Value, Stop>(Value::Missing));
        assert(each(1, f) is Ok);
        assert(each(1, f)->Ok_0 =~= seq![Value::Missing]);
        lemma_none_test(w, p, v);
    }
}

/// The same of the test's own value.
proof fn lemma_none_test(w: World, p: means::Test, v: Value)
    requires
        asks_for_none(p),
    ensures
        test(w.env, w.module.tokenizers, p, v, seq![Value::Missing]) is True <==> one(v) is Missing,
{
    reveal(test);
    let values = seq![Value::Missing];
    let t = one(v);
    lemma_one_is_settled(v);
    assert(compared_with(values, Elements::Whole) =~= values);
    assert(compare(w.env, w.module.tokenizers, p, t, Value::Missing) is Unknown);
    let each_of = values.map_values(|b: Value| compare(w.env, w.module.tokenizers, p, t, b));
    assert(each_of =~= seq![Truth::Unknown]);
    assert(each_of[0] == Truth::Unknown);
    assert(!each_of.contains(Truth::True));
    assert(any(each_of) == Truth::Unknown);
    assert(values[0] is Missing);
}

/// A choice of one case, else another term.
pub proof fn lemma_choose_between(
    w: World,
    when: Predicate,
    value: Term,
    otherwise: Term,
    made: Term,
    at: Scope,
    so: bool,
    u: Value,
    v: Value,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(made.formal(), x) ==> (x matches means::Term::Choose(ps, other) && cases_say(
                seq![(when, value)],
                ps,
            ) && (other matches Some(y) && says_term(otherwise.formal(), *y))),
        true_when(w, when, at, so),
        worth(w, value, at, u),
        worth(w, otherwise, at, v),
    ensures
        worth(
            w,
            made,
            at,
            if so {
                u
            } else {
                v
            },
        ),
{
    reveal(tells);
    reveal(gives);
    let answer = if so {
        u
    } else {
        v
    };
    assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(
        w,
        x,
        at,
        answer,
    ) by {
        let ps = x->Choose_0;
        let other = x->Choose_1;
        let cases = seq![(when, value)];
        assert(cases[0] == (when, value));
        assert(tells(w, ps[0].0, at, so));
        assert(gives(w, ps[0].1, at, u));
        assert(gives(w, *other->0, at, v));
        assert forall|here: Scope| #[trigger] alike(here, at) implies (
        opentide_semantics::meaning::term(w, x, here) matches Ok(y) && y == answer) by {
            lemma_choose(w, ps, other, here);
            assert(alike(here.part(0), at));
            assert(alike(here.part(1), at));
            reveal_with_fuel(first_case, 2);
        }
    }
}

} // verus!
