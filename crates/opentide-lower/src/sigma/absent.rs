//! What Sigma says of a field that has nothing: `null` and the empty text.
//!
//! What is proved: each test comes to what `meaning` says, for both of the answers that Sigma
//! leaves to a product.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::as_one;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Asked, Several, Sort, What, absent_or_empty, answer, as_syms, compared, empty_text, is_empty,
    is_there, itself, like, one_says, over_values, tested, undecided,
};
#[cfg(verus_keep_ghost)]
use super::sort::{cased_as, is_shape, lemma_again, lemma_either, lemma_like, written_as};
use super::test::ask;
#[cfg(verus_keep_ghost)]
use super::test::{
    against, beside_each, constant_is, converts, lemma_beside, lemma_none, lemma_plain_against,
    lemma_tested, listed_as, one_of, ways,
};
use super::unknown;
#[cfg(verus_keep_ghost)]
use super::value::Shape;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, case_says, compares, each as each_json, each_says, lemma_plain_options,
    lemma_several, lemma_test, op_says, put_in, says, says_term,
};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{
    as_known, comes_to, lemma_any_only, lemma_not_only, lemma_present_comes, lemma_test_comes,
    may_be, only,
};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
use crate::words::{As, Elements, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, said, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{all, any, not};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Quantor;

/// The names of keys, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// The empty text, as a list of what a field is compared with.
spec fn nothing() -> Seq<What> {
    seq![What::Text(Seq::empty())]
}

/// `""` stands for the empty text.
proof fn lemma_blank(q: Asked, own: Map<Text, Text>)
    ensures
        super::test::stands(
            q,
            own,
            Op::Eq(None),
            Some(As::Str),
            Value::Str(""@),
            What::Text(Seq::empty()),
            like(Case::Exact),
        ),
        listed_as(nothing(), empty_text()),
{
    reveal_strlit("");
    assert(itself(""@) =~= Seq::empty());
    let (v, of) = (Value::Str(""@), What::Text(Seq::empty()));
    assert(as_syms(of) =~= itself(""@));
    assert(written_as(v, of, Shape::Whole));
    assert(cased_as(q, Op::Eq(None), Case::Exact));
    lemma_like(q, own, Op::Eq(None), v, of, Shape::Whole, Case::Exact);
    assert(nothing()[0] == of);
}

/// Whether a test is one with the empty text that is false where nothing is decided.
spec fn asks_empty(p: means::Predicate, of: Term) -> bool {
    &&& p matches means::Predicate::Test(t)
    &&& says_term(of.formal(), t.test)
    &&& t.op is Eq
    &&& t.case == means::Choice::Set(Case::Exact)
    &&& t.values =~= seq![means::Term::Const(Value::Str(""@))]
    &&& t.matches == means::Choice::Set(Quantor::Any)
    &&& t.elements == one_of("lists"@, ways())
    &&& t.negated == means::Choice::Set(false)
    &&& t.missing == means::Choice::Set(Truth::False)
    &&& converts(t, Some(As::Str))
}

/// A test that is made so is one.
proof fn lemma_asks_empty(
    parts: Seq<formal::Json>,
    of: Term,
    value: Term,
    missing: formal::Json,
    lists: Choice<Elements>,
    why: crate::form::Unknown,
    p: means::Predicate,
)
    requires
        parts.len() == 3,
        constant_is(value, Value::Str(""@)),
        missing == Truth::False.formal(),
        why.name() == "sigma:"@ + "lists"@,
        lists.formal() == crate::made::open_json(why, each_json(ways())),
        compares(parts[0], of.formal(), Op::Eq(None), each_json(seq![value]), missing),
        put_in(parts[0], "elements"@, lists.formal(), parts[1]),
        put_in(parts[1], "as"@, As::Str.formal(), parts[2]),
        says(parts[2], p),
    ensures
        asks_empty(p, of),
{
    letters!["match" "as" "elements" "negated" "both_missing" "from" "at" "via" "written" "test" "op" "values" "missing" "case"
        "wildcards" "dialect" "flags" "span" "tokenizer" "part"];
    let op = Op::Eq(None);
    lemma_plain_options(parts[0], of.formal(), op, each_json(seq![value]), missing);
    lemma_test(parts[0], parts[2], of.formal(), op, each_json(seq![value]), missing, p);
    let t = p->Test_0;
    lemma_several(why, ways(), t.elements);
    Truth::False.lemma_reads();
    As::Str.lemma_reads();
    assert(each_json(seq![value])->List_0[0] == value.formal());
    assert(says_term(value.formal(), t.values[0]));
}

/// What it says of a field.
proof fn lemma_sure(q: Asked, own: Map<Text, Text>, t: means::Test, v: Value, values: Seq<Value>)
    requires
        t.matches == means::Choice::Set(Quantor::Any),
        t.elements == one_of("lists"@, ways()),
        t.negated == means::Choice::Set(false),
        t.missing == means::Choice::Set(Truth::False),
        against(q, values).len() > 0,
        forall|i: int|
            0 <= i < against(q, values).len() ==> !((#[trigger] against(q, values)[i]) is Missing),
    ensures
        test(q.env, own, t, v, values) == as_known(
            over_values(q, v, beside_each(q, own, t, values)) is True,
        ),
{
    hide(compare);
    hide(compared_with);
    hide(any);
    hide(all);
    reveal(test);
    let how = ways()[answer(q, "lists"@, 4)];
    assert(taken(q.env, t.elements) == how);
    let says = beside_each(q, own, t, values);
    lemma_none(q, own, t, values);
    super::column::lemma_one_is_one(v);
    if let Value::List(items) = one(v) {
        if items.len() == 0 {
            assert(items =~= Seq::empty());
        }
        let with = compared_with(values, how);
        let matching = |a: Value|
            {
                let each = with.map_values(|b: Value| compare(q.env, own, t, a, b));
                if taken(q.env, t.matches) is Any {
                    any(each)
                } else {
                    all(each)
                }
            };
        assert(items.map_values(matching) =~= items.map_values(says));
    }
}

/// So it comes to whether the field is an empty text.
proof fn lemma_empty_comes(
    q: Asked,
    w: World,
    p: means::Predicate,
    of: Term,
    at: Scope,
    u: Value,
    v: Value,
)
    requires
        w.env == q.env,
        asks_empty(p, of),
        worth(w, of, at, u),
        one(u) == one(v),
    ensures
        comes_to(w, p, at, only(as_known(is_empty(q, v) is True))),
{
    let (t, own, values) = (p->Test_0, w.module.tokenizers, seq![Value::Str(""@)]);
    lemma_plain_gives(w, t.values[0], at, values[0]);
    lemma_test_comes(w, t, at, u, values);
    lemma_plain_against(q, values);
    lemma_sure(q, own, t, u, values);
    lemma_blank(q, own);
    lemma_beside(
        q,
        own,
        t,
        Op::Eq(None),
        Some(As::Str),
        u,
        values,
        nothing(),
        empty_text(),
        like(Case::Exact),
    );
}

} // verus!

/// A test with the empty text that is false where nothing is decided.
#[verus_spec(r =>
    ensures
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> asks_empty(p, of),
)]
fn is_blank(of: Term) -> Predicate {
    let why = unknown("lists");
    let lists = Choice::one_of(
        &why,
        vec![
            Elements::Any,
            Elements::All,
            Elements::Single,
            Elements::Whole,
        ],
    );
    let value = Term::text("");
    let values = vec![value];
    proof_decl! { let ghost values_are = values@; }
    let first = Predicate::test(of, Op::Eq(None), values, Truth::False);
    proof_decl! { let ghost a = first.formal(); }
    let second = first.elements(lists);
    proof_decl! { let ghost b = second.formal(); }
    let r = second.converted(As::Str);
    proof! {
        assert(values_are =~= seq![value]);
        assert(constant_is(value, Value::Str(""@)));
        assert(ways() =~= seq![Elements::Any, Elements::All, Elements::Single, Elements::Whole]);
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies asks_empty(p, of) by {
            lemma_asks_empty(seq![a, b, r.formal()], of, value, Truth::False.formal(), lists, why, p);
        }
    }
    r
}

/// Whether a field is not there.
#[verus_spec(r =>
    ensures
        forall|q: Asked, w: World, at: Scope, v: Value| w.env == q.env && #[trigger] as_one(w, of, at, v) ==> may_be(w, r, at, #[trigger] says_absent(q, v)),
)]
fn is_absent(of: Term) -> Predicate {
    let there = Predicate::present(of);
    let r = Predicate::not(there);
    proof! {
        assert forall|q: Asked, w: World, at: Scope, v: Value| w.env == q.env && #[trigger] as_one(w, of, at, v) implies may_be(w, r, at, #[trigger] says_absent(q, v)) by {
            let u = choose|u: Value| #[trigger] worth(w, of, at, u) && one(u) == one(v) && is_there(u) == is_there(v);
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(w, p, at, says_absent(q, v)) by {
                let inner = *p->Not_0;
                let x = inner->Present_0;
                assert(gives(w, x, at, u));
                lemma_present_comes(w, x, at, u);
                lemma_not_only(w, inner, at, as_known(is_there(u)));
                assert(not(as_known(is_there(u))) == said(!is_there(v)));
            }
        }
    }
    r
}

verus! {

/// That a field is not there.
spec fn says_absent(q: Asked, v: Value) -> crate::told::exact::May {
    only(said(!is_there(v)))
}

} // verus!

/// Whether a field is not there, or is an empty text.
#[verus_spec(r =>
    ensures
        forall|q: Asked, w: World, at: Scope, v: Value| w.env == q.env && #[trigger] as_one(w, of, at, v) ==> may_be(w, r, at, only(#[trigger] absent_or_empty(q, v))),
)]
fn nothing_in(of: Term) -> Predicate {
    let again = of.again();
    let absent = is_absent(again);
    let blank = is_blank(of);
    let parts = vec![absent, blank];
    proof_decl! { let ghost parts_are = parts@; }
    let r = Predicate::some_of(parts);
    proof! {
        assert(parts_are =~= seq![absent, blank]);
        assert forall|q: Asked, w: World, at: Scope, v: Value| w.env == q.env && #[trigger] as_one(w, of, at, v) implies may_be(w, r, at, only(#[trigger] absent_or_empty(q, v))) by {
            lemma_again(w, of, again, at, v);
            let u = choose|u: Value| #[trigger] worth(w, of, at, u) && one(u) == one(v) && is_there(u) == is_there(v);
            let ts = seq![said(!is_there(v)), as_known(is_empty(q, v) is True)];
            assert(may_be(w, absent, at, says_absent(q, v)));
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(w, p, at, only(absent_or_empty(q, v))) by {
                let ps = p->Any_0;
                assert(says(parts_are[0].formal(), ps[0]) && says(parts_are[1].formal(), ps[1]));
                lemma_empty_comes(q, w, ps[1], of, at, u, v);
                lemma_any_only(w, ps, at, ts);
                assert(ts.contains(ts[0]) && ts.contains(ts[1]));
                assert(any(ts) == absent_or_empty(q, v));
            }
        }
    }
    r
}

/// The test of `null`.
#[verus_spec(r =>
    ensures
        forall|q: Asked, w: World, at: Scope, v: Value, set: Several, exact: bool| w.env == q.env && #[trigger] as_one(w, subject, at, v) ==> may_be(w, r, at, only(#[trigger] compared(q, v, set, Sort::Null, exact))),
)]
pub(super) fn null(subject: Term) -> Predicate {
    let again = subject.again();
    let (first, other) = (is_absent(again), nothing_in(subject));
    let why = unknown("null");
    let r = Predicate::open(&why, first, other);
    proof! {
        assert forall|q: Asked, w: World, at: Scope, v: Value, set: Several, exact: bool| w.env == q.env && #[trigger] as_one(w, subject, at, v) implies may_be(w, r, at, only(#[trigger] compared(q, v, set, Sort::Null, exact))) by {
            lemma_again(w, subject, again, at, v);
            assert(may_be(w, first, at, says_absent(q, v)));
            assert(may_be(w, other, at, only(absent_or_empty(q, v))));
            lemma_either(q, w, r, why, "null"@, first, other, at, said(!is_there(v)), absent_or_empty(q, v));
        }
    }
    r
}

/// The test of the empty text.
#[verus_spec(r =>
    ensures
        forall|q: Asked, w: World, at: Scope, v: Value, set: Several, exact: bool| w.env == q.env && #[trigger] as_one(w, subject, at, v) ==> may_be(w, r, at, only(#[trigger] compared(q, v, set, Sort::Empty, exact))),
)]
pub(super) fn empty(subject: Term) -> Predicate {
    let again = subject.again();
    let value = Term::text("");
    let values = vec![value];
    proof_decl! { let ghost values_are = values@; }
    let first = ask(again, Op::Eq(None), values, Some(As::Str), false);
    let other = nothing_in(subject);
    let why = unknown("empty");
    let r = Predicate::open(&why, first, other);
    proof! {
        assert forall|q: Asked, w: World, at: Scope, v: Value, set: Several, exact: bool| w.env == q.env && #[trigger] as_one(w, subject, at, v) implies may_be(w, r, at, only(#[trigger] compared(q, v, set, Sort::Empty, exact))) by {
            lemma_again(w, subject, again, at, v);
            let constants = seq![Value::Str(""@)];
            assert(values_are =~= seq![value]);
            assert(constant_is(value, constants[0]));
            lemma_blank(q, w.module.tokenizers);
            lemma_tested(q, w, first, again, Op::Eq(None), values_are, Some(As::Str), at, v, constants, nothing(), empty_text(), like(Case::Exact));
            assert(may_be(w, other, at, only(absent_or_empty(q, v))));
            lemma_either(q, w, r, why, "empty"@, first, other, at, undecided(q, is_empty(q, v)), absent_or_empty(q, v));
        }
    }
    r
}
