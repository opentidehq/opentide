//! The filter of a zero value of `match` on one row.
//!
//! What is proved ([`lemma_zero_filter`]): the filter that `plans::match_tests` writes for a
//! placeholder is true on a row exactly where what the placeholder's column has there is no zero
//! value, as the pages' meaning has it (`data::is_zero`), for a field whose type is a text, a whole
//! number, a double, a boolean or an enum. A missing value is a zero value to both. An enum's zero
//! value is its first one where that says that it is unspecified; the list of an entity's type
//! starts with `ASSET`, which is no zero value, and there the filter leaves out a missing one alone.
//!
//! What is not proved: that the placeholder's zero value is the one of the type that the meaning
//! gives it, which `zero_is` asks for. `variables::zeros_from` says that `kinds_of` takes it from
//! a field assigned to the placeholder; the meaning takes the type of one line. Nor is it said of a
//! whole message, for which the lowering writes no filter, and of a field that the catalogue has no
//! type of.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Env, Scope, Stop, each as each_of, taken};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, pred};
use opentide_semantics::module as means;
use opentide_semantics::spelled::{lemma_pred, nth_term};
use opentide_semantics::test::{compare, compared_with, lemma_compared_alone, test};
use opentide_semantics::text::fold;
use opentide_semantics::truth::any;
use opentide_semantics::value::{Text, Value, lemma_one_is_settled, one, scaled, two_to};
use opentide_yaral::reading::Sign;
use vstd::prelude::*;

use super::Lowering;
use super::compare::{lemma_one_compared, single};
use super::fields::Zero;
use super::meaning::asked::Typing;
use super::meaning::equal;
use super::meaning::stages::data::is_zero;
use super::own::{zero_is, zero_value};
use super::plans::{is_by_engine, is_filter_of, is_other_than};
use crate::form::{Chosen as _, Value as _};
use crate::form::{Op, Predicate, Term};

use crate::made::{
    Reads as _, dressed, each, lemma_dressed_term, lemma_plain_options, lemma_present_in,
    lemma_test, put_later, says,
};
use crate::tested::lemma_yes;
use crate::told::{alike, gives, lemma_each, tells, true_when, worth};
use crate::words::{Case, Elements, Quantor, Truth};

/// The names of a test's options, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Whether a value is one that the schema's type says, or none: that an event has it so is of the
/// world. An enum has one of its names, so never an empty text.
pub(super) open spec fn is_typed(v: Value, of: Typing) -> bool {
    v is Missing || match of {
        Typing::Text => v is Str,
        Typing::Int => v is Int,
        Typing::Real => v is Real,
        Typing::Bool => v is Bool,
        Typing::Enum(names) => v is Str && v->Str_0.len() > 0,
        _ => false,
    }
}

/// A power of 2 is above 0.
proof fn lemma_two_to(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_two_to((n - 1) as nat);
    }
}

/// A double is 0 just where its bits are those of 0 or of -0.
proof fn lemma_scaled_zero(bits: u64)
    ensures
        scaled(bits) == 0 <==> bits == 0 || bits == 0x8000_0000_0000_0000u64,
{
    assert(two_to(52) == 0x10_0000_0000_0000 && two_to(63) == 0x8000_0000_0000_0000) by (compute);
    let power = bits as nat / 0x10_0000_0000_0000 % 2048;
    let digits = bits as nat % 0x10_0000_0000_0000;
    if power > 0 {
        lemma_two_to((power - 1) as nat);
        let (a, b) = ((two_to(52) + digits) as int, two_to((power - 1) as nat) as int);
        assert(a * b > 0) by (nonlinear_arith)
            requires
                a > 0,
                b > 0,
        ;
    }
}

/// A value of a type is its zero value just where the two are one key.
proof fn lemma_zero_key(w: World, v: Value, zero: Zero, of: Typing)
    requires
        is_typed(v, of),
        zero_is(zero, of),
        !(v is Missing),
        !(zero is EnumOpen),
    ensures
        equal(v, zero_value(w, zero), Case::Exact) == is_zero(v, of),
        single(v),
        single(zero_value(w, zero)),
        one(v) == v,
        one(zero_value(w, zero)) == zero_value(w, zero),
        !(zero_value(w, zero) is Missing),
{
    reveal(fold);
    assert forall|t: Text| #[trigger] fold(Case::Exact, t) == t by {}
    match v {
        Value::Str(s) => {
            assert(s =~= Seq::<char>::empty() <==> s.len() == 0);
        },
        Value::Real(bits) => {
            lemma_scaled_zero(bits);
            lemma_scaled_zero(0);
        },
        Value::Int(n) => {
            lemma_two_to(1074);
            let unit = two_to(1074) as int;
            assert(n * unit == 0 <==> n == 0) by (nonlinear_arith)
                requires
                    unit > 0,
            ;
            assert(0int * unit == 0) by (nonlinear_arith);
        },
        _ => {},
    }
}

/// What a negated test of one value with another says, which is false where one is missing.
proof fn lemma_not_the_one(e: Env, own: Map<Text, Text>, t: means::Test, v: Value, u: Value)
    requires
        single(v),
        single(u),
        !(one(u) is Missing),
        t.op is Eq,
        taken(e, t.case) == Case::Exact,
        t.matches == means::Choice::Set(Quantor::Any),
        t.elements == means::Choice::Set(Elements::Any),
        t.negated == means::Choice::Set(true),
        t.missing == means::Choice::Set(Truth::False),
        t.convert is None,
    ensures
        test(e, own, t, v, seq![u]) is True == (!(one(v) is Missing) && !equal(v, u, Case::Exact)),
{
    hide(compare);
    reveal(test);
    let against = compared_with(seq![u], Elements::Any);
    lemma_compared_alone(u);
    assert(against =~= seq![one(u)]);
    let said = compare(e, own, t, one(v), one(u));
    let of = against.map_values(|b: Value| compare(e, own, t, one(v), b));
    assert(of =~= seq![said]);
    assert(of[0] == said);
    assert(any(of) == said) by {
        assert(of.contains(said));
        assert forall|x| of.contains(x) implies x == said by {}
    }
    lemma_one_is_settled(v);
    lemma_one_is_settled(u);
    lemma_one_compared(e, own, t, Case::Exact, Sign::Eq, v, u);
}

/// What the test is read as.
#[verifier::spinoff_prover]
proof fn lemma_read_as(
    first: formal::Json,
    j: formal::Json,
    column: Term,
    value: Term,
    p: means::Predicate,
)
    requires
        crate::made::compares(
            first,
            column.formal(),
            Op::Eq(None),
            each(seq![value]),
            Truth::False.chosen(),
        ),
        get(j, "negated"@) == Some(formal::Json::Bool(true)),
        forall|k: Seq<char>|
            k != "negated"@ && k != "from"@ && k != "at"@ && k != "via"@ && k != "written"@
                ==> #[trigger] get(j, k) == get(first, k),
        says(j, p),
    ensures
        p matches means::Predicate::Test(t) && {
            &&& crate::made::says_term(column.formal(), t.test)
            &&& t.op is Eq
            &&& t.case == means::Choice::Set(Case::Exact)
            &&& t.values.len() == 1
            &&& crate::made::says_term(value.formal(), t.values[0])
            &&& t.matches == means::Choice::Set(Quantor::Any)
            &&& t.elements == means::Choice::Set(Elements::Any)
            &&& t.negated == means::Choice::Set(true)
            &&& t.missing == means::Choice::Set(Truth::False)
            &&& t.convert is None
        },
{
    letters!["match" "as" "elements" "negated" "both_missing" "from" "at" "via" "written"];
    let missing = Truth::False.chosen();
    lemma_plain_options(first, column.formal(), Op::Eq(None), each(seq![value]), missing);
    lemma_test(first, j, column.formal(), Op::Eq(None), each(seq![value]), missing, p);
    Truth::False.lemma_reads();
    Case::Exact.lemma_reads();
    lemma_yes();
    let all = each(seq![value])->List_0;
    assert(all[0] == value.formal());
}

/// The filter of an enum whose list has no zero value is true just where there is a value.
#[verifier::spinoff_prover]
proof fn lemma_there_filter(
    l: Lowering,
    name: Text,
    zero: Zero,
    bare: Term,
    column: Term,
    unmarked: Predicate,
    filter: Predicate,
    w: World,
    at: Scope,
    v: Value,
)
    requires
        is_filter_of(l, name, zero, bare, column, unmarked, filter),
        zero is EnumOpen,
        v is Missing || v is Str,
        worth(w, column, at, v),
    ensures
        true_when(w, filter, at, !(v is Missing)),
{
    letters!["match" "as" "elements" "negated" "both_missing" "from" "at" "via" "written"];
    let j = filter.formal();
    let first = crate::made::one("present"@, column.formal());
    assert(unmarked.formal() == first);
    assert forall|k: Seq<char>| !put_later(k) implies #[trigger] get(j, k) == get(first, k) by {
        assert(get(j, k) == get(unmarked.formal(), k));
    }
    let holds = !(v is Missing);
    assert forall|p: means::Predicate| #[trigger] says(j, p) implies tells(w, p, at, holds) by {
        lemma_present_in(j, column.formal(), p);
        let x = p->Present_0;
        assert(gives(w, x, at, v));
        reveal(tells);
        reveal(gives);
        assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(
            said,
        ) && (said is True <==> holds)) by {
            lemma_pred(w, p, here);
        }
    }
}

/// The filter of a placeholder is true on a row just where what its column has there is no zero
/// value of its type.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_zero_filter(
    l: Lowering,
    name: Text,
    zero: Zero,
    of: Typing,
    bare: Term,
    column: Term,
    unmarked: Predicate,
    filter: Predicate,
    w: World,
    at: Scope,
    v: Value,
)
    requires
        is_filter_of(l, name, zero, bare, column, unmarked, filter),
        l.profile.says().language == "yaral"@,
        zero_is(zero, of),
        is_typed(v, of),
        !(zero is Message) && !(zero is Open),
        worth(w, column, at, v),
    ensures
        true_when(w, filter, at, !is_zero(v, of)),
{
    if zero is EnumOpen {
        lemma_there_filter(l, name, zero, bare, column, unmarked, filter, w, at, v);
        return;
    }
    letters!["negated" "from" "at" "via" "written"];
    let compared = choose|compared: Predicate| #[trigger]
        is_other_than(l, zero, column, compared, unmarked);
    let (value, made) = choose|value: Term, made: Term| #[trigger]
        dressed(value.formal(), made.formal()) && (forall|w: World, s: Scope| #[trigger]
            worth(w, made, s, zero_value(w, zero))) && crate::made::compares(
            compared.formal(),
            column.formal(),
            Op::Eq(None),
            each(seq![value]),
            Truth::False.chosen(),
        ) && crate::made::put_in(
            compared.formal(),
            "negated"@,
            formal::Json::Bool(true),
            unmarked.formal(),
        );
    let marked = choose|marked: Predicate| #[trigger] is_by_engine(unmarked, marked, filter);
    let u = zero_value(w, zero);
    assert(worth(w, made, at, u));
    assert(worth(w, value, at, u)) by {
        assert forall|x: means::Term| #[trigger]
            crate::made::says_term(value.formal(), x) implies gives(w, x, at, u) by {
            lemma_dressed_term(value.formal(), made.formal(), x);
        }
    }
    let j = filter.formal();
    assert(compared.formal() is Object);
    assert forall|k: Seq<char>|
        k != "negated"@ && k != "from"@ && k != "at"@ && k != "via"@ && k
            != "written"@ implies #[trigger] get(j, k) == get(compared.formal(), k) by {
        assert(get(j, k) == get(marked.formal(), k));
        assert(get(marked.formal(), k) == get(unmarked.formal(), k));
        assert(get(unmarked.formal(), k) == get(compared.formal(), k));
    }
    assert(get(j, "negated"@) == get(marked.formal(), "negated"@));
    assert(get(marked.formal(), "negated"@) == get(unmarked.formal(), "negated"@));
    if !(v is Missing) {
        lemma_zero_key(w, v, zero, of);
    }
    let holds = !is_zero(v, of);
    assert forall|p: means::Predicate| #[trigger] says(j, p) implies tells(w, p, at, holds) by {
        lemma_read_as(compared.formal(), j, column, value, p);
        let t = p->Test_0;
        let (e, own) = (w.env, w.module.tokenizers);
        lemma_not_the_one(e, own, t, v, u);
        assert(gives(w, t.test, at, v));
        assert(gives(w, t.values[0], at, u));
        reveal(tells);
        reveal(gives);
        assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(
            said,
        ) && (said is True <==> holds)) by {
            lemma_pred(w, p, here);
            assert(alike(here.part(0), at));
            assert(alike(here.part(1), at));
            let f = nth_term(w, t.values, here.part(1));
            lemma_each(1, f);
            assert(alike(here.part(1).part(0), at));
            assert(f(0) is Ok);
            if let Ok(all) = each_of(1, f) {
                assert(f(0) == Ok::<Value, Stop>(all[0]));
                assert(all =~= seq![u]);
            }
        }
    }
}

} // verus!
