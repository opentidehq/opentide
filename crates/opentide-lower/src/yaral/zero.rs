//! The filter of a zero value of `match` on one row.
//!
//! What is proved ([`lemma_zero_filter`]): the filter that `plans::match_tests` writes for a
//! placeholder is true on a row exactly where what the placeholder's column has there is no zero
//! value, as the pages' meaning has it (`data::is_zero`), for a field whose type is a text, a whole
//! number, a double, a boolean or an enum. A missing value is a zero value to both. An enum's zero
//! value is its first one where that says that it is unspecified; the list of an entity's type
//! starts with `ASSET`, which is no zero value, and there the filter leaves out a missing one alone.
//!
//! Also the steps to it from what `zero_filters` put on the inputs (`plans::zeros_put`): each
//! filter behind those that an input had is a placeholder's ([`lemma_filter_is_zeros`]), a
//! placeholder with a zero value to compare with has one ([`lemma_zeros_filtered`]), and it is true
//! just where the row's value is no zero value ([`lemma_put_zero_true`]). It reads the column of
//! that placeholder and of no other ([`zero_name`]), so each names its own
//! ([`lemma_filter_names`]) and each such placeholder is named ([`lemma_zero_is_named`]).
//!
//! That the placeholder's zero value is the one of the type that the meaning gives it, which
//! `zero_is` asks for, is proved in `yaral::zeroed`, where the query and its events are as
//! `zeroed::zeros_plain` and `zeroed::zeros_typed` say. It is not said of a whole message, for
//! which the lowering writes no filter, nor of a field that the catalogue has no type of.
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
use opentide_semantics::value::{
    Text, Value, column, key, lemma_one_is_settled, one, scaled, two_to,
};
use opentide_yaral::reading::{Query, Sign};
use vstd::prelude::*;

use super::Lowering;
use super::carried::lemma_field_gives;
use super::compare::{lemma_one_compared, single};
use super::fields::Zero;
use super::linked::agree;
use super::meaning::asked::Typing;
use super::meaning::equal;
use super::meaning::stages::data::is_zero;
use super::own::{zero_is, zero_value};
use super::plans::{
    has_zero_filter, is_by_engine, is_filter_of, is_other_than, is_zero_filter, put_on, zeros_kept,
    zeros_put,
};
use super::query::Events;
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

/// Two values of one type that are one key are the same, unless the type is a double: 0.0 and
/// -0.0 are one key. Of no type does a value hold others.
pub(super) proof fn lemma_agree_same(a: Value, b: Value, of: Typing)
    requires
        agree(a, b),
        is_typed(a, of),
        is_typed(b, of),
        !(of is Real),
        !(a is Missing),
        !(b is Missing),
    ensures
        a == b,
{
    lemma_two_to(1074);
    let unit = two_to(1074) as int;
    if a is Int && b is Int {
        let (m, n) = (a->Int_0 as int, b->Int_0 as int);
        assert(m * unit == n * unit ==> m == n) by (nonlinear_arith)
            requires
                unit > 0,
        ;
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

/// Each filter that `zero_filters` put on an input, behind those that the input had, is that of a
/// placeholder of `match`, and it stands on that input.
pub(super) proof fn lemma_filter_is_zeros(
    l: Lowering,
    query: Query,
    was: Events,
    is: Events,
    k: int,
    g: int,
)
    requires
        zeros_put(l, query, was, is),
        0 <= k < was.filters@.len() <= usize::MAX,
        was.filters@[k]@.len() <= g < is.filters@[k]@.len(),
    ensures
        exists|name: Text, filter: (Vec<usize>, Predicate)|
            #![trigger is_zero_filter(l, name, filter)]
            l.keys.has(name) && is_zero_filter(l, name, filter) && filter.0@.contains(k as usize)
                && is.filters@[k]@[g].formal() == filter.1.formal(),
{
    let (keys, by, tests) = choose|
        keys: Seq<String>,
        by: Seq<int>,
        tests: Seq<(Vec<usize>, Predicate)>,
    | #[trigger]
        super::plans::zero_filters_of(l, query, keys, by, tests) && put_on(
            was,
            is,
            tests,
            tests.len() as int,
        );
    let said = is.filters@[k]@[g];
    assert(super::plans::is_put(tests, tests.len() as int, k, said));
    let j = choose|j: int|
        0 <= j < tests.len() && (#[trigger] tests[j]).0@.contains(k as usize) && said.formal()
            == tests[j].1.formal();
    assert(0 <= by[j] < keys.len());
    let name = keys[by[j]]@;
    assert(l.keys.has(name));
    assert(is_zero_filter(l, name, tests[j]));
}

/// A placeholder of `match` that has a zero value to compare with has its filter on one of the
/// inputs that give it, where zero values are left out.
pub(super) proof fn lemma_zeros_filtered(
    l: Lowering,
    query: Query,
    was: Events,
    is: Events,
    name: Text,
)
    requires
        zeros_put(l, query, was, is),
        query.matched@.len() > 0,
        !l.search,
        !zeros_kept(query),
        l.keys.has(name),
        has_zero_filter(l, name),
        l.placeholders.at(name)->Some_0.inputs@.len() > 0,
        forall|k: usize| #[trigger]
            l.placeholders.at(name)->Some_0.inputs@.contains(k) ==> k < was.filters@.len(),
    ensures
        exists|k: usize, g: int, filter: (Vec<usize>, Predicate)|
            #![trigger is.filters@[k as int]@[g], is_zero_filter(l, name, filter)]
            l.placeholders.at(name)->Some_0.inputs@.contains(k) && was.filters@[k as int]@.len()
                <= g < is.filters@[k as int]@.len() && is_zero_filter(l, name, filter)
                && is.filters@[k as int]@[g].formal() == filter.1.formal(),
{
    let (keys, by, tests) = choose|
        keys: Seq<String>,
        by: Seq<int>,
        tests: Seq<(Vec<usize>, Predicate)>,
    | #[trigger]
        super::plans::zero_filters_of(l, query, keys, by, tests) && put_on(
            was,
            is,
            tests,
            tests.len() as int,
        );
    let n = choose|n: int| 0 <= n < keys.len() && (#[trigger] keys[n])@ == name;
    assert(has_zero_filter(l, keys[n]@));
    assert(by.contains(n));
    let j = choose|j: int| 0 <= j < by.len() && by[j] == n;
    assert(is_zero_filter(l, keys[by[j]]@, tests[j]));
    let filter = tests[j];
    let k = filter.0@[0];
    assert(filter.0@.contains(k));
    assert(tests[j].0@.contains((k as int) as usize));
    assert(super::plans::has_filter(
        is.filters@[k as int]@,
        was.filters@[k as int]@.len() as int,
        filter.1,
    ));
    let g = choose|g: int|
        was.filters@[k as int]@.len() <= g < is.filters@[k as int]@.len() && (
        #[trigger] is.filters@[k as int]@[g]).formal() == filter.1.formal();
}

/// So a filter that `zero_filters` put for a placeholder is true on a
/// row just where what the row has there is no zero value of the type of its zero value.
pub(super) proof fn lemma_put_zero_true(
    l: Lowering,
    name: Text,
    of: Typing,
    filter: (Vec<usize>, Predicate),
    said: Predicate,
    w: World,
    at: Scope,
    v: Value,
)
    requires
        is_zero_filter(l, name, filter),
        said.formal() == filter.1.formal(),
        l.profile.says().language == "yaral"@,
        ({
            let zero = l.placeholders.at(name)->Some_0.zero->Some_0;
            zero_is(zero, of) && !(zero is Message) && !(zero is Open)
        }),
        is_typed(v, of),
        v == one(column(Value::Map(at.row), "$ph."@ + name)),
    ensures
        true_when(w, said, at, !is_zero(v, of)),
{
    let zero = l.placeholders.at(name)->Some_0.zero->Some_0;
    let (bare, term, unmarked) = choose|bare: Term, term: Term, unmarked: Predicate|
        #![trigger is_filter_of(l, name, zero, bare, term, unmarked, filter.1)]
        is_filter_of(l, name, zero, bare, term, unmarked, filter.1);
    lemma_field_gives(w, term, "$ph."@ + name, at);
    lemma_zero_filter(l, name, zero, of, bare, term, unmarked, filter.1, w, at, v);
}

/// The field that a test of a zero value reads: that of `present`, or of the test itself.
pub(super) closed spec fn tested_field(j: formal::Json) -> Option<formal::Json> {
    match get(j, "present"@) {
        Some(of) => get(of, "field"@),
        None => match get(j, "test"@) {
            Some(of) => get(of, "field"@),
            None => None,
        },
    }
}

/// Whether a test of a zero value reads the column of a placeholder.
pub(super) closed spec fn names_column(said: Predicate, name: Text) -> bool {
    tested_field(said.formal()) == Some(formal::Json::Str("$ph."@ + name))
}

/// The placeholder whose column a filter of a zero value reads.
pub(super) open spec fn zero_name(said: Predicate) -> Text {
    choose|name: Text| #[trigger] names_column(said, name)
}

/// The column that a test that a column has a value reads.
#[verifier::spinoff_prover]
proof fn lemma_there_named(
    l: Lowering,
    name: Text,
    zero: Zero,
    bare: Term,
    column: Term,
    unmarked: Predicate,
    test: Predicate,
)
    requires
        is_filter_of(l, name, zero, bare, column, unmarked, test),
        zero is EnumOpen,
    ensures
        get(test.formal(), "present"@) == Some(column.formal()),
{
    letters!["present" "at" "via" "written"];
    crate::made::lemma_one("present"@, column.formal());
    assert(get(test.formal(), "present"@) == get(unmarked.formal(), "present"@));
}

/// The column that a comparison with a zero value reads.
#[verifier::spinoff_prover]
proof fn lemma_other_named(
    l: Lowering,
    name: Text,
    zero: Zero,
    bare: Term,
    column: Term,
    unmarked: Predicate,
    test: Predicate,
)
    requires
        is_filter_of(l, name, zero, bare, column, unmarked, test),
        !(zero is EnumOpen),
    ensures
        get(test.formal(), "present"@) is None,
        get(test.formal(), "test"@) == Some(column.formal()),
{
    letters!["present" "test" "op" "values" "missing" "at" "via" "written" "from" "negated"];
    let marked = choose|marked: Predicate| #[trigger] is_by_engine(unmarked, marked, test);
    let compared = choose|compared: Predicate| #[trigger]
        is_other_than(l, zero, column, compared, unmarked);
    let (j, m, u, c) = (test.formal(), marked.formal(), unmarked.formal(), compared.formal());
    assert(get(c, "present"@) is None && get(c, "test"@) == Some(column.formal()) && c is Object)
        by {
        reveal_with_fuel(opentide_semantics::canonical::member, 8);
    }
    assert(get(u, "present"@) == get(c, "present"@) && get(u, "test"@) == get(c, "test"@));
    assert(get(m, "present"@) == get(u, "present"@) && get(m, "test"@) == get(u, "test"@));
    assert(get(j, "present"@) == get(m, "present"@) && get(j, "test"@) == get(m, "test"@));
}

/// So a filter that `zero_filters` put for a placeholder names that one and no other.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_zero_named(
    l: Lowering,
    name: Text,
    filter: (Vec<usize>, Predicate),
    said: Predicate,
)
    requires
        is_zero_filter(l, name, filter),
        said.formal() == filter.1.formal(),
    ensures
        zero_name(said) == name,
{
    letters!["field" "at" "via" "written"];
    let zero = l.placeholders.at(name)->Some_0.zero->Some_0;
    let (bare, column, unmarked) = choose|bare: Term, column: Term, unmarked: Predicate| #[trigger]
        is_filter_of(l, name, zero, bare, column, unmarked, filter.1);
    assert(get(column.formal(), "field"@) == get(bare.formal(), "field"@));
    if zero is EnumOpen {
        lemma_there_named(l, name, zero, bare, column, unmarked, filter.1);
    } else {
        lemma_other_named(l, name, zero, bare, column, unmarked, filter.1);
    }
    assert(names_column(said, name));
    let other = zero_name(said);
    assert(names_column(said, other));
    let (a, b) = ("$ph."@ + name, "$ph."@ + other);
    assert(a == b);
    assert(name =~= a.subrange("$ph."@.len() as int, a.len() as int));
    assert(other =~= b.subrange("$ph."@.len() as int, b.len() as int));
}

/// So each filter behind those that an input had names its placeholder, which is one of `match`
/// whose filter it is.
pub(super) proof fn lemma_filter_names(
    l: Lowering,
    query: Query,
    was: Events,
    is: Events,
    k: int,
    g: int,
)
    requires
        zeros_put(l, query, was, is),
        0 <= k < was.filters@.len() <= usize::MAX,
        was.filters@[k]@.len() <= g < is.filters@[k]@.len(),
    ensures
        l.keys.has(zero_name(is.filters@[k]@[g])),
        has_zero_filter(l, zero_name(is.filters@[k]@[g])),
        l.placeholders.at(zero_name(is.filters@[k]@[g]))->Some_0.inputs@.contains(k as usize),
{
    lemma_filter_is_zeros(l, query, was, is, k, g);
    let said = is.filters@[k]@[g];
    let (name, filter) = choose|name: Text, filter: (Vec<usize>, Predicate)|
        #![trigger is_zero_filter(l, name, filter)]
        l.keys.has(name) && is_zero_filter(l, name, filter) && filter.0@.contains(k as usize)
            && said.formal() == filter.1.formal();
    lemma_zero_named(l, name, filter, said);
}

/// And each placeholder that has a zero value to compare with is named by one of them.
pub(super) proof fn lemma_zero_is_named(
    l: Lowering,
    query: Query,
    was: Events,
    is: Events,
    name: Text,
)
    requires
        zeros_put(l, query, was, is),
        query.matched@.len() > 0,
        !l.search,
        !zeros_kept(query),
        l.keys.has(name),
        has_zero_filter(l, name),
        l.placeholders.at(name)->Some_0.inputs@.len() > 0,
        forall|k: usize| #[trigger]
            l.placeholders.at(name)->Some_0.inputs@.contains(k) ==> k < was.filters@.len(),
    ensures
        exists|k: int, g: int|
            #![trigger is.filters@[k]@[g]]
            0 <= k < was.filters@.len() && was.filters@[k]@.len() <= g < is.filters@[k]@.len()
                && zero_name(is.filters@[k]@[g]) == name,
{
    lemma_zeros_filtered(l, query, was, is, name);
    let (k, g, filter) = choose|k: usize, g: int, filter: (Vec<usize>, Predicate)|
        #![trigger is.filters@[k as int]@[g], is_zero_filter(l, name, filter)]
        l.placeholders.at(name)->Some_0.inputs@.contains(k) && was.filters@[k as int]@.len() <= g
            < is.filters@[k as int]@.len() && is_zero_filter(l, name, filter)
            && is.filters@[k as int]@[g].formal() == filter.1.formal();
    lemma_zero_named(l, name, filter, is.filters@[k as int]@[g]);
    assert(zero_name(is.filters@[k as int]@[g]) == name);
}

/// Two values that are one key, neither a list, are zero values of a type or not alike.
pub(super) proof fn lemma_agree_zero(a: Value, b: Value, of: Typing)
    requires
        agree(a, b),
        !(a is List),
        !(b is List),
    ensures
        is_zero(a, of) == is_zero(b, of),
{
    lemma_two_to(1074);
    let unit = two_to(1074) as int;
    assert forall|n: int| (#[trigger] (n * unit) == 0 <==> n == 0) by {
        assert(n * unit == 0 <==> n == 0) by (nonlinear_arith)
            requires
                unit > 0,
        ;
    }
    assert(0int * unit == 0) by (nonlinear_arith);
    lemma_scaled_zero(0);
    if let Value::Real(bits) = a {
        lemma_scaled_zero(bits);
    }
    if let Value::Real(bits) = b {
        lemma_scaled_zero(bits);
    }
    reveal_with_fuel(opentide_semantics::value::key, 2);
}

} // verus!
