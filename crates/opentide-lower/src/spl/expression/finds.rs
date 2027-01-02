//! `match(x, "a+")`: whether a regular expression is found in a value, or in one of several.
#[cfg(verus_keep_ghost)]
use super::called_said::{
    calls_it, lemma_argument_taken, lemma_call_is, lemma_condition_call, lemma_condition_given,
};
use super::is;
#[cfg(verus_keep_ghost)]
use super::reach::{in_64, lemma_reach_part, lemma_reach_text, told_reach, within_ascii_case};
#[cfg(verus_keep_ghost)]
use super::said::lemma_truth_is;
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_side, side};
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, Val, as_tested, asked, base_test, made_said, told_covered, told_made, told_truth,
    told_val, value_said,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
#[cfg(verus_keep_ghost)]
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::compared::{lemma_asked, lemma_both, lemma_exists_one, lemma_one_text, tested_as};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::On;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::conditions::{matched, one_holds};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::lists::{finds, reads};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::{self, gone, items, text_in};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::operators::holds;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{Ty, call_made, settled};
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Expr, Says};
#[cfg(verus_keep_ghost)]
use crate::spl::table::Table;
#[cfg(verus_keep_ghost)]
use crate::tested::asking;
use crate::texts::behind_flag;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_text_worth, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words::As;
use crate::words::{Case, Dialect, Span};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::same_case::lemma_regex_flag_in;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, conversion, converted, on_texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, regex_matches};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

/// A pattern without a leading `(?i)`, and the letter case that says.
#[verus_spec(r =>
    ensures
        is_case_of(of@, r.0@, r.1),
        r.0@ == bare_of(of@),
)]
pub(in crate::spl) fn pattern(of: &str) -> (&str, Case) {
    match behind_flag(of) {
        Some(rest) => {
            proof! {
                reveal_strlit("(?i)");
                assert(of@ =~= "(?i)"@ + rest@);
            }
            (rest, Case::Simple)
        }
        None => (of, Case::Exact),
    }
}

/// Whether a text matches a regular expression somewhere, as `match` and
/// `regex` ask.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, u: Value| #[trigger] worth(w, of, at, u)
            ==> true_when(w, r, at, one_found(u, regex@)),
)]
pub(in crate::spl) fn matches(of: Term, regex: &str) -> Predicate {
    let (bare, case) = pattern(regex);
    let written = Term::text(bare);
    proof_decl! { let ghost (own, given) = (of, written); }
    let letters = Choice::of(case);
    let op = Op::Regex(letters, Dialect::Pcre, "", Span::Part);
    let r = is(of, op, written);
    proof! {
        reveal_strlit("");
        assert(""@ =~= Seq::<char>::empty());
        lemma_regex_op(op, case);
        lemma_asked(r.formal(), own.formal(), op, given.formal());
        assert forall|w: World, at: Scope, u: Value| #[trigger] worth(w, own, at, u)
            implies true_when(w, r, at, one_found(u, regex@)) by {
            lemma_text_worth(w, given, at, bare@);
            lemma_found_when(w, at, own, given, op, r, u, (bare@, case), regex@);
        }
    }
    r
}

verus! {

/// A pattern without its leading `(?i)`, where it has one.
pub(in crate::spl) open spec fn bare_of(pattern: Text) -> Text {
    if "(?i)"@.is_prefix_of(pattern) {
        pattern.skip(4)
    } else {
        pattern
    }
}

/// Whether a pattern is another and a letter case: a leading `(?i)` is that of the test.
pub(in crate::spl) open spec fn is_case_of(pattern: Text, bare: Text, case: Case) -> bool {
    ||| case == Case::Exact && bare == pattern
    ||| case == Case::Simple && "(?i)"@ + bare == pattern
}

/// What is found by one is found by the other.
proof fn lemma_case_finds(pattern: Text, bare: Text, case: Case, s: Text)
    requires
        is_case_of(pattern, bare, case),
    ensures
        regex_matches(Dialect::Pcre, bare, Seq::empty(), case, Asks::Part, s) == regex_matches(
            Dialect::Pcre,
            pattern,
            Seq::empty(),
            Case::Exact,
            Asks::Part,
            s,
        ),
{
    if case == Case::Simple {
        lemma_regex_flag_in(Dialect::Pcre, bare, Seq::empty(), Asks::Part, s);
    }
}

/// The operator that is asked for.
spec fn asked_op() -> means::Op {
    means::Op::Regex(
        means::Choice::Set(Dialect::Pcre),
        Seq::empty(),
        means::Choice::Set(Span::Part),
    )
}

/// How the module's test asks for it.
spec fn regex_test(case: Case) -> means::Test {
    asking(asked_op(), case, Some(As::Str))
}

/// Whether the pattern is found in the text of a value.
pub(in crate::spl) open spec fn is_found(x: Value, p: Text) -> bool {
    as_text(x) matches Some(s) && finds(p, s)
}

/// Whether it is found in one of the values.
pub(in crate::spl) open spec fn one_found(u: Value, p: Text) -> bool {
    exists|i: int| 0 <= i < listed(one(u)).len() && is_found(#[trigger] listed(one(u))[i], p)
}

/// Two values read as texts, of which the second is one.
proof fn lemma_as_texts(a: Value, p: Text)
    requires
        one(a) == a,
        !(a is Missing),
    ensures
        converted(conversion(asked_op(), Some(As::Str)), a, Value::Str(p)) == match as_text(a) {
            Some(s) => Some((Value::Str(s), Value::Str(p))),
            None => None,
        },
{
    hide(opentide_semantics::text::read_number);
    assert(as_text(Value::Str(p)) == Some(p));
}

/// What the operator says of two texts.
proof fn lemma_on_regex(e: Env, own: Map<Text, Text>, s: Text, bare: Text, case: Case, p: Text)
    requires
        is_case_of(p, bare, case),
    ensures
        (on_texts(e, own, asked_op(), case, s, bare) is True) == finds(p, s),
{
    lemma_case_finds(p, bare, case, s);
    reveal(on_texts);
}

/// The test compares the text of a value by the operator on texts.
#[verifier::spinoff_prover]
proof fn lemma_compared_as_texts(e: Env, own: Map<Text, Text>, x: Value, p: Text, case: Case)
    ensures
        compare(e, own, regex_test(case), x, Value::Str(p)) == match as_text(x) {
            Some(s) => on_texts(e, own, asked_op(), case, s, p),
            None => opentide_semantics::truth::Truth::Unknown,
        },
{
    hide(opentide_semantics::text::read_number);
    hide(opentide_semantics::value::keys);
    hide(opentide_semantics::value::key);
    hide(opentide_semantics::test::in_network);
    hide(opentide_semantics::test::folded);
    hide(converted);
    reveal(compare);
    lemma_one_text(x);
    opentide_semantics::value::lemma_one_is_settled(x);
    let a = one(x);
    assert(one(Value::Str(p)) == Value::Str(p));
    if !(a is Missing) {
        lemma_as_texts(a, p);
    }
}

/// One comparison says so.
proof fn lemma_compare_regex(
    e: Env,
    own: Map<Text, Text>,
    x: Value,
    bare: Text,
    case: Case,
    p: Text,
)
    requires
        is_case_of(p, bare, case),
    ensures
        (compare(e, own, regex_test(case), x, Value::Str(bare)) is True) == is_found(x, p),
{
    hide(compare);
    hide(finds);
    lemma_compared_as_texts(e, own, x, bare, case);
    if let Some(s) = as_text(x) {
        lemma_on_regex(e, own, s, bare, case, p);
    }
}

/// The options of such a test.
proof fn lemma_regex_op(op: Op, case: Case)
    requires
        op matches Op::Regex(c, d, flags, span) && c.formal() == case.formal() && d == Dialect::Pcre
            && flags@ == Seq::<char>::empty() && span == Span::Part,
    ensures
        forall|o: means::Op| #[trigger] crate::made::op_says(op, o) ==> o == asked_op(),
        forall|c: means::Choice<Case>| #[trigger]
            crate::made::case_says(op, c) ==> c == means::Choice::Set(case),
{
    case.lemma_reads();
    Dialect::Pcre.lemma_reads();
    Span::Part.lemma_reads();
}

/// The same question with another name.
proof fn lemma_same_found(u: Value, p: Text, taken: spec_fn(Value) -> bool)
    requires
        forall|x: Value| #[trigger] taken(x) == is_found(x, p),
    ensures
        (exists|i: int| 0 <= i < listed(one(u)).len() && taken(#[trigger] listed(one(u))[i]))
            == one_found(u, p),
{
    let all = listed(one(u));
    if exists|i: int| 0 <= i < all.len() && taken(#[trigger] all[i]) {
        let i = choose|i: int| 0 <= i < all.len() && taken(#[trigger] all[i]);
        assert(is_found(all[i], p));
    }
    if one_found(u, p) {
        let i = choose|i: int| 0 <= i < all.len() && is_found(#[trigger] all[i], p);
        assert(taken(all[i]));
    }
}

/// The test holds where the pattern is found.
#[verifier::spinoff_prover]
proof fn lemma_found_when(
    w: World,
    at: Scope,
    of: Term,
    given: Term,
    op: Op,
    r: Predicate,
    u: Value,
    as_test: (Text, Case),
    p: Text,
)
    requires
        tested_as(r.formal(), base_test(of.formal(), op, given.formal()), Some(As::Str), false),
        forall|o: means::Op| #[trigger] crate::made::op_says(op, o) ==> o == asked_op(),
        forall|c: means::Choice<Case>| #[trigger]
            crate::made::case_says(op, c) ==> c == means::Choice::Set(as_test.1),
        is_case_of(p, as_test.0, as_test.1),
        worth(w, of, at, u),
        worth(w, given, at, Value::Str(as_test.0)),
    ensures
        true_when(w, r, at, one_found(u, p)),
{
    hide(is_found);
    hide(compare);
    hide(regex_test);
    let (e, names) = (w.env, w.module.tokenizers);
    let (bare, case) = as_test;
    let b = Value::Str(bare);
    lemma_both(w, at, r.formal(), of, given, op, asked_op(), case, Some(As::Str), u, b);
    lemma_is_the_test(case);
    let taken = |x: Value| is_found(x, p);
    assert forall|x: Value|
        ((#[trigger] compare(e, names, regex_test(case), x, b)) is True) == taken(x) by {
        lemma_compare_regex(e, names, x, bare, case, p);
    }
    lemma_exists_one(e, names, regex_test(case), b, u, taken);
    lemma_same_found(u, p, taken);
}

/// That test, in full.
proof fn lemma_is_the_test(case: Case)
    ensures
        regex_test(case) == asking(asked_op(), case, Some(As::Str)),
{
}

/// The calls of `match` that are proved: with a pattern that is written and that the module
/// reads.
pub(in crate::spl) open spec fn is_match(name: Text, args: Seq<Expr>) -> bool {
    &&& name == "match"@
    &&& args.len() == 2
    &&& args[1].says matches Says::Text(p) && reads(p@)
}

/// Whether the pattern is found where the meaning says so.
#[verifier::spinoff_prover]
proof fn lemma_match_holds(of: Val, w: World, at: Scope, a: Meant, p: Text)
    requires
        told_val(of, w, at, a),
        reads(p),
        within_ascii_case(a, p),
    ensures
        matched(a, p) is Some,
        holds(matched(a, p)->0) == one_found(side(a), p),
{
    hide(finds);
    hide(reads);
    hide(calls::lists::beyond_ascii_case);
    lemma_side(of, w, at, a);
    let all = listed(one(side(a)));
    let found = |s: Text| finds(p, s);
    if !(a.v is Missing) {
        assert forall|i: int| 0 <= i < all.len() implies is_found(#[trigger] all[i], p) == found(
            text_in(items(a)[i]),
        ) && i < items(a).len() by {
            super::sides::lemma_typed_text(of, w, at, a, i);
        }
        assert(items(a).len() == all.len());
    }
    if one_holds(a, found) && !gone(a) {
        let i = choose|i: int| 0 <= i < items(a).len() && #[trigger] found(text_in(items(a)[i]));
        assert(is_found(all[i], p));
    }
    if one_found(side(a), p) {
        let i = choose|i: int| 0 <= i < all.len() && is_found(#[trigger] all[i], p);
        assert(found(text_in(items(a)[i])));
    }
}

/// What the meaning says of a call of it.
#[verifier::spinoff_prover]
proof fn lemma_match_made(on: On, of: Expr, x: Expr, y: Expr, p: Text)
    requires
        calls_it(of, "match"@, seq![x, y]),
        y.says matches Says::Text(q) && q@ == p,
        matched(told_made(on, x), p) is Some,
    ensures
        told_made(on, of) == matched(told_made(on, x), p)->0,
        told_made(on, of).ty is Bool,
{
    hide(settled);
    hide(finds);
    hide(reads);
    hide(calls::lists::beyond_ascii_case);
    letters!["match" "mvfilter" "mvmap"];
    let args = seq![x, y];
    let values = args.map_values(|e: Expr| told_made(on, e));
    lemma_call_is(on, of, "match"@, args);
    assert(values[0] == told_made(on, x));
    lemma_condition_call(on, of, "match"@, values, args);
}

/// `match(x, "a+")`, by a test that asks whether the pattern is found in `x`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_match_said(
    me: Lowering,
    table: Table,
    of: Expr,
    x: Expr,
    y: Expr,
    p: Text,
    tested: Val,
    own: Term,
    r: Predicate,
)
    requires
        calls_it(of, "match"@, seq![x, y]),
        is_match("match"@, seq![x, y]),
        y.says matches Says::Text(q) && q@ == p,
        value_said(me, table, x, tested),
        forall|v: Value, w: World, at: Scope| #[trigger]
            worth(w, tested.term, at, v) ==> worth(w, own, at, as_tested(tested.kind, v)),
        forall|w: World, at: Scope, u: Value| #[trigger]
            worth(w, own, at, u) ==> true_when(w, r, at, one_found(u, p)),
    ensures
        made_said(me, table, of, Made::Test(r)),
{
    hide(matched);
    hide(one_found);
    hide(reads);
    let cols = table.layout(me.elements());
    let args = seq![x, y];
    super::called_said::lemma_condition_type(of, "match"@, args);
    if told_covered(cols, of) {
        lemma_argument_taken(cols, of, "match"@, args, 0);
        assert(args[0] == x && args[1] == y);
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies true_when(
            w,
            r,
            at,
            told_truth(on, of),
        ) && told_made(on, of).ty is Bool by {
            let a = told_made(on, x);
            lemma_reach_part(on, of, 0);
            lemma_reach_text(on, of);
            assert(told_val(tested, w, at, a));
            lemma_match_holds(tested, w, at, a, p);
            lemma_side(tested, w, at, a);
            assert(worth(w, tested.term, at, a.v));
            assert(worth(w, own, at, side(a)));
            lemma_match_made(on, of, x, y, p);
            lemma_truth_is(on, of);
        }
    }
}

} // verus!
