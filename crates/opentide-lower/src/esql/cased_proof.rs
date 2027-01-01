//! The proofs of comparisons and patterns of what `TO_LOWER` and `TO_UPPER`
//! give.

#[cfg(verus_keep_ghost)]
use crate::esql::compared_said::negated_asked;
#[cfg(verus_keep_ghost)]
use crate::esql::condition_proof::lemma_stays_not;
#[cfg(verus_keep_ghost)]
use crate::form::{Choice, Chosen as _, Op, Predicate, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, compares, each, lemma_plain_options, lemma_test, put_in, says, says_term,
};
#[cfg(verus_keep_ghost)]
use crate::told::exact::only;
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_truth, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::{answer, asks, gives, lemma_asks_worth, worth};
#[cfg(verus_keep_ghost)]
use crate::words::{Elements, Truth as Word};
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Compare, Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, said, tested_as};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fold;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, any, not};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::compared_proof::lemma_text_value;
#[cfg(verus_keep_ghost)]
use super::compared_proof::{compared_to, lemma_any_one, lemma_one_twice, unlisted};
#[cfg(verus_keep_ghost)]
use super::condition_proof::lemma_stays_truth_of;
#[cfg(verus_keep_ghost)]
use super::expr::{Lower, Stands};
#[cfg(verus_keep_ghost)]
use super::fits::{
    agrees_casing, agrees_compared_casing, compare_of, covered, everywhere, fits, proved, said_of,
    steady, steady_under, takes_row, truth_of, typed, waits, written_only,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
#[cfg(verus_keep_ghost)]
use super::texts_proof::lemma_text_worth;

verus! {

/// Whether a text is in lower case (`lower`), or in upper case, as Rust writes
/// each.
pub uninterp spec fn in_case_of(says: Text, lower: bool) -> bool;

pub(super) open spec fn ascii_text(s: Text) -> bool {
    forall|i: int| 0 <= i < s.len() ==> ((#[trigger] s[i]) as u32) < 128
}

/// Whether an expression is a call of `TO_LOWER` (`lower`), or of `TO_UPPER`.
pub(super) open spec fn casing_of(of: Expr, lower: bool) -> bool {
    of.says matches Says::Call(c) && c.name@ == if lower {
        "to_lower"@
    } else {
        "to_upper"@
    }
}

/// Of the two sides of a comparison, the one whose casing is read.
pub(super) open spec fn casing_side(left: Expr, right: Expr) -> Expr {
    if meaning::is_casing(left) && (!meaning::is_casing(right) || !right.has_name) {
        left
    } else {
        right
    }
}

/// Whether a comparison is `==` or `!=` of a casing and a text that the query writes, which the
/// lowering reads as the engine's comparison that ignores the letter case (`recased`).
pub(super) open spec fn takes_casing(op: Compare, left: Expr, right: Expr) -> bool {
    (op is Eq || op is Ne) && ((meaning::is_casing(left) && meaning::text_literal(right) is Some)
        || (meaning::is_casing(right) && meaning::text_literal(left) is Some))
}

/// Whether what stands under the calls of `TO_LOWER` and `TO_UPPER` of an
/// expression is proved.
pub(super) open spec fn reads_proved(of: Expr) -> bool {
    forall|x: Expr| #[trigger] reads_under(of, x) && !meaning::is_casing(x) ==> proved(x)
}

/// What a comparison of `TO_LOWER(x)` or `TO_UPPER(x)` with a text gives: one
/// right under a `NOT` what the `not` of it gives back.
pub(super) open spec fn cased_said(
    q: Asked,
    casing: Expr,
    x: Value,
    s: Text,
    differ: bool,
    under_not: bool,
) -> Truth {
    if under_not {
        not(meaning::cased_equals(q, casing, x, s, !differ))
    } else {
        meaning::cased_equals(q, casing, x, s, differ)
    }
}

/// What the lowering takes of the engine for a text beside a casing:
///
/// - `TO_LOWER` and `TO_UPPER` leave the text as it is exactly where Rust does.
/// - For a text of ASCII, the engine finds a value with a letter past ASCII
///   equal to it exactly where the module's test does, which folds ASCII alone
///   (`WHERE TO_LOWER(s) == "k"` with `s` the Kelvin sign keeps nothing).
/// - For any other text, the box answers as `==` does: unknown of no value and
///   of several.
pub(super) open spec fn agrees_cased(
    q: Asked,
    casing: Expr,
    x: Value,
    s: Text,
    lower: bool,
) -> bool {
    &&& meaning::unchanged(q, casing, s) == in_case_of(s, lower)
    &&& ascii_text(s) ==> (one(x) matches Value::Str(v) ==> (meaning::foreign(v)
        ==> meaning::as_truth(meaning::boxed(q, "equal in any case"@, seq![one(x), Value::Str(s)]))
        == said(fold(Case::Ascii, v) == fold(Case::Ascii, s))))
    &&& !ascii_text(s) ==> meaning::as_truth(
        meaning::boxed(q, "equal in any case"@, seq![x, Value::Str(s)]),
    ) == meaning::alike(q, x, s)
}

/// A text of ASCII with one more character.
pub(super) proof fn lemma_ascii_push(s: Text, c: char)
    ensures
        ascii_text(s.push(c)) == (ascii_text(s) && (c as u32) < 128),
{
    if ascii_text(s.push(c)) {
        assert(s.push(c)[s.len() as int] == c);
        assert forall|i: int| 0 <= i < s.len() implies ((#[trigger] s[i]) as u32) < 128 by {
            assert(s.push(c)[i] == s[i]);
        }
    }
}

/// The box of a call of a value and a text asks the engine of the two.
pub(super) proof fn lemma_two_box(
    w: World,
    boxed: Term,
    name: Text,
    args: Seq<Term>,
    of: Term,
    text: Term,
    at: Scope,
    v: Value,
    s: Text,
)
    requires
        admits(w.module, w.env),
        forall|x: means::Term| #[trigger] says_term(boxed.formal(), x) ==> asks(x, name, args),
        args == seq![of, text],
        plainly(of.formal()),
        stays_worth(w, of, at, v),
        plainly(text.formal()),
        forall|x: means::Term| #[trigger]
            says_term(text.formal(), x) ==> x == means::Term::Const(Value::Str(s)),
    ensures
        stays_worth(w, boxed, at, answer(w.env, name, seq![v, Value::Str(s)])),
{
    let values = seq![v, Value::Str(s)];
    let b = answer(w.env, name, values);
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(w, boxed, here, b) by {
        assert forall|x: means::Term| #[trigger] says_term(boxed.formal(), x) implies gives(
            w,
            x,
            here,
            b,
        ) by {
            lemma_text_worth(w, text, here, s);
            assert forall|i: int| 0 <= i < args.len() implies plainly((#[trigger] args[i]).formal())
                && worth(w, args[i], here, values[i]) by {}
            lemma_asks_worth(w, x, name, args, here, values);
        }
    }
}

/// The test of `==` that folds ASCII says what `meaning` says, and its `!=` the
/// `not` of it.
pub(super) proof fn lemma_cased_test(
    w: World,
    q: Asked,
    r: Predicate,
    of: Term,
    value: Term,
    single: bool,
    negated: bool,
    first: Predicate,
    mid: Predicate,
    op: Op,
    at: Scope,
    v: Value,
    s: Text,
)
    requires
        q.env == w.env,
        op matches Op::Eq(Some(case)) && case.formal() == Case::Ascii.formal(),
        compares(first.formal(), of.formal(), op, each(seq![value]), Word::Unknown.formal()),
        single ==> put_in(first.formal(), "elements"@, Elements::Single.chosen(), mid.formal()),
        !single ==> mid.formal() == first.formal(),
        negated ==> put_in(
            mid.formal(),
            "negated"@,
            opentide_semantics::json::Json::Bool(true),
            r.formal(),
        ),
        !negated ==> r.formal() == mid.formal(),
        stays_worth(w, of, at, v),
        stays_worth(w, value, at, Value::Str(s)),
        !single ==> !(one(v) is List),
        ascii_text(s),
        one(v) matches Value::Str(t) ==> (meaning::foreign(t) ==> meaning::as_truth(
            meaning::boxed(q, "equal in any case"@, seq![one(v), Value::Str(s)]),
        ) == said(fold(Case::Ascii, t) == fold(Case::Ascii, s))),
    ensures
        stays_truth(w, r, at, meaning::negate_if(negated, meaning::alike(q, v, s))),
{
    reveal_strlit("elements");
    reveal_strlit("match");
    reveal_strlit("negated");
    reveal_strlit("both_missing");
    reveal_strlit("as");
    let t = meaning::negate_if(negated, meaning::alike(q, v, s));
    let listed = each(seq![value]);
    let missing = Word::Unknown.formal();
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies crate::told::exact::may_be(
        w,
        r,
        here,
        only(t),
    ) by {
        assert forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) implies crate::told::exact::comes_to(w, p, here, only(t)) by {
            lemma_plain_options(first.formal(), of.formal(), op, listed, missing);
            lemma_test(first.formal(), r.formal(), of.formal(), op, listed, missing, p);
            Elements::Single.lemma_reads();
            Word::Unknown.lemma_reads();
            Case::Ascii.lemma_reads();
            let test = p->Test_0;
            assert(worth(w, of, here, v));
            assert(says_term(of.formal(), test.test));
            assert(listed->List_0[0] == value.formal());
            assert(says_term(listed->List_0[0], test.values[0]));
            assert(worth(w, value, here, Value::Str(s)));
            crate::told::exact::lemma_test_comes(w, test, here, v, seq![Value::Str(s)]);
            lemma_folded_says(w, q, test, single, negated, v, s);
        }
    }
}

/// What that test says of the values.
proof fn lemma_folded_says(
    w: World,
    q: Asked,
    p: means::Test,
    single: bool,
    negated: bool,
    v: Value,
    s: Text,
)
    requires
        q.env == w.env,
        p.op is Eq,
        p.case == means::Choice::Set(Case::Ascii),
        p.convert is None,
        p.elements == means::Choice::Set(
            if single {
                Elements::Single
            } else {
                Elements::Any
            },
        ),
        p.matches == means::Choice::Set(opentide_semantics::words::Quantor::Any),
        p.negated == means::Choice::Set(negated),
        p.missing == means::Choice::Set(Truth::Unknown),
        p.both_missing == p.missing,
        !single ==> !(one(v) is List),
        ascii_text(s),
        one(v) matches Value::Str(t) ==> (meaning::foreign(t) ==> meaning::as_truth(
            meaning::boxed(q, "equal in any case"@, seq![one(v), Value::Str(s)]),
        ) == said(fold(Case::Ascii, t) == fold(Case::Ascii, s))),
    ensures
        opentide_semantics::test::test(w.env, w.module.tokenizers, p, v, seq![Value::Str(s)])
            == meaning::negate_if(negated, meaning::alike(q, v, s)),
{
    hide(opentide_semantics::test::converted);
    hide(opentide_semantics::test::folded);
    hide(opentide_semantics::test::conversion);
    hide(opentide_semantics::value::key);
    hide(opentide_semantics::test::in_network);
    hide(meaning::alike);
    reveal(opentide_semantics::test::test);
    let e = w.env;
    let own = w.module.tokenizers;
    let how = if single {
        Elements::Single
    } else {
        Elements::Any
    };
    let given = seq![Value::Str(s)];
    let against = opentide_semantics::test::compared_with(given, how);
    assert(one(Value::Str(s)) == Value::Str(s));
    if single {
        assert(against =~= given);
    } else {
        let parts = given.map_values(
            |x: Value|
                match one(x) {
                    Value::List(items) => if items.len() == 0 {
                        seq![Value::Missing]
                    } else {
                        items
                    },
                    x => seq![x],
                },
        );
        assert(parts =~= seq![seq![Value::Str(s)]]);
        reveal_with_fuel(Seq::flatten, 2);
        assert(parts.drop_first() =~= Seq::<Seq<Value>>::empty());
        assert(against =~= given);
    }
    let tested = tested_as(v, how);
    let out = compare(e, own, p, tested, Value::Str(s));
    assert forall|f: spec_fn(Value) -> Truth| f(Value::Str(s)) == out implies any(
        #[trigger] against.map_values(f),
    ) == out by {
        assert(against.map_values(f) =~= seq![out]);
        lemma_any_one(out);
    }
    lemma_folded_one(w, q, p, single, v, s);
    lemma_one_twice(v);
    assert(one(Value::Str(s)) == Value::Str(s));
}

/// What the one comparison of that test says.
#[verifier::spinoff_prover]
proof fn lemma_folded_one(w: World, q: Asked, p: means::Test, single: bool, v: Value, s: Text)
    requires
        q.env == w.env,
        p.op is Eq,
        p.case == means::Choice::Set(Case::Ascii),
        p.convert is None,
        !single ==> !(one(v) is List),
        ascii_text(s),
        one(v) matches Value::Str(t) ==> (meaning::foreign(t) ==> meaning::as_truth(
            meaning::boxed(q, "equal in any case"@, seq![one(v), Value::Str(s)]),
        ) == said(fold(Case::Ascii, t) == fold(Case::Ascii, s))),
    ensures
        compare(
            w.env,
            w.module.tokenizers,
            p,
            tested_as(
                v,
                if single {
                    Elements::Single
                } else {
                    Elements::Any
                },
            ),
            Value::Str(s),
        ) == meaning::alike(q, v, s),
{
    assert(!meaning::foreign(s)) by {
        assert forall|i: int| 0 <= i < s.len() implies !((#[trigger] s[i]) as u32 > 127) by {}
    }
    lemma_one_twice(v);
    assert(one(Value::Str(s)) == Value::Str(s));
    // A list of nothing is compared with nothing.
    match one(v) {
        Value::List(items) => if items.len() == 0 {
            assert(items =~= Seq::<Value>::empty());
        },
        _ => {},
    }
}

/// What is under one side of a comparison reads as that side does.
pub(super) proof fn lemma_side_of_compare(
    q: Asked,
    stands: Stands,
    expr: Expr,
    op: Compare,
    left: Expr,
    right: Expr,
    casing: Expr,
    read: Expr,
)
    requires
        compare_of(expr, op, left, right),
        casing == left || casing == right,
        reads_under(casing, read),
        covered(q, stands.choosing, expr),
        steady_under(q, stands, expr),
    ensures
        covered(q, stands.choosing, read),
        steady(q, stands, read),
        !written_only(read),
{
    assert(typed(q.cols, casing));
    assert(covered(q, stands.choosing, casing));
    assert(steady(q, stands, casing));
}

/// What the lowering takes of the engine for a comparison is taken of each side.
pub(super) proof fn lemma_casing_premise(
    q: Asked,
    choosing: bool,
    expr: Expr,
    op: Compare,
    left: Expr,
    right: Expr,
    casing: Expr,
    other: Expr,
)
    requires
        compare_of(expr, op, left, right),
        op is Eq || op is Ne,
        covered(q, choosing, expr),
        (casing == left && other == right) || (casing == right && other == left),
    ensures
        agrees_compared_casing(q, expr, casing, other),
{
    assert(agrees_casing(q, expr));
}

/// The comparison that `meaning` makes of `left op right`.
pub(super) open spec fn comparison_of(q: Asked, op: Compare, left: Expr, right: Expr) -> Truth {
    meaning::comparison(
        q,
        op,
        left,
        right,
        meaning::value(q, left),
        meaning::value(q, right),
        meaning::uncased(q, left),
        meaning::uncased(q, right),
    )
}

/// A text a query writes folds to no truth value and is no test of a casing, so
/// no rule drops it from a comparison.
proof fn lemma_text_is_no_truth(q: Asked, of: Expr)
    requires
        meaning::text_literal(of) is Some,
    ensures
        forall|to: bool| !#[trigger] meaning::folds(q, of, to),
        meaning::one_test(q, of) is None,
{
    lemma_text_value(q, of);
    reveal(meaning::one_test);
}

/// A casing compared with a text as a condition is that comparison.
#[verifier::spinoff_prover]
proof fn lemma_holds_compare(
    q: Asked,
    expr: Expr,
    op: Compare,
    left: Expr,
    right: Expr,
    casing: Expr,
    other: Expr,
)
    requires
        compare_of(expr, op, left, right),
        (casing == left && other == right) || (casing == right && other == left),
        meaning::is_casing(casing),
        meaning::text_literal(other) is Some,
    ensures
        meaning::holds(q, expr) == comparison_of(q, op, left, right),
{
    reveal_with_fuel(meaning::value, 2);
    lemma_text_is_no_truth(q, other);
    let t = comparison_of(q, op, left, right);
    meaning::lemma_truth_of_value(t);
    assert(meaning::value(q, expr) == meaning::as_value(t)) by {
        if casing == left {
            assert(!meaning::folds(q, right, true) && !meaning::folds(q, right, false));
            assert(meaning::one_test(q, right) is None);
        } else {
            assert(!meaning::folds(q, left, true) && !meaning::folds(q, left, false));
            assert(meaning::one_test(q, left) is None);
        }
    }
}

/// `NOT` of a casing that is `==` a text is `!=`, and of `!=` it is `==`: the
/// test is written with its `NOT`.
proof fn lemma_negation_compare(
    q: Asked,
    expr: Expr,
    op: Compare,
    left: Expr,
    right: Expr,
    casing: Expr,
    other: Expr,
)
    requires
        compare_of(expr, op, left, right),
        op is Eq || op is Ne,
        (casing == left && other == right) || (casing == right && other == left),
        meaning::is_casing(casing),
        meaning::text_literal(other) is Some,
    ensures
        meaning::negation_truth(q, expr) == meaning::cased_equals(
            q,
            casing,
            meaning::uncased(q, casing),
            meaning::text_literal(other)->0,
            !(op is Ne),
        ),
{
    hide(meaning::one_test);
    lemma_one_test_of_casing(q, expr, op, left, right, casing, other);
}

/// A casing compared with a text is one test of that casing.
#[verifier::spinoff_prover]
proof fn lemma_one_test_of_casing(
    q: Asked,
    expr: Expr,
    op: Compare,
    left: Expr,
    right: Expr,
    casing: Expr,
    other: Expr,
)
    requires
        compare_of(expr, op, left, right),
        op is Eq || op is Ne,
        (casing == left && other == right) || (casing == right && other == left),
        meaning::is_casing(casing),
        meaning::text_literal(other) is Some,
    ensures
        meaning::one_test(q, expr) == Some(
            meaning::test_of(
                q,
                casing,
                meaning::uncased(q, casing),
                meaning::value(q, other),
                if op is Ne {
                    1nat
                } else {
                    0nat
                },
            ),
        ),
{
    hide(meaning::unchanged);
    lemma_text_value(q, other);
    assert(meaning::row_free(other));
    assert(!meaning::is_casing(other));
    reveal_with_fuel(meaning::one_test, 2);
}

/// A casing compared with a text, on either side.
proof fn lemma_cased_comparison(
    q: Asked,
    op: Compare,
    left: Expr,
    right: Expr,
    casing: Expr,
    other: Expr,
)
    requires
        op is Eq || op is Ne,
        (casing == left && other == right) || (casing == right && other == left),
        meaning::is_casing(casing),
        meaning::text_literal(other) is Some,
    ensures
        comparison_of(q, op, left, right) == meaning::cased_equals(
            q,
            casing,
            meaning::uncased(q, casing),
            meaning::text_literal(other)->0,
            op is Ne,
        ),
{
    hide(meaning::cased_equals);
    hide(meaning::uncased);
    lemma_text_value(q, other);
    assert(meaning::row_free(other));
    assert(!meaning::is_casing(other));
    reveal(meaning::comparison);
}

/// A casing compared with a text says what the one test that it is does.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_test_holds(
    q: Asked,
    expr: Expr,
    op: Compare,
    left: Expr,
    right: Expr,
    casing: Expr,
    other: Expr,
)
    requires
        compare_of(expr, op, left, right),
        op is Eq || op is Ne,
        (casing == left && other == right) || (casing == right && other == left),
        meaning::is_casing(casing),
        meaning::text_literal(other) is Some,
    ensures
        meaning::one_test(q, expr) matches Some(t) && t.nots <= 1 && meaning::holds(q, expr)
            == meaning::casing_truth(q, t),
{
    lemma_compared_casing(q, expr, op, left, right, casing, other);
    lemma_one_test_of_casing(q, expr, op, left, right, casing, other);
    lemma_text_value(q, other);
}

/// What `meaning` says of a casing compared with a text, on either side.
pub(super) proof fn lemma_compared_casing(
    q: Asked,
    expr: Expr,
    op: Compare,
    left: Expr,
    right: Expr,
    casing: Expr,
    other: Expr,
)
    requires
        compare_of(expr, op, left, right),
        op is Eq || op is Ne,
        (casing == left && other == right) || (casing == right && other == left),
        meaning::is_casing(casing),
        meaning::text_literal(other) is Some,
    ensures
        ({
            let s = meaning::text_literal(other)->0;
            let x = meaning::uncased(q, casing);
            &&& meaning::holds(q, expr) == meaning::cased_equals(q, casing, x, s, op is Ne)
            &&& meaning::negation_truth(q, expr) == meaning::cased_equals(
                q,
                casing,
                x,
                s,
                !(op is Ne),
            )
        }),
{
    hide(comparison_of);
    hide(meaning::cased_equals);
    hide(meaning::uncased);
    lemma_holds_compare(q, expr, op, left, right, casing, other);
    lemma_negation_compare(q, expr, op, left, right, casing, other);
    lemma_cased_comparison(q, op, left, right, casing, other);
}

/// What a call of one argument is given.
pub(super) open spec fn argument(of: Expr) -> Expr {
    match of.says {
        Says::Call(c) => c.args@[0],
        _ => of,
    }
}

/// Whether `read` is what is under the casings of `of`: the value they are the
/// casing of, a value itself, and a part of `of`.
pub(super) open spec fn reads_under(of: Expr, read: Expr) -> bool {
    &&& forall|q: Asked| #[trigger] meaning::uncased(q, of) == meaning::uncased(q, read)
    &&& forall|f: spec_fn(Expr) -> bool| #[trigger] everywhere(of, f) ==> everywhere(read, f)
    &&& !written_only(read)
}

/// A call of `TO_LOWER` or `TO_UPPER` reads its argument.
pub(super) proof fn lemma_reads_under(of: Expr)
    requires
        meaning::is_casing(of),
    ensures
        reads_under(of, argument(of)),
{
    assert forall|q: Asked| #[trigger]
        meaning::uncased(q, of) == meaning::uncased(q, argument(of)) by {}
    assert forall|f: spec_fn(Expr) -> bool| #[trigger] everywhere(of, f) implies everywhere(
        argument(of),
        f,
    ) by {
        assert(of.says matches Says::Call(c) && c.args@.len() == 1 && c.args@[0] == argument(of));
    }
}

/// The same one call further in.
pub(super) proof fn lemma_reads_under_step(of: Expr, read: Expr)
    requires
        reads_under(of, read),
        meaning::is_casing(read),
    ensures
        reads_under(of, argument(read)),
{
    lemma_reads_under(read);
    let next = argument(read);
    assert forall|q: Asked| #[trigger] meaning::uncased(q, of) == meaning::uncased(q, next) by {
        assert(meaning::uncased(q, of) == meaning::uncased(q, read));
    }
    assert forall|f: spec_fn(Expr) -> bool| #[trigger] everywhere(of, f) implies everywhere(
        next,
        f,
    ) by {
        assert(everywhere(read, f));
    }
}

// `recased`, by what stands beside the casing ----------------------------------------
/// The comparison of a casing with a text says what [`cased_said`] does of what
/// is read under the casing.
pub(super) proof fn lemma_recased_text(
    before: Lower<'_>,
    of: Predicate,
    expr: Expr,
    op: Compare,
    left: Expr,
    right: Expr,
    casing: Expr,
    beside: Expr,
    read: Expr,
    lower: bool,
    differ: bool,
    text: Text,
    under_not: bool,
    stands: Stands,
)
    requires
        op is Eq || op is Ne,
        differ == (op is Ne),
        (casing == left && beside == right) || (casing == right && beside == left),
        !stands.several || under_not || !(op is Eq),
        !meaning::is_casing(beside) || !beside.has_name,
        meaning::is_casing(casing),
        casing_of(casing, lower),
        reads_under(casing, read),
        !meaning::is_casing(read),
        meaning::text_literal(beside) == Some(text),
        forall|q: Asked, w: World, at: Scope, c: Expr|
            #![trigger stays_truth(w, of, at, cased_said(q, c, meaning::value(q, read), text, differ, under_not))]
            fits(before, q, w, at) && covered(q, stands.choosing, read) && steady(q, stands, read)
                && !written_only(read) && casing_of(c, lower) && agrees_cased(
                q,
                c,
                meaning::value(q, read),
                text,
                lower,
            ) ==> stays_truth(
                w,
                of,
                at,
                cased_said(q, c, meaning::value(q, read), text, differ, under_not),
            ),
    ensures
        forall|q: Asked, w: World, at: Scope|
            #![trigger stays_truth(w, of, at, said_of(q, expr, Stands { under_not, ..stands }))]
            compare_of(expr, op, left, right) && fits(before, q, w, at) && covered(
                q,
                stands.choosing,
                expr,
            ) && steady_under(q, Stands { under_not, ..stands }, expr) ==> stays_truth(
                w,
                of,
                at,
                said_of(q, expr, Stands { under_not, ..stands }),
            ),
{
    hide(covered);
    hide(steady_under);
    hide(fits);
    hide(meaning::cased_equals);
    hide(meaning::holds);
    hide(meaning::negation_truth);
    hide(agrees_cased);
    let whole = Stands { under_not, ..stands };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, of, at, said_of(q, expr, whole))]
        compare_of(expr, op, left, right) && fits(before, q, w, at) && covered(
            q,
            whole.choosing,
            expr,
        ) && steady_under(q, whole, expr) implies stays_truth(
        w,
        of,
        at,
        said_of(q, expr, whole),
    ) by {
        lemma_side_of_compare(q, whole, expr, op, left, right, casing, read);
        lemma_casing_premise(q, whole.choosing, expr, op, left, right, casing, beside);
        lemma_compared_casing(q, expr, op, left, right, casing, beside);
        let x = meaning::value(q, read);
        assert(meaning::uncased(q, casing) == meaning::uncased(q, read));
        assert(meaning::uncased(q, read) == x);
        assert(casing_of(casing, true) == lower) by {
            reveal_strlit("to_lower");
            reveal_strlit("to_upper");
            assert("to_lower"@[3] != "to_upper"@[3]);
        }
        assert(said_of(q, expr, whole) == cased_said(q, casing, x, text, differ, under_not));
        assert(stays_truth(w, of, at, cased_said(q, casing, x, text, differ, under_not)));
    }
}

/// The same under a `NOT`: the lowering asks the engine of `NOT` and the
/// comparison, and takes the `not` of the answer, which the `not` that stands
/// over the part takes back.
pub(super) proof fn lemma_recased_asked_not(
    before: Lower<'_>,
    of: Predicate,
    there: Predicate,
    boxed: Term,
    expr: Expr,
    op: Compare,
    left: Expr,
    right: Expr,
    casing: Expr,
    beside: Expr,
    stands: Stands,
)
    requires
        op is Eq || op is Ne,
        (casing == left && beside == right) || (casing == right && beside == left),
        meaning::is_casing(casing),
        meaning::text_literal(beside) is None,
        !(beside.says is Null),
        !beside.has_name,
        forall|p: means::Predicate| #[trigger]
            says(there.formal(), p) ==> (p matches means::Predicate::Truth(x) && says_term(
                boxed.formal(),
                x,
            )),
        forall|p: means::Predicate| #[trigger]
            says(of.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                there.formal(),
                *q,
            )),
        forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, boxed, at, negated_asked(q, expr))]
            fits(before, q, w, at) && takes_row(expr) ==> stays_worth(
                w,
                boxed,
                at,
                negated_asked(q, expr),
            ),
    ensures
        forall|q: Asked, w: World, at: Scope|
            #![trigger stays_truth(w, of, at, said_of(q, expr, Stands { under_not: true, ..stands }))]
            compare_of(expr, op, left, right) && fits(before, q, w, at) && covered(
                q,
                stands.choosing,
                expr,
            ) && steady_under(q, Stands { under_not: true, ..stands }, expr) ==> stays_truth(
                w,
                of,
                at,
                said_of(q, expr, Stands { under_not: true, ..stands }),
            ),
{
    let whole = Stands { under_not: true, ..stands };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, of, at, said_of(q, expr, whole))]
        compare_of(expr, op, left, right) && fits(before, q, w, at) && covered(
            q,
            whole.choosing,
            expr,
        ) && steady_under(q, whole, expr) implies stays_truth(
        w,
        of,
        at,
        said_of(q, expr, whole),
    ) by {
        lemma_casing_premise(q, whole.choosing, expr, op, left, right, casing, beside);
        let v = negated_asked(q, expr);
        assert(stays_worth(w, boxed, at, v));
        lemma_stays_truth_of(w, there, boxed, at, v);
        lemma_stays_not(w, of, there, at, meaning::as_truth(v));
        assert(said_of(q, expr, whole) == not(meaning::negation_truth(q, expr)));
        assert(meaning::as_truth(v) == meaning::negation_truth(q, expr));
    }
}

/// The box of the comparison as the query writes it says what the comparison
/// does, where the other side is no text and names no column.
pub(super) proof fn lemma_recased_asked(
    before: Lower<'_>,
    of: Predicate,
    boxed: Term,
    expr: Expr,
    op: Compare,
    left: Expr,
    right: Expr,
    casing: Expr,
    beside: Expr,
    under_not: bool,
    stands: Stands,
)
    requires
        !under_not,
        op is Eq || op is Ne,
        (casing == left && beside == right) || (casing == right && beside == left),
        meaning::is_casing(casing),
        meaning::text_literal(beside) is None,
        !(beside.says is Null),
        !beside.has_name,
        forall|p: means::Predicate| #[trigger]
            says(of.formal(), p) ==> (p matches means::Predicate::Truth(x) && says_term(
                boxed.formal(),
                x,
            )),
        forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, boxed, at, meaning::opaque(q, expr))]
            fits(before, q, w, at) && takes_row(expr) ==> stays_worth(
                w,
                boxed,
                at,
                meaning::opaque(q, expr),
            ),
    ensures
        forall|q: Asked, w: World, at: Scope|
            #![trigger stays_truth(w, of, at, said_of(q, expr, Stands { under_not, ..stands }))]
            compare_of(expr, op, left, right) && fits(before, q, w, at) && covered(
                q,
                stands.choosing,
                expr,
            ) && steady_under(q, Stands { under_not, ..stands }, expr) ==> stays_truth(
                w,
                of,
                at,
                said_of(q, expr, Stands { under_not, ..stands }),
            ),
{
    let whole = Stands { under_not, ..stands };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, of, at, said_of(q, expr, whole))]
        compare_of(expr, op, left, right) && fits(before, q, w, at) && covered(
            q,
            whole.choosing,
            expr,
        ) && steady_under(q, whole, expr) implies stays_truth(
        w,
        of,
        at,
        said_of(q, expr, whole),
    ) by {
        lemma_casing_premise(q, whole.choosing, expr, op, left, right, casing, beside);
        let v = meaning::opaque(q, expr);
        assert(stays_worth(w, boxed, at, v));
        lemma_stays_truth_of(w, of, boxed, at, v);
        assert(said_of(q, expr, whole) == meaning::as_truth(v));
    }
}

/// A comparison that says what it should says so at any place.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_recased_dressed(
    before: Lower<'_>,
    r: Predicate,
    made: Predicate,
    expr: Expr,
    op: Compare,
    left: Expr,
    right: Expr,
    under_not: bool,
    stands: Stands,
)
    requires
        forall|w: World, at: Scope, t: Truth|
            #![trigger stays_truth(w, made, at, t)]
            stays_truth(w, made, at, t) ==> stays_truth(w, r, at, t),
        forall|q: Asked, w: World, at: Scope|
            #![trigger stays_truth(w, made, at, said_of(q, expr, Stands { under_not, ..stands }))]
            compare_of(expr, op, left, right) && fits(before, q, w, at) && covered(
                q,
                stands.choosing,
                expr,
            ) && steady_under(q, Stands { under_not, ..stands }, expr) ==> stays_truth(
                w,
                made,
                at,
                said_of(q, expr, Stands { under_not, ..stands }),
            ),
    ensures
        compare_of(expr, op, left, right) ==> truth_of(
            before,
            r,
            expr,
            Stands { under_not, ..stands },
        ),
{
    hide(fits);
    hide(covered);
    hide(said_of);
    hide(steady_under);
    hide(written_only);
    let whole = Stands { under_not, ..stands };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, r, at, said_of(q, expr, whole))]
        compare_of(expr, op, left, right) && fits(before, q, w, at) && covered(
            q,
            stands.choosing,
            expr,
        ) && steady_under(q, whole, expr) implies stays_truth(
        w,
        r,
        at,
        said_of(q, expr, whole),
    ) by {
        assert(stays_truth(w, made, at, said_of(q, expr, whole)));
    }
}

} // verus!
