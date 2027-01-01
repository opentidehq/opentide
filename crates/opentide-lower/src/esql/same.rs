//! Whether two parts of a query are one expression.
//!
//! What is proved: [`same`] gives `true` only for [`alike_parts`], and two such
//! parts have one value and one type where the first is [`repeatable`]: literals,
//! columns, signs, lists and chains. Of the other parts that is not so: a part
//! whose value is asked of the engine by its text differs by its place, and a
//! span of months keeps the letters of its unit. Whether two parts that the tree
//! does not hold are written the same is read in the text and is not proved.

use opentide_core::ByteSpan;
use opentide_esql::reading::{Compare, Expr, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, fold};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};

verus! {

/// Whether two expressions say the same, part by part.
pub(super) open spec fn alike_parts(a: Expr, b: Expr) -> bool
    decreases a,
{
    match (a.says, b.says) {
        (Says::Null, Says::Null) | (Says::Star, Says::Star) => true,
        (Says::Bool(x), Says::Bool(y)) => x == y,
        (Says::Number(x), Says::Number(y)) => fold(Case::Ascii, x@) == fold(Case::Ascii, y@),
        (Says::Interval(x, u), Says::Interval(y, v)) => x@ == y@ && fold(Case::Ascii, u@) == fold(
            Case::Ascii,
            v@,
        ),
        (Says::Text(Some(x)), Says::Text(Some(y))) => x@ == y@,
        (Says::Name(Some(x)), Says::Name(Some(y))) => x@ == y@,
        (Says::Minus(x), Says::Minus(y)) => alike_parts(*x, *y),
        (Says::Not(x), Says::Not(y)) => alike_parts(*x, *y),
        (Says::List(x), Says::List(y)) => x@.len() == y@.len() && forall|i: int|
            0 <= i < x@.len() ==> x@[i].0 == y@[i].0 && alike_parts((#[trigger] x@[i]).1, y@[i].1),
        (Says::Chain(x, r), Says::Chain(y, s)) => alike_parts(*x, *y) && r@.len() == s@.len()
            && forall|i: int|
            0 <= i < r@.len() ==> r@[i].0 == s@[i].0 && alike_parts((#[trigger] r@[i]).1, s@[i].1),
        (Says::Cast(x, t), Says::Cast(y, u)) => t@ == u@ && alike_parts(*x, *y),
        (Says::Call(c), Says::Call(d)) => c.name@ == d.name@ && c.args@.len() == d.args@.len()
            && forall|i: int|
            0 <= i < c.args@.len() ==> alike_parts(#[trigger] c.args@[i], d.args@[i]),
        (Says::All(x), Says::All(y)) => x@.len() == y@.len() && forall|i: int|
            0 <= i < x@.len() ==> alike_parts(#[trigger] x@[i], y@[i]),
        (Says::Any(x), Says::Any(y)) => x@.len() == y@.len() && forall|i: int|
            0 <= i < x@.len() ==> alike_parts(#[trigger] x@[i], y@[i]),
        (Says::Compare(o, x, y), Says::Compare(p, z, w)) => o == p && alike_parts(*x, *z)
            && alike_parts(*y, *w),
        (Says::In(x, n, s), Says::In(y, m, t)) => n == m && alike_parts(*x, *y) && s@.len()
            == t@.len() && forall|i: int|
            0 <= i < s@.len() ==> alike_parts(#[trigger] s@[i], t@[i]),
        (Says::IsNull(x, n), Says::IsNull(y, m)) => n == m && alike_parts(*x, *y),
        (Says::Like(x), Says::Like(y)) => x.is_not == y.is_not && x.is_regex == y.is_regex
            && alike_parts(*x.of, *y.of) && x.patterns@.len() == y.patterns@.len() && forall|i: int|

            0 <= i < x.patterns@.len() ==> alike_parts(#[trigger] x.patterns@[i], y.patterns@[i]),
        (Says::Match(x, y), Says::Match(z, w)) => alike_parts(*x, *z) && alike_parts(*y, *w),
        // The tree does not hold all that these say: `same` reads it in the text
        // of the query, and `repeatable` is none of them.
        (Says::Parameter, Says::Parameter)
        | (Says::Options, Says::Options)
        | (Says::Name(None), Says::Name(None)) => true,
        (Says::InQuery(x, n, _), Says::InQuery(y, m, _)) => n == m && alike_parts(*x, *y),
        _ => false,
    }
}

/// Whether what an expression gives is read of its parts alone, not of where it
/// is written or how its letters are.
pub(super) open spec fn repeatable(a: Expr) -> bool
    decreases a,
{
    match a.says {
        Says::Null | Says::Bool(_) | Says::Text(Some(_)) | Says::Name(Some(_)) => true,
        // Digits and a point: no `e`, which is of either case.
        Says::Number(s) => forall|i: int|
            0 <= i < s@.len() ==> '0' <= #[trigger] s@[i] <= '9' || s@[i] == '.',
        Says::Minus(x) => repeatable(*x),
        Says::List(items) => forall|i: int|
            0 <= i < items@.len() ==> repeatable((#[trigger] items@[i]).1),
        Says::Chain(first, rest) => repeatable(*first) && forall|i: int|
            0 <= i < rest@.len() ==> repeatable((#[trigger] rest@[i]).1),
        _ => false,
    }
}

/// Digits and points are written one way.
proof fn lemma_digits(x: Text, y: Text)
    requires
        fold(Case::Ascii, x) == fold(Case::Ascii, y),
        forall|i: int| 0 <= i < x.len() ==> '0' <= #[trigger] x[i] <= '9' || x[i] == '.',
    ensures
        x == y,
{
    assert(fold(Case::Ascii, x).len() == x.len());
    assert(fold(Case::Ascii, y).len() == y.len());
    assert forall|i: int| 0 <= i < x.len() implies x[i] == y[i] by {
        assert(fold(Case::Ascii, x)[i] == ascii_lower(x[i]));
        assert(fold(Case::Ascii, y)[i] == ascii_lower(y[i]));
        assert('0' <= x[i] <= '9' || x[i] == '.');
    }
    assert(x =~= y);
}

/// Two parts that say the same write an `unsigned_long` or neither does.
proof fn lemma_same_unsigned(a: Expr, b: Expr)
    requires
        alike_parts(a, b),
        repeatable(a),
    ensures
        meaning::written_unsigned(a) == meaning::written_unsigned(b),
    decreases a,
{
    match (a.says, b.says) {
        (Says::Number(x), Says::Number(y)) => {
            lemma_digits(x@, y@);
        },
        (Says::Chain(x, r), Says::Chain(y, s)) => {
            lemma_same_unsigned(*x, *y);
            assert forall|i: int| 0 <= i < r@.len() implies meaning::written_unsigned(
                (#[trigger] r@[i]).1,
            ) == meaning::written_unsigned(s@[i].1) by {
                lemma_same_unsigned(r@[i].1, s@[i].1);
            }
            if exists|i: int| 0 <= i < r@.len() && meaning::written_unsigned((#[trigger] r@[i]).1) {
                let i = choose|i: int|
                    0 <= i < r@.len() && meaning::written_unsigned((#[trigger] r@[i]).1);
                assert(meaning::written_unsigned(s@[i].1));
            }
            if exists|i: int| 0 <= i < s@.len() && meaning::written_unsigned((#[trigger] s@[i]).1) {
                let i = choose|i: int|
                    0 <= i < s@.len() && meaning::written_unsigned((#[trigger] s@[i]).1);
                assert(meaning::written_unsigned(r@[i].1));
            }
        },
        _ => {},
    }
}

/// The same of the steps of two chains.
proof fn lemma_same_unsigned_after(
    a: Expr,
    r: Seq<(Sign, Expr)>,
    b: Expr,
    s: Seq<(Sign, Expr)>,
    n: nat,
)
    requires
        alike_parts(a, b),
        repeatable(a),
        r.len() == s.len(),
        forall|i: int|
            0 <= i < r.len() ==> alike_parts((#[trigger] r[i]).1, s[i].1) && repeatable(r[i].1),
    ensures
        meaning::unsigned_after(a, r, n) == meaning::unsigned_after(b, s, n),
{
    lemma_same_unsigned(a, b);
    assert forall|i: int| 0 <= i < r.len() implies meaning::written_unsigned((#[trigger] r[i]).1)
        == meaning::written_unsigned(s[i].1) by {
        lemma_same_unsigned(r[i].1, s[i].1);
    }
    if exists|i: int| 0 <= i < n && i < r.len() && meaning::written_unsigned((#[trigger] r[i]).1) {
        let i = choose|i: int|
            0 <= i < n && i < r.len() && meaning::written_unsigned((#[trigger] r[i]).1);
        assert(meaning::written_unsigned(s[i].1));
    }
    if exists|i: int| 0 <= i < n && i < s.len() && meaning::written_unsigned((#[trigger] s[i]).1) {
        let i = choose|i: int|
            0 <= i < n && i < s.len() && meaning::written_unsigned((#[trigger] s[i]).1);
        assert(meaning::written_unsigned(r[i].1));
    }
}

/// Two parts that say the same have one value, one type and one name as an
/// operand.
pub(super) proof fn lemma_same_value(q: Asked, a: Expr, b: Expr)
    requires
        alike_parts(a, b),
        repeatable(a),
    ensures
        meaning::value(q, a) == meaning::value(q, b),
        meaning::type_of(q.cols, a) == meaning::type_of(q.cols, b),
        meaning::operand_name(q.cols, a) == meaning::operand_name(q.cols, b),
        a.says is Number <==> b.says is Number,
        a.says matches Says::Number(s) ==> (b.says matches Says::Number(t) && s@ == t@),
    decreases a, 1nat, 0nat,
{
    match (a.says, b.says) {
        (Says::Minus(x), Says::Minus(y)) => {
            lemma_same_value(q, *x, *y);
            lemma_same_minus(q, a, b);
        },
        (Says::List(x), Says::List(y)) => {
            assert forall|i: int| 0 <= i < x@.len() implies meaning::value(q, (#[trigger] x@[i]).1)
                == meaning::value(q, y@[i].1) && meaning::type_of(q.cols, x@[i].1)
                == meaning::type_of(q.cols, y@[i].1) && (x@[i].1.says matches Says::Number(s) ==> (
            y@[i].1.says matches Says::Number(t) && s@ == t@)) && (x@[i].1.says is Number
                <==> y@[i].1.says is Number) by {
                lemma_same_value(q, x@[i].1, y@[i].1);
            }
            lemma_same_parts(q, a, b, x@.len());
            lemma_same_list(q, a, b);
        },
        (Says::Chain(x, r), Says::Chain(y, s)) => {
            lemma_same_value(q, *x, *y);
            lemma_same_chain(q, a, b, r@.len());
            lemma_same_chained(q, a, b);
        },
        _ => {
            lemma_same_leaf(q, a, b);
        },
    }
}

/// Two literals, names and the like that say the same.
#[verifier::spinoff_prover]
proof fn lemma_same_leaf(q: Asked, a: Expr, b: Expr)
    requires
        alike_parts(a, b),
        repeatable(a),
        !(a.says is Minus || a.says is List || a.says is Chain),
    ensures
        meaning::value(q, a) == meaning::value(q, b),
        meaning::type_of(q.cols, a) == meaning::type_of(q.cols, b),
        meaning::operand_name(q.cols, a) == meaning::operand_name(q.cols, b),
        a.says is Number <==> b.says is Number,
        a.says matches Says::Number(s) ==> (b.says matches Says::Number(t) && s@ == t@),
{
    match (a.says, b.says) {
        (Says::Number(x), Says::Number(y)) => {
            lemma_digits(x@, y@);
        },
        _ => {},
    }
}

/// Two signs before parts that have one value.
#[verifier::spinoff_prover]
proof fn lemma_same_minus(q: Asked, a: Expr, b: Expr)
    requires
        alike_parts(a, b),
        repeatable(a),
        a.says matches Says::Minus(x) && b.says matches Says::Minus(y) && meaning::value(q, *x)
            == meaning::value(q, *y) && meaning::type_of(q.cols, *x) == meaning::type_of(q.cols, *y)
            && meaning::operand_name(q.cols, *x) == meaning::operand_name(q.cols, *y) && (
        x.says is Number <==> y.says is Number) && (x.says matches Says::Number(s) ==> (
        y.says matches Says::Number(t) && s@ == t@)),
    ensures
        meaning::value(q, a) == meaning::value(q, b),
        meaning::type_of(q.cols, a) == meaning::type_of(q.cols, b),
        meaning::operand_name(q.cols, a) == meaning::operand_name(q.cols, b),
        a.says is Number <==> b.says is Number,
        a.says matches Says::Number(s) ==> (b.says matches Says::Number(t) && s@ == t@),
{
}

/// Two lists whose items have one value.
#[verifier::spinoff_prover]
proof fn lemma_same_list(q: Asked, a: Expr, b: Expr)
    requires
        alike_parts(a, b),
        repeatable(a),
        a.says matches Says::List(x) && b.says matches Says::List(y) && (forall|i: int|
            0 <= i < x@.len() ==> meaning::value(q, (#[trigger] x@[i]).1) == meaning::value(
                q,
                y@[i].1,
            ) && meaning::type_of(q.cols, x@[i].1) == meaning::type_of(q.cols, y@[i].1) && (
            x@[i].1.says matches Says::Number(s) ==> (y@[i].1.says matches Says::Number(t) && s@
                == t@)) && (x@[i].1.says is Number <==> y@[i].1.says is Number)),
        a.says matches Says::List(x) ==> meaning::values_to(q, a, x@.len()) == meaning::values_to(
            q,
            b,
            x@.len(),
        ),
    ensures
        meaning::value(q, a) == meaning::value(q, b),
        meaning::type_of(q.cols, a) == meaning::type_of(q.cols, b),
        meaning::operand_name(q.cols, a) == meaning::operand_name(q.cols, b),
        a.says is Number <==> b.says is Number,
        a.says matches Says::Number(s) ==> (b.says matches Says::Number(t) && s@ == t@),
{
    match (a.says, b.says) {
        (Says::List(x), Says::List(y)) => {
            let left = meaning::values_to(q, a, x@.len());
            let right = meaning::values_to(q, b, y@.len());
            assert(meaning::list_value(x@, left) =~= meaning::list_value(y@, right)) by {
                assert(Seq::new(
                    x@.len(),
                    |i: int|
                        if x@[i].0 {
                            match x@[i].1.says {
                                Says::Number(s) => meaning::written_number(s@, true),
                                _ => Value::Missing,
                            }
                        } else {
                            left[i]
                        },
                ) =~= Seq::new(
                    y@.len(),
                    |i: int|
                        if y@[i].0 {
                            match y@[i].1.says {
                                Says::Number(s) => meaning::written_number(s@, true),
                                _ => Value::Missing,
                            }
                        } else {
                            right[i]
                        },
                ));
            }
            if x@.len() > 0 {
                assert(meaning::type_of(q.cols, x@[0].1) == meaning::type_of(q.cols, y@[0].1));
            }
        },
        _ => {},
    }
}

/// Two chains whose steps give the same.
#[verifier::spinoff_prover]
proof fn lemma_same_chained(q: Asked, a: Expr, b: Expr)
    requires
        alike_parts(a, b),
        repeatable(a),
        a.says matches Says::Chain(x, r) && b.says matches Says::Chain(y, s) && meaning::value(
            q,
            *x,
        ) == meaning::value(q, *y) && meaning::type_of(q.cols, *x) == meaning::type_of(q.cols, *y)
            && meaning::operand_name(q.cols, *x) == meaning::operand_name(q.cols, *y) && (
        x.says is Number <==> y.says is Number) && (x.says matches Says::Number(m) ==> (
        y.says matches Says::Number(n) && m@ == n@)) && meaning::chain_value(q, a, r@.len())
            == meaning::chain_value(q, b, r@.len()) && meaning::chain_type(q.cols, a, r@.len())
            == meaning::chain_type(q.cols, b, r@.len()),
    ensures
        meaning::value(q, a) == meaning::value(q, b),
        meaning::type_of(q.cols, a) == meaning::type_of(q.cols, b),
        meaning::operand_name(q.cols, a) == meaning::operand_name(q.cols, b),
        a.says is Number <==> b.says is Number,
        a.says matches Says::Number(s) ==> (b.says matches Says::Number(t) && s@ == t@),
{
}

/// The items of two lists that say the same have the same values.
proof fn lemma_same_parts(q: Asked, a: Expr, b: Expr, n: nat)
    requires
        alike_parts(a, b),
        repeatable(a),
        a.says matches Says::List(items) && n <= items@.len(),
    ensures
        meaning::values_to(q, a, n) == meaning::values_to(q, b, n),
    decreases a, 0nat, n,
{
    if n > 0 {
        lemma_same_parts(q, a, b, (n - 1) as nat);
        match (a.says, b.says) {
            (Says::List(x), Says::List(y)) => {
                lemma_same_value(q, x@[n - 1].1, y@[n - 1].1);
                assert(meaning::value_at(q, a, n - 1) == meaning::value(q, x@[n - 1].1));
                assert(meaning::value_at(q, b, n - 1) == meaning::value(q, y@[n - 1].1));
            },
            _ => {},
        }
    }
}

/// Each step of two chains that say the same gives the same.
proof fn lemma_same_chain(q: Asked, a: Expr, b: Expr, n: nat)
    requires
        alike_parts(a, b),
        repeatable(a),
        a.says matches Says::Chain(_, rest) && n <= rest@.len(),
    ensures
        meaning::chain_value(q, a, n) == meaning::chain_value(q, b, n),
        meaning::chain_type(q.cols, a, n) == meaning::chain_type(q.cols, b, n),
    decreases a, 0nat, n,
{
    match (a.says, b.says) {
        (Says::Chain(first, r), Says::Chain(other, t)) => {
            lemma_same_value(q, *first, *other);
            if n > 0 {
                lemma_same_chain(q, a, b, (n - 1) as nat);
                assert(r@[n - 1].0 == t@[n - 1].0);
                lemma_same_value(q, r@[n - 1].1, t@[n - 1].1);
                assert forall|i: int| 0 <= i < r@.len() implies alike_parts(
                    (#[trigger] r@[i]).1,
                    t@[i].1,
                ) && repeatable(r@[i].1) by {}
                lemma_same_unsigned_after(*first, r@, *other, t@, n);
            }
        },
        _ => {},
    }
}

} // verus!
/// Whether two expressions of the query `text` are the same but for where they
/// are written: they say the same, part by part, with each column by its exact
/// name. A part whose tree does not hold all it says is the same as its copy
/// where both are written the same: a parameter with a name or a number, a name
/// with one in it, the options of a call, a query after `IN`. Tuples after
/// `IN`, what is too deep and what did not parse are the same as none.
#[verus_spec(r =>
    ensures
        r ==> alike_parts(*a, *b),
    decreases a,
)]
pub(super) fn same(text: &str, a: &Expr, b: &Expr) -> bool {
    match (&a.says, &b.says) {
        (Says::Null, Says::Null) | (Says::Star, Says::Star) => true,
        (Says::Bool(a), Says::Bool(b)) => *a == *b,
        // The units of a span, and the `e` of a number, are of either case.
        (Says::Number(a), Says::Number(b)) => any_case(a, b),
        (Says::Interval(a, unit), Says::Interval(b, other)) => *a == *b && any_case(unit, other),
        (Says::Text(Some(a)), Says::Text(Some(b))) | (Says::Name(Some(a)), Says::Name(Some(b))) => {
            *a == *b
        }
        (Says::Minus(a), Says::Minus(b)) | (Says::Not(a), Says::Not(b)) => same(text, a, b),
        (Says::List(a), Says::List(b)) => same_items(text, a, b),
        (Says::Chain(a, rest), Says::Chain(b, others)) => {
            same(text, a, b) && same_chain(text, rest, others)
        }
        (Says::Cast(a, to), Says::Cast(b, other)) => *to == *other && same(text, a, b),
        (Says::Call(a), Says::Call(b)) => a.name == b.name && same_each(text, &a.args, &b.args),
        (Says::All(a), Says::All(b)) | (Says::Any(a), Says::Any(b)) => same_each(text, a, b),
        (Says::Compare(operator, a, b), Says::Compare(other, c, d)) => {
            same_operator(*operator, *other) && same(text, a, c) && same(text, b, d)
        }
        (Says::In(a, not, parts), Says::In(b, other, others)) => {
            *not == *other && same(text, a, b) && same_each(text, parts, others)
        }
        (Says::IsNull(a, not), Says::IsNull(b, other)) => *not == *other && same(text, a, b),
        (Says::Like(a), Says::Like(b)) => {
            a.is_not == b.is_not
                && a.is_regex == b.is_regex
                && same(text, &a.of, &b.of)
                && same_each(text, &a.patterns, &b.patterns)
        }
        (Says::Match(a, b), Says::Match(c, d)) => same(text, a, c) && same(text, b, d),
        (Says::Parameter, Says::Parameter)
        | (Says::Options, Says::Options)
        | (Says::Name(None), Says::Name(None)) => written_same(text, a, a.at, b.at),
        (Says::InQuery(of, not, query), Says::InQuery(other_of, other, others)) => {
            *not == *other && same(text, of, other_of) && written_same(text, a, query.at, others.at)
        }
        _ => false,
    }
}

/// Whether two lists of expressions are the same, place by place.
#[verus_spec(r =>
    ensures
        r ==> a@.len() == b@.len() && forall|i: int|
            0 <= i < a@.len() ==> alike_parts(#[trigger] a@[i], b@[i]),
    decreases a@,
)]
fn same_each(text: &str, a: &[Expr], b: &[Expr]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a@.len(),
            a@.len() == b@.len(),
            forall|j: int| 0 <= j < i ==> alike_parts(#[trigger] a@[j], b@[j]),
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if !same(text, &a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// The same of the items of `[1, -2]`.
#[verus_spec(r =>
    ensures
        r ==> a@.len() == b@.len() && forall|i: int|
            0 <= i < a@.len() ==> a@[i].0 == b@[i].0 && alike_parts((#[trigger] a@[i]).1, b@[i].1),
    decreases a@,
)]
fn same_items(text: &str, a: &[(bool, Expr)], b: &[(bool, Expr)]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a@.len(),
            a@.len() == b@.len(),
            forall|j: int|
                0 <= j < i ==> a@[j].0 == b@[j].0 && alike_parts((#[trigger] a@[j]).1, b@[j].1),
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if a[i].0 != b[i].0 || !same(text, &a[i].1, &b[i].1) {
            return false;
        }
        i += 1;
    }
    true
}

/// The same of the signs and values that follow the first of a chain.
#[verus_spec(r =>
    ensures
        r ==> a@.len() == b@.len() && forall|i: int|
            0 <= i < a@.len() ==> a@[i].0 == b@[i].0 && alike_parts((#[trigger] a@[i]).1, b@[i].1),
    decreases a@,
)]
fn same_chain(text: &str, a: &[(Sign, Expr)], b: &[(Sign, Expr)]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a@.len(),
            a@.len() == b@.len(),
            forall|j: int|
                0 <= j < i ==> a@[j].0 == b@[j].0 && alike_parts((#[trigger] a@[j]).1, b@[j].1),
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if !same_sign(a[i].0, b[i].0) || !same(text, &a[i].1, &b[i].1) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether two signs are one.
#[verus_spec(r =>
    ensures
        r ==> a == b,
)]
fn same_sign(a: Sign, b: Sign) -> bool {
    matches!(
        (a, b),
        (Sign::Plus, Sign::Plus)
            | (Sign::Minus, Sign::Minus)
            | (Sign::Times, Sign::Times)
            | (Sign::Over, Sign::Over)
            | (Sign::Modulo, Sign::Modulo)
    )
}

/// Whether two operators of a comparison are one.
#[verus_spec(r =>
    ensures
        r ==> a == b,
)]
fn same_operator(a: Compare, b: Compare) -> bool {
    matches!(
        (a, b),
        (Compare::Eq, Compare::Eq)
            | (Compare::Ne, Compare::Ne)
            | (Compare::Lt, Compare::Lt)
            | (Compare::Le, Compare::Le)
            | (Compare::Gt, Compare::Gt)
            | (Compare::Ge, Compare::Ge)
    )
}

/// Whether two parts of the query, in the expression `of`, are written the same
/// and have one value: a `?` without a name or a number is another value each
/// time.
// unproved(library): `str::get` and `str::find`.
#[verus_verify(external_body)]
fn written_same(text: &str, of: &Expr, a: ByteSpan, b: ByteSpan) -> bool {
    let (Some(a), Some(b)) = (text.get(a.start..a.end), text.get(b.start..b.end)) else {
        return false;
    };
    a == b && !(of.has_parameter && has_anonymous(a))
}

/// Whether a `?` or `??` stands with no name or number after it. One in a string
/// counts too.
// unproved(library): `str::find` and `str::trim_start_matches`. `written_same` alone reads
// it, of which `same` claims nothing.
fn has_anonymous(written: &str) -> bool {
    let mut rest = written;
    while let Some(at) = rest.find('?') {
        rest = rest.split_at(at).1.trim_start_matches('?');
        if !rest.starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_') {
            return true;
        }
    }
    false
}

/// Whether two texts differ in the case of ASCII letters at most.
#[verus_spec(r =>
    ensures
        r == (fold(Case::Ascii, a@) == fold(Case::Ascii, b@)),
)]
fn any_case(a: &str, b: &str) -> bool {
    lowered(a) == lowered(b)
}

/// A text with the letters from A to Z as those from a to z.
#[verus_spec(r =>
    ensures
        r@ == fold(Case::Ascii, a@),
)]
#[expect(clippy::manual_range_contains, reason = "the form the proof reads")]
pub(super) fn lowered(a: &str) -> String {
    let mut out = String::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == a@,
            out@ =~= fold(Case::Ascii, a@.take(iter.index() as int)),
    ))]
    for c in a.chars() {
        let small = if 'A' <= c && c <= 'Z' {
            (c as u8 + 32) as char
        } else {
            c
        };
        out.push(small);
        proof! { assert(a@.take(iter.index() as int + 1) =~= a@.take(iter.index() as int).push(c)); }
    }
    proof! { assert(a@.take(a@.len() as int) =~= a@); }
    out
}

#[cfg(test)]
mod tests {
    use opentide_esql::reading::{Does, read};

    use super::{any_case, same};

    /// Whether two expressions of one query are the same.
    #[expect(clippy::panic, reason = "a test helper: a panic fails the test")]
    fn alike(a: &str, b: &str) -> bool {
        let text = format!("FROM t | EVAL a = {a}, b = {b}");
        let query = read(&text).expect("it parses").expect("a query");
        let Some(Does::Eval(fields)) = query.main.steps.get(1).map(|step| &step.does) else {
            panic!("no EVAL: {text}");
        };
        same(&text, &fields[0].value, &fields[1].value)
    }

    #[test]
    fn a_part_the_tree_does_not_hold_is_the_same_as_its_copy() {
        for of in [
            "?_tstart",
            "?1",
            "??column",
            "BUCKET(ts, 100, ?_tstart, ?_tend)",
            "MATCH(a, \"b\", {\"boost\": 2})",
            "a IN (FROM u | WHERE b == ?c | KEEP b)",
            "a IN (FROM u | WHERE b == \"?\" | KEEP b)",
        ] {
            assert!(alike(of, of), "{of}");
        }
    }

    #[test]
    fn it_is_no_other_that_is_written_otherwise() {
        for (a, b) in [
            // A column's name has its letter case.
            ("Foo", "foo"),
            ("BUCKET(Foo, 10)", "BUCKET(foo, 10)"),
            ("a::integer", "a::long"),
            ("a - 1", "a + 1"),
            ("a < 1", "a > 1"),
            ("?_tstart", "?_tend"),
            ("??one", "??two"),
            (
                "MATCH(a, \"b\", {\"boost\": 2})",
                "MATCH(a, \"b\", {\"boost\": 3})",
            ),
            ("a IN (FROM u | KEEP b)", "a IN (FROM u | KEEP c)"),
            ("a IN (FROM u | KEEP b)", "a NOT IN (FROM u | KEEP b)"),
            ("a IN (FROM u | KEEP b)", "c IN (FROM u | KEEP b)"),
        ] {
            assert!(!alike(a, b), "{a} and {b}");
        }
    }

    /// A `?` without a name is the next value of the request each time.
    #[test]
    fn an_anonymous_parameter_is_the_same_as_none() {
        for of in [
            "?",
            "ABS(?)",
            "a + ?",
            "BUCKET(ts, 100, ?, ?_tend)",
            "a IN (FROM u | WHERE b == ? | KEEP b)",
        ] {
            assert!(!alike(of, of), "{of}");
        }
    }

    #[test]
    fn a_text_is_itself_in_either_case_of_its_ascii_letters() {
        assert!(any_case("1e5", "1E5"));
        assert!(any_case("Days", "days"));
        assert!(!any_case("é", "É"));
        assert!(!any_case("day", "days"));
    }
}
