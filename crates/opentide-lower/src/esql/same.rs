//! Whether two parts of a query are one expression.
//!
//! What is proved: [`same`] gives `true` only for [`alike_parts`], and two such
//! parts have one value and one type where the first is [`repeatable`]: literals,
//! columns, signs, lists and chains. Of the other parts that is not so: a part
//! whose value is asked of the engine by its text differs by its place, and a
//! span of months keeps the letters of its unit.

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
        (Says::Number(x), Says::Number(y)) => {
            lemma_digits(x@, y@);
        },
        (Says::Minus(x), Says::Minus(y)) => {
            lemma_same_value(q, *x, *y);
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
        (Says::Chain(x, r), Says::Chain(y, s)) => {
            lemma_same_value(q, *x, *y);
            lemma_same_chain(q, a, b, r@.len());
        },
        _ => {},
    }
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
            }
        },
        _ => {},
    }
}

} // verus!
/// Whether two expressions are the same but for where they are written: they
/// say the same, part by part, with each column by its exact name. A part whose
/// tree does not hold all it says is the same as none: a parameter, the options
/// of a call, a query or tuples after `IN`, what is too deep or did not parse.
#[verus_spec(r =>
    ensures
        r ==> alike_parts(*a, *b),
    decreases a,
)]
pub(super) fn same(a: &Expr, b: &Expr) -> bool {
    match (&a.says, &b.says) {
        (Says::Null, Says::Null) | (Says::Star, Says::Star) => true,
        (Says::Bool(a), Says::Bool(b)) => *a == *b,
        // The units of a span, and the `e` of a number, are of either case.
        (Says::Number(a), Says::Number(b)) => any_case(a, b),
        (Says::Interval(a, unit), Says::Interval(b, other)) => *a == *b && any_case(unit, other),
        (Says::Text(Some(a)), Says::Text(Some(b))) | (Says::Name(Some(a)), Says::Name(Some(b))) => {
            *a == *b
        }
        (Says::Minus(a), Says::Minus(b)) | (Says::Not(a), Says::Not(b)) => same(a, b),
        (Says::List(a), Says::List(b)) => same_items(a.as_slice(), b.as_slice()),
        (Says::Chain(a, rest), Says::Chain(b, others)) => {
            same(a, b) && same_chain(rest.as_slice(), others.as_slice())
        }
        (Says::Cast(a, to), Says::Cast(b, other)) => *to == *other && same(a, b),
        (Says::Call(a), Says::Call(b)) => {
            a.name == b.name && same_each(a.args.as_slice(), b.args.as_slice())
        }
        (Says::All(a), Says::All(b)) | (Says::Any(a), Says::Any(b)) => {
            same_each(a.as_slice(), b.as_slice())
        }
        (Says::Compare(operator, a, b), Says::Compare(other, c, d)) => {
            same_operator(*operator, *other) && same(a, c) && same(b, d)
        }
        (Says::In(a, not, parts), Says::In(b, other, others)) => {
            *not == *other && same(a, b) && same_each(parts.as_slice(), others.as_slice())
        }
        (Says::IsNull(a, not), Says::IsNull(b, other)) => *not == *other && same(a, b),
        (Says::Like(a), Says::Like(b)) => {
            a.is_not == b.is_not
                && a.is_regex == b.is_regex
                && same(&a.of, &b.of)
                && same_each(a.patterns.as_slice(), b.patterns.as_slice())
        }
        (Says::Match(a, b), Says::Match(c, d)) => same(a, c) && same(b, d),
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
fn same_each(a: &[Expr], b: &[Expr]) -> bool {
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
        if !same(&a[i], &b[i]) {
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
fn same_items(a: &[(bool, Expr)], b: &[(bool, Expr)]) -> bool {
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
        if a[i].0 != b[i].0 || !same(&a[i].1, &b[i].1) {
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
fn same_chain(a: &[(Sign, Expr)], b: &[(Sign, Expr)]) -> bool {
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
        if !same_sign(a[i].0, b[i].0) || !same(&a[i].1, &b[i].1) {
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

/// Whether two texts differ in the case of ASCII letters at most.
// unproved(library): `str::eq_ignore_ascii_case`.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == (fold(Case::Ascii, a@) == fold(Case::Ascii, b@)),
)]
fn any_case(a: &str, b: &str) -> bool {
    a.eq_ignore_ascii_case(b)
}

#[cfg(test)]
mod tests {
    use super::any_case;

    #[test]
    fn a_text_is_itself_in_either_case_of_its_ascii_letters() {
        assert!(any_case("1e5", "1E5"));
        assert!(any_case("Days", "days"));
        assert!(!any_case("é", "É"));
        assert!(!any_case("day", "days"));
    }
}
