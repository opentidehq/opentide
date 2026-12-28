//! Whether two expressions say the same (`says_same`), and what else is read of them to tell
//! whether an `or` is left in a condition.
use opentide_eql::reading::{Calc, Expr, How, Says, Sign};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::meaning::steps::{
    all_same, fields_after, fields_in, fields_of, is_exact, is_literal, is_one_value, is_same_text,
    mirrored, operator_of, same_after, same_in, says_same,
};
#[cfg(verus_keep_ghost)]
use super::super::written::lemma_part_is_smaller;
use super::{same_calc, same_how, same_sign};
use crate::kuery::has_char;
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::parts_of as parts_in;

/// Whether two expressions say the same, wherever each is written.
#[verus_spec(r =>
    ensures
        r == says_same(*a, *b),
    decreases *a,
)]
pub(super) fn says_the_same(a: &Expr, b: &Expr) -> bool {
    match (&a.says, &b.says) {
        (Says::And(of), Says::And(other)) | (Says::Or(of), Says::Or(other)) => {
            of.len() == other.len() && each_says_the_same(of, other)
        }
        (Says::Not(of), Says::Not(other)) => says_the_same(of, other),
        (Says::Compare(left, sign, right), Says::Compare(at_left, at_sign, at_right)) => {
            (same_sign(*at_sign, *sign)
                && says_the_same(left, at_left)
                && says_the_same(right, at_right))
                || (same_sign(*at_sign, turned(*sign))
                    && (literal(left) || literal(right))
                    && says_the_same(left, at_right)
                    && says_the_same(right, at_left))
        }
        (
            Says::Among {
                of,
                negated,
                how,
                values,
            },
            Says::Among {
                of: other,
                negated: turned_down,
                how: written,
                values: others,
            },
        ) => {
            if *turned_down != *negated || !says_the_same(of, other) {
                return false;
            }
            let (one, two) = (one_value(*how, values), one_value(*written, others));
            let as_written = same_how(*written, *how)
                && if one {
                    two && same_text(&values[0], &others[0])
                } else {
                    values.len() == others.len() && each_says_the_same(values, others)
                };
            as_written
                || (one && two && {
                    let operator = operator(*how, &values[0]);
                    operator != 0
                        && operator == self::operator(*written, &others[0])
                        && same_text(&values[0], &others[0])
                })
        }
        (Says::Null, Says::Null) => true,
        (Says::Bool(one), Says::Bool(other)) => *one == *other,
        (Says::Text(one), Says::Text(other)) | (Says::Number(one), Says::Number(other)) => {
            one == other
        }
        (
            Says::Field { name, optional },
            Says::Field {
                name: other,
                optional: second,
            },
        ) => other == name && *second == *optional,
        (
            Says::Signed { minus, of },
            Says::Signed {
                minus: second,
                of: other,
            },
        ) => *second == *minus && says_the_same(of, other),
        (Says::Math(first, rest), Says::Math(other, after)) => {
            says_the_same(first, other)
                && rest.len() == after.len()
                && each_says_the_same_after(rest, after)
        }
        (
            Says::Call { name, folded, args },
            Says::Call {
                name: written,
                folded: second,
                args: others,
            },
        ) => {
            written == name
                && *second == *folded
                && args.len() == others.len()
                && each_says_the_same(args, others)
        }
        _ => false,
    }
}

/// The same of two lists of expressions, place by place.
#[expect(clippy::ptr_arg, reason = "the spec is of the `Vec`")]
#[verus_spec(r =>
    requires
        of@.len() == other@.len(),
    ensures
        r == same_in(*of, *other, of@.len()),
    decreases *of,
)]
fn each_says_the_same(of: &Vec<Expr>, other: &Vec<Expr>) -> bool {
    let mut same = true;
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= of.len() == other.len(),
            same == same_in(*of, *other, n as nat),
        decreases of.len() - n,
    ))]
    while n < of.len() {
        same = same && says_the_same(&of[n], &other[n]);
        n += 1;
    }
    same
}

/// The same for the operands after the first of some arithmetic, and their operators.
#[expect(clippy::ptr_arg, reason = "the spec is of the `Vec`")]
#[verus_spec(r =>
    requires
        of@.len() == other@.len(),
    ensures
        r == same_after(*of, *other, of@.len()),
    decreases *of,
)]
fn each_says_the_same_after(of: &Vec<(Calc, Expr)>, other: &Vec<(Calc, Expr)>) -> bool {
    let mut same = true;
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= of.len() == other.len(),
            same == same_after(*of, *other, n as nat),
        decreases of.len() - n,
    ))]
    while n < of.len() {
        proof! {
            assert(decreases_to!(*of => of@[n as int]));
            assert(decreases_to!(of@[n as int] => of@[n as int].1));
        }
        same = same && same_calc(of[n].0, other[n].0) && says_the_same(&of[n].1, &other[n].1);
        n += 1;
    }
    same
}

/// `<` for `>` and so on.
#[verus_spec(r =>
    ensures
        r == mirrored(sign),
)]
const fn turned(sign: Sign) -> Sign {
    match sign {
        Sign::Lt => Sign::Gt,
        Sign::Le => Sign::Ge,
        Sign::Gt => Sign::Lt,
        Sign::Ge => Sign::Le,
        same => same,
    }
}

/// Whether it is a text, a number or a truth value.
#[verus_spec(r =>
    ensures
        r == is_literal(*e),
)]
const fn literal(e: &Expr) -> bool {
    matches!(e.says, Says::Text(_) | Says::Number(_) | Says::Bool(_))
}

/// Whether two values are the one text.
#[verus_spec(r =>
    ensures
        r == is_same_text(*a, *b),
)]
fn same_text(a: &Expr, b: &Expr) -> bool {
    match (&a.says, &b.says) {
        (Says::Text(one), Says::Text(other)) => one == other,
        _ => false,
    }
}

/// Whether all of some values are the one text.
#[verus_spec(r =>
    ensures
        r == all_same(values@),
)]
pub(super) fn all_one_text(values: &[Expr]) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= values.len(),
            forall|i: int| 0 <= i < n ==> is_same_text(#[trigger] values@[i], values@[0]),
        decreases values.len() - n,
    ))]
    while n < values.len() {
        if !same_text(&values[n], &values[0]) {
            proof! { assert(!is_same_text(values@[n as int], values@[0])); }
            return false;
        }
        n += 1;
    }
    true
}

/// Whether a list says one value, however often.
#[verus_spec(r =>
    ensures
        r == is_one_value(how, values@),
)]
fn one_value(how: How, values: &[Expr]) -> bool {
    !values.is_empty()
        && all_one_text(values)
        && (!(matches!(how, How::Regex | How::RegexFold) && values.len() > 1)
            || exact(&values[0], how))
}

/// Whether a pattern has nothing in it that stands for other text.
#[verus_spec(r =>
    ensures
        r == is_exact(*e, how),
)]
pub(super) fn exact(e: &Expr, how: How) -> bool {
    let Says::Text(text) = &e.says else {
        return false;
    };
    if matches!(how, How::Like) {
        let signs = ['*', '?'];
        proof! { assert(signs@ =~= seq!['*', '?']); }
        has_none_of(text.as_str(), &signs)
    } else {
        let signs = [
            '.', '?', '+', '*', '|', '(', ')', '[', ']', '{', '}', '"', '\\', '#', '@', '&', '<',
            '>', '~',
        ];
        proof! {
            assert(signs@ =~= seq![
                '.', '?', '+', '*', '|', '(', ')', '[', ']', '{', '}', '"', '\\', '#', '@', '&', '<',
                '>', '~',
            ]);
        }
        has_none_of(text.as_str(), &signs)
    }
}

/// Whether a text has none of some characters.
#[verus_spec(r =>
    ensures
        r == (forall|c: char| #[trigger] text@.contains(c) ==> !signs@.contains(c)),
)]
fn has_none_of(text: &str, signs: &[char]) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= signs.len(),
            forall|i: int| 0 <= i < n ==> !text@.contains(#[trigger] signs@[i]),
        decreases signs.len() - n,
    ))]
    while n < signs.len() {
        if has_char(text, signs[n]) {
            proof! { assert(signs@.contains(signs@[n as int])); }
            return false;
        }
        n += 1;
    }
    true
}

/// The one operator two ways of writing can be, for one value; 0 for none.
#[verus_spec(r =>
    ensures
        r as int == operator_of(how, *value),
)]
fn operator(how: How, value: &Expr) -> u8 {
    if matches!(how, How::InFold)
        || (matches!(how, How::LikeFold) && exact(value, How::Like))
        || (matches!(how, How::RegexFold) && exact(value, how))
    {
        1
    } else if matches!(how, How::Is | How::LikeFold) && !exact(value, How::Like) {
        2
    } else {
        0
    }
}

verus! {

/// Lists that are alike are alike in each place.
proof fn lemma_same_in(of: Vec<Expr>, other: Vec<Expr>, n: nat)
    requires
        n <= of@.len() == other@.len(),
    ensures
        same_in(of, other, n) <==> forall|i: int|
            0 <= i < n ==> says_same(#[trigger] of@[i], other@[i]),
    decreases n,
{
    if n > 0 {
        lemma_same_in(of, other, (n - 1) as nat);
        if same_in(of, other, n) {
            assert forall|i: int| 0 <= i < n implies says_same(#[trigger] of@[i], other@[i]) by {}
        }
    }
}

/// The same of the operands of some arithmetic.
proof fn lemma_same_after(of: Vec<(Calc, Expr)>, other: Vec<(Calc, Expr)>, n: nat)
    requires
        n <= of@.len() == other@.len(),
    ensures
        same_after(of, other, n) <==> forall|i: int|
            0 <= i < n ==> (#[trigger] of@[i]).0 == other@[i].0 && says_same(of@[i].1, other@[i].1),
    decreases n,
{
    if n > 0 {
        lemma_same_after(of, other, (n - 1) as nat);
        if same_after(of, other, n) {
            assert forall|i: int| 0 <= i < n implies (#[trigger] of@[i]).0 == other@[i].0
                && says_same(of@[i].1, other@[i].1) by {}
        }
    }
}

/// Lists that are alike are alike the other way round.
proof fn lemma_lists_symmetric(of: Vec<Expr>, other: Vec<Expr>)
    requires
        of@.len() == other@.len(),
        same_in(of, other, of@.len()),
    ensures
        same_in(other, of, of@.len()),
    decreases of, 0nat,
{
    lemma_same_in(of, other, of@.len());
    lemma_same_in(other, of, of@.len());
    assert forall|i: int| 0 <= i < of@.len() implies says_same(#[trigger] other@[i], of@[i]) by {
        assert(says_same(of@[i], other@[i]));
        lemma_symmetric(of@[i], other@[i]);
    }
}

/// What says the same as another says it the other way round too.
pub(super) proof fn lemma_symmetric(a: Expr, b: Expr)
    requires
        says_same(a, b),
    ensures
        says_same(b, a),
    decreases a, 1nat,
{
    match (a.says, b.says) {
        (Says::And(of), Says::And(other)) => {
            lemma_lists_symmetric(of, other);
        },
        (Says::Or(of), Says::Or(other)) => {
            lemma_lists_symmetric(of, other);
        },
        (Says::Not(x), Says::Not(y)) => {
            lemma_symmetric(*x, *y);
        },
        (Says::Compare(left, sign, right), Says::Compare(l, s, r)) => {
            if s == sign && says_same(*left, *l) && says_same(*right, *r) {
                lemma_symmetric(*left, *l);
                lemma_symmetric(*right, *r);
            } else {
                lemma_symmetric(*left, *r);
                lemma_symmetric(*right, *l);
            }
        },
        (
            Says::Among { of, negated, how, values },
            Says::Among { of: o, negated: n, how: h, values: v },
        ) => {
            lemma_symmetric(*of, *o);
            if h == how && !is_one_value(how, values@) && values@.len() == v@.len() && same_in(
                values,
                v,
                values@.len(),
            ) {
                lemma_lists_symmetric(values, v);
                lemma_one_value_alike(how, values, v);
            }
        },
        (Says::Signed { of, .. }, Says::Signed { of: o, .. }) => {
            lemma_symmetric(*of, *o);
        },
        (Says::Math(first, rest), Says::Math(f, r)) => {
            lemma_symmetric(*first, *f);
            lemma_same_after(rest, r, rest@.len());
            lemma_same_after(r, rest, rest@.len());
            assert forall|i: int| 0 <= i < rest@.len() implies (#[trigger] r@[i]).0 == rest@[i].0
                && says_same(r@[i].1, rest@[i].1) by {
                assert(rest@[i].0 == r@[i].0 && says_same(rest@[i].1, r@[i].1));
                assert(decreases_to!(rest => rest@[i]));
                lemma_symmetric(rest@[i].1, r@[i].1);
            }
        },
        (Says::Call { args, .. }, Says::Call { args: other, .. }) => {
            lemma_lists_symmetric(args, other);
        },
        _ => {},
    }
}

/// Two lists that are alike place by place say one value together.
proof fn lemma_one_value_alike(how: How, values: Vec<Expr>, other: Vec<Expr>)
    requires
        values@.len() == other@.len(),
        same_in(values, other, values@.len()),
    ensures
        is_one_value(how, values@) == is_one_value(how, other@),
{
    lemma_same_in(values, other, values@.len());
    if values@.len() > 0 {
        assert(says_same(values@[0], other@[0]));
        if all_same(values@) {
            assert forall|i: int| 0 <= i < other@.len() implies is_same_text(
                #[trigger] other@[i],
                other@[0],
            ) by {
                assert(says_same(values@[i], other@[i]));
                assert(is_same_text(values@[i], values@[0]));
            }
        }
        if all_same(other@) {
            assert forall|i: int| 0 <= i < values@.len() implies is_same_text(
                #[trigger] values@[i],
                values@[0],
            ) by {
                assert(says_same(values@[i], other@[i]));
                assert(is_same_text(other@[i], other@[0]));
                assert(says_same(values@[0], other@[0]));
            }
        }
    }
}

/// Lists that are alike with a third are alike with each other.
proof fn lemma_lists_transitive(a: Vec<Expr>, b: Vec<Expr>, c: Vec<Expr>)
    requires
        a@.len() == b@.len() == c@.len(),
        same_in(a, b, a@.len()),
        same_in(b, c, a@.len()),
    ensures
        same_in(a, c, a@.len()),
    decreases a, 0nat,
{
    lemma_same_in(a, b, a@.len());
    lemma_same_in(b, c, a@.len());
    lemma_same_in(a, c, a@.len());
    assert forall|i: int| 0 <= i < a@.len() implies says_same(#[trigger] a@[i], c@[i]) by {
        assert(says_same(a@[i], b@[i]));
        assert(says_same(b@[i], c@[i]));
        lemma_transitive(a@[i], b@[i], c@[i]);
    }
}

/// What says the same as what says the same as a third says the same as that.
pub(super) proof fn lemma_transitive(a: Expr, b: Expr, c: Expr)
    requires
        says_same(a, b),
        says_same(b, c),
    ensures
        says_same(a, c),
    decreases a, 1nat,
{
    match (a.says, b.says, c.says) {
        (Says::And(x), Says::And(y), Says::And(z)) => {
            lemma_lists_transitive(x, y, z);
        },
        (Says::Or(x), Says::Or(y), Says::Or(z)) => {
            lemma_lists_transitive(x, y, z);
        },
        (Says::Not(x), Says::Not(y), Says::Not(z)) => {
            lemma_transitive(*x, *y, *z);
        },
        (Says::Compare(left, sign, right), Says::Compare(l, s, r), Says::Compare(l2, s2, r2)) => {
            let first = s == sign && says_same(*left, *l) && says_same(*right, *r);
            let second = s2 == s && says_same(*l, *l2) && says_same(*r, *r2);
            if first && second {
                lemma_transitive(*left, *l, *l2);
                lemma_transitive(*right, *r, *r2);
            } else if first {
                lemma_transitive(*left, *l, *r2);
                lemma_transitive(*right, *r, *l2);
            } else if second {
                lemma_transitive(*left, *r, *r2);
                lemma_transitive(*right, *l, *l2);
            } else {
                lemma_transitive(*left, *r, *l2);
                lemma_transitive(*right, *l, *r2);
            }
        },
        (
            Says::Among { of, negated, how, values },
            Says::Among { of: o, negated: n, how: h, values: v },
            Says::Among { of: o2, negated: n2, how: h2, values: v2 },
        ) => {
            lemma_transitive(*of, *o, *o2);
            if !is_one_value(how, values@) {
                assert(h == how && values@.len() == v@.len() && same_in(values, v, values@.len()));
                lemma_one_value_alike(how, values, v);
                assert(h2 == h && v@.len() == v2@.len() && same_in(v, v2, v@.len()));
                lemma_lists_transitive(values, v, v2);
            }
        },
        (Says::Signed { of: x, .. }, Says::Signed { of: y, .. }, Says::Signed { of: z, .. }) => {
            lemma_transitive(*x, *y, *z);
        },
        (Says::Math(first, rest), Says::Math(f, r), Says::Math(f2, r2)) => {
            lemma_transitive(*first, *f, *f2);
            lemma_same_after(rest, r, rest@.len());
            lemma_same_after(r, r2, rest@.len());
            lemma_same_after(rest, r2, rest@.len());
            assert forall|i: int| 0 <= i < rest@.len() implies (#[trigger] rest@[i]).0 == r2@[i].0
                && says_same(rest@[i].1, r2@[i].1) by {
                assert(rest@[i].0 == r@[i].0 && says_same(rest@[i].1, r@[i].1));
                assert(r@[i].0 == r2@[i].0 && says_same(r@[i].1, r2@[i].1));
                assert(decreases_to!(rest => rest@[i]));
                lemma_transitive(rest@[i].1, r@[i].1, r2@[i].1);
            }
        },
        (Says::Call { args: x, .. }, Says::Call { args: y, .. }, Says::Call { args: z, .. }) => {
            lemma_lists_transitive(x, y, z);
        },
        _ => {},
    }
}

/// What says the same names as many fields.
pub(super) proof fn lemma_same_fields(a: Expr, b: Expr)
    requires
        says_same(a, b),
    ensures
        fields_of(a).len() == fields_of(b).len(),
    decreases a, 1nat,
{
    match (a.says, b.says) {
        (Says::And(of), Says::And(other)) => {
            lemma_same_fields_in(of, other, of@.len());
        },
        (Says::Or(of), Says::Or(other)) => {
            lemma_same_fields_in(of, other, of@.len());
        },
        (Says::Not(x), Says::Not(y)) => {
            lemma_same_fields(*x, *y);
        },
        (Says::Compare(left, sign, right), Says::Compare(l, s, r)) => {
            if s == sign && says_same(*left, *l) && says_same(*right, *r) {
                lemma_same_fields(*left, *l);
                lemma_same_fields(*right, *r);
            } else {
                lemma_same_fields(*left, *r);
                lemma_same_fields(*right, *l);
            }
        },
        (
            Says::Among { of, negated, how, values },
            Says::Among { of: o, negated: n, how: h, values: v },
        ) => {
            lemma_same_fields(*of, *o);
            if is_one_value(how, values@) && is_one_value(h, v@) {
                lemma_texts_name_none(values, values@.len());
                lemma_texts_name_none(v, v@.len());
            } else {
                assert(h == how && values@.len() == v@.len() && same_in(values, v, values@.len()));
                lemma_same_fields_in(values, v, values@.len());
            }
        },
        (Says::Signed { of, .. }, Says::Signed { of: o, .. }) => {
            lemma_same_fields(*of, *o);
        },
        (Says::Math(first, rest), Says::Math(f, r)) => {
            lemma_same_fields(*first, *f);
            lemma_same_fields_after(rest, r, rest@.len());
        },
        (Says::Call { args, .. }, Says::Call { args: other, .. }) => {
            lemma_same_fields_in(args, other, args@.len());
        },
        _ => {},
    }
}

/// The same of the first `n` of two lists that are alike.
proof fn lemma_same_fields_in(of: Vec<Expr>, other: Vec<Expr>, n: nat)
    requires
        of@.len() == other@.len(),
        n <= of@.len(),
        same_in(of, other, n),
    ensures
        fields_in(of, n).len() == fields_in(other, n).len(),
    decreases of, n,
{
    if n > 0 {
        lemma_same_fields_in(of, other, (n - 1) as nat);
        lemma_same_fields(of@[n - 1], other@[n - 1]);
    }
}

/// The same of the operands of some arithmetic.
proof fn lemma_same_fields_after(of: Vec<(Calc, Expr)>, other: Vec<(Calc, Expr)>, n: nat)
    requires
        of@.len() == other@.len(),
        n <= of@.len(),
        same_after(of, other, n),
    ensures
        fields_after(of, n).len() == fields_after(other, n).len(),
    decreases of, n,
{
    if n > 0 {
        lemma_same_fields_after(of, other, (n - 1) as nat);
        assert(decreases_to!(of => of@[n - 1]));
        lemma_same_fields(of@[n - 1].1, other@[n - 1].1);
    }
}

/// Texts name no field.
proof fn lemma_texts_name_none(values: Vec<Expr>, n: nat)
    requires
        all_same(values@),
        n <= values@.len(),
    ensures
        fields_in(values, n).len() == 0,
    decreases n,
{
    if n > 0 {
        lemma_texts_name_none(values, (n - 1) as nat);
        assert(is_same_text(values@[n - 1], values@[0]));
        assert(fields_of(values@[n - 1]).len() == 0);
    }
}

} // verus!
