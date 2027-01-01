//! Only a plain `real` has its shape: what every way through the tree reads.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::shapes::*;
#[cfg(verus_keep_ghost)]
use super::shapes_plain::*;
#[cfg(verus_keep_ghost)]
use super::shapes_real::*;
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// A group leads no further than what is in it.
proof fn lemma_group_from(number: Option<nat>, a: Tree, s: Text, st: State, y: State) -> (x: State)
    requires
        leads(Tree::Group(number, Box::new(a)), s, st, y),
    ensures
        leads(a, s, st, x),
        x.at == y.at,
{
    match number {
        Some(n) => {
            let then = and_hold(n, st.at);
            let x = lemma_each_from(outcomes(a, s, st), then, y);
            assert(then(x) == seq![holding(x, n, st.at)]);
            assert(y == holding(x, n, st.at));
            x
        },
        None => y,
    }
}

/// `?` takes its item once or not at all.
proof fn lemma_maybe_from(a: Tree, s: Text, st: State, y: State)
    requires
        leads(maybe(a), s, st, y),
    ensures
        y == st || leads(a, s, st, y),
{
    let go = and_go_on(a, s, 0, Some(1nat), false, true, false, st.at);
    let all = passes(a, s, 0, Some(1nat), false, true, false, st);
    assert(outcomes(maybe(a), s, st) == all);
    let on = each(outcomes(a, s, st), go);
    assert(all == on + seq![st]);
    let k = choose|k: int| 0 <= k < all.len() && #[trigger] all[k] == y;
    if k < on.len() {
        assert(on[k] == y);
        let x = lemma_each_from(outcomes(a, s, st), go, y);
        assert(less(Some(0nat)) == Some(0nat));
        assert(less(Some(1nat)) == Some(0nat));
        assert(go(x) == behind_pass(a, s, 0, Some(1nat), false, true, false, st.at, x));
        assert(go(x) == seq![x]);
        assert(y == x);
    }
}

/// The mantissa reads a plain one, which starts with a digit or a `.`.
proof fn lemma_mantissa_from(s: Text, st: State, y: State)
    requires
        st.at <= s.len(),
        leads(mantissa(), s, st, y),
    ensures
        st.at < y.at <= s.len(),
        is_decimal_digit(s[st.at as int]) || s[st.at as int] == '.',
        plain_mantissa(s.subrange(st.at as int, y.at as int)),
{
    lemma_either_from(no_dot(), with_dot(), s, st, y);
    if leads(no_dot(), s, st, y) {
        let z = lemma_row_from(digits_of(1, 15), Tree::Empty, s, st, y);
        let n = lemma_digits_from(1, 15, s, st, z);
        lemma_empty_from(s, z, y);
        let t = s.subrange(st.at as int, y.at as int);
        assert forall|k: int| 0 <= k < t.len() implies is_decimal_digit(#[trigger] t[k]) by {
            assert(t[k] == s[st.at + k]);
        }
        assert(is_decimal_digit(s[st.at as int]));
        assert(digit_run(t));
    } else {
        lemma_with_dot_from(s, st, y);
    }
}

proof fn lemma_with_dot_from(s: Text, st: State, y: State)
    requires
        st.at <= s.len(),
        leads(with_dot(), s, st, y),
    ensures
        st.at < y.at <= s.len(),
        is_decimal_digit(s[st.at as int]) || s[st.at as int] == '.',
        plain_mantissa(s.subrange(st.at as int, y.at as int)),
{
    let dot = one('.', Case::Exact);
    let a = lemma_row_from(digits_of(0, 15), before(dot, no_dot()), s, st, y);
    let d = lemma_digits_from(0, 15, s, st, a);
    let b = lemma_row_from(dot, no_dot(), s, a, y);
    lemma_char_from('.', s, a, b);
    let c = lemma_row_from(digits_of(1, 15), Tree::Empty, s, b, y);
    let m = lemma_digits_from(1, 15, s, b, c);
    lemma_empty_from(s, c, y);
    let t = s.subrange(st.at as int, y.at as int);
    assert(t.len() == d + 1 + m);
    assert(t[d as int] == '.');
    assert forall|k: int| 0 <= k < d implies is_decimal_digit(#[trigger] t[k]) by {
        assert(t[k] == s[st.at + k]);
    }
    let behind = t.skip(d + 1int);
    assert forall|k: int| 0 <= k < behind.len() implies is_decimal_digit(#[trigger] behind[k]) by {
        assert(behind[k] == s[b.at + k]);
    }
    assert(digit_run(behind));
    if d > 0 {
        assert(is_decimal_digit(s[st.at as int]));
    }
}

/// `[-+][0-9]{1,2}` or `[0-9]{2}` behind an `e`, up to the end of the text.
proof fn lemma_power_from(s: Text, st: State, y: State)
    requires
        st.at < s.len(),
        s[st.at as int] == 'e' || s[st.at as int] == 'E',
        y.at == s.len(),
        leads(power(), s, moved(st, 1), y),
    ensures
        plain_exponent(s.skip(st.at as int)),
{
    let x = moved(st, 1);
    let t = s.skip(st.at as int);
    assert(t[0] == s[st.at as int]);
    lemma_either_from(signed(), two(), s, x, y);
    if leads(signed(), s, x, y) {
        let sign = Tree::One(sign_class(), false);
        let a = lemma_row_from(sign, before(digits_of(1, 2), Tree::Empty), s, x, y);
        lemma_class_from(sign_class(), s, x, a);
        lemma_takes(s[x.at as int]);
        let b = lemma_row_from(digits_of(1, 2), Tree::Empty, s, a, y);
        let n = lemma_digits_from(1, 2, s, a, b);
        lemma_empty_from(s, b, y);
        assert(t[1] == s[x.at as int]);
        let digits = t.skip(2);
        assert(digits.len() == n);
        assert forall|k: int| 0 <= k < digits.len() implies is_decimal_digit(
            #[trigger] digits[k],
        ) by {
            assert(digits[k] == s[a.at + k]);
        }
    } else {
        let b = lemma_row_from(digits_of(2, 2), Tree::Empty, s, x, y);
        let n = lemma_digits_from(2, 2, s, x, b);
        lemma_empty_from(s, b, y);
        assert(is_decimal_digit(s[x.at as int]));
        assert(t[1] == s[x.at as int]);
        let digits = t.skip(1);
        assert(digits.len() == 2);
        assert forall|k: int| 0 <= k < digits.len() implies is_decimal_digit(
            #[trigger] digits[k],
        ) by {
            assert(digits[k] == s[x.at + k]);
        }
    }
}

/// The group of the exponent, up to the end of the text.
proof fn lemma_exponent_from(third: Option<nat>, s: Text, st: State, y: State)
    requires
        st.at <= s.len(),
        y.at == s.len(),
        leads(exponent(third), s, st, y),
    ensures
        st.at < s.len(),
        plain_exponent(s.skip(st.at as int)),
{
    let e = Tree::One(e_class(), false);
    let group = Tree::Group(third, Box::new(power()));
    let a = lemma_row_from(e, before(group, Tree::Empty), s, st, y);
    lemma_class_from(e_class(), s, st, a);
    lemma_pair_takes('e', 'E', s[st.at as int]);
    assert(e_class() =~= pair_class('e', 'E'));
    let b = lemma_row_from(group, Tree::Empty, s, a, y);
    lemma_empty_from(s, b, y);
    let c = lemma_group_from(third, power(), s, a, b);
    lemma_power_from(s, st, c);
}

/// Every way through the tree reads a plain `real`.
pub(super) proof fn lemma_real_read_text(
    first: Option<nat>,
    second: Option<nat>,
    third: Option<nat>,
    s: Text,
    st: State,
    y: State,
)
    requires
        st.at == 0,
        leads(real_shaped(first, second, third), s, st, y),
    ensures
        plain_real(s),
{
    let group = Tree::Group(first, Box::new(mantissa()));
    let optional = skippable(second, third);
    let x = lemma_row_from(maybe_sign(), before(group, before(optional, ending())), s, st, y);
    lemma_sign_from(s, st, x);
    let z = lemma_row_from(group, before(optional, ending()), s, x, y);
    let m = lemma_group_from(first, mantissa(), s, x, z);
    lemma_mantissa_from(s, x, m);
    let w = lemma_row_from(optional, ending(), s, z, y);
    lemma_end_from(s, w, y);
    let u = without_sign(s);
    assert(u =~= s.skip(x.at as int));
    let cut = z.at - x.at;
    assert(u.take(cut) =~= s.subrange(x.at as int, z.at as int));
    let power_group = Tree::Group(second, Box::new(exponent(third)));
    lemma_maybe_from(power_group, s, z, w);
    if w == z {
        assert(u.take(cut) =~= u);
    } else {
        let v = lemma_group_from(second, exponent(third), s, z, w);
        lemma_exponent_from(third, s, z, v);
        assert(u.skip(cut) =~= s.skip(z.at as int));
        assert(plain_mantissa(u.take(cut)) && plain_exponent(u.skip(cut)));
    }
}

} // verus!
