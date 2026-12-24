//! Whole numbers from others, and rounding to so many digits (specs/mir.md,
//! "Functions").

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::number as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::two_to;
use opentide_semantics::words::{Fraction, Half, Whole};

use crate::arithmetic::{duration, int, multiplied, operand};
use crate::big::Big;
use crate::leftover::leftover;
#[cfg(verus_keep_ghost)]
use crate::nearest::lemma_nearest_times;
use crate::numeral::number;
use crate::ratio::{
    Ratio, Signed, as_int, down, fitting, fraction, lowered, real_value, rounded, signed,
    towards_zero,
};
#[cfg(verus_keep_ghost)]
use crate::ratio::{ratio_of, signed_of};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::value_of;

/// The size of a number or a duration.
#[verus_spec(r =>
    ensures
        value_of(r) == formal::absolute(value_of(*v)),
)]
pub fn absolute(v: &Value) -> Value {
    match operand(v) {
        Some(Value::Int(n)) => int(size_of(n)),
        Some(Value::Duration(n)) => duration(size_of(n)),
        Some(Value::Real(bits)) => {
            let of = fraction(&Value::Real(bits));
            let below = of.top.is_below();
            let top = if below { of.top.turned() } else { of.top };
            real_value(&top, &of.under)
        }
        _ => Value::Missing,
    }
}

/// A whole number without its sign, when it fits an `int`.
#[verus_spec(r =>
    ensures
        match r {
            Some(m) => m == if n < 0 { -n } else { n as int },
            None => !fits(if n < 0 { -n } else { n as int }),
        },
)]
fn size_of(n: i64) -> Option<i64> {
    let n = i128::from(n);
    fitting(if n < 0 { -n } else { n })
}

/// "`fraction` says what an `int` does with one."
#[verus_spec(r =>
    requires
        of.under.is() > 0,
    ensures
        value_of(r) == formal::cut_ratio(ratio_of(*of).0, ratio_of(*of).1, how),
)]
pub(crate) fn cut(of: &Ratio, how: Fraction) -> Value {
    int(match how {
        Fraction::Cut => towards_zero(&of.top, &of.under),
        Fraction::Floor => down(&of.top, &of.under),
        Fraction::Round => rounded(&of.top, &of.under, Half::Away),
        Fraction::Missing => exactly(of),
    })
}

/// The whole number a fraction is, when it is one and fits an `int`.
#[verus_spec(r =>
    requires
        of.under.is() > 0,
    ensures
        ({
            let (n, d) = ratio_of(*of);
            match r {
                Some(m) => n % d == 0 && m == n / d,
                None => !(n % d == 0 && fits(n / d)),
            }
        }),
)]
fn exactly(of: &Ratio) -> Option<i64> {
    let (low, rest) = lowered(&of.top, &of.under)?;
    proof! {
        let (n, d) = ratio_of(*of);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, d);
        assert(d * (n / d) == (n / d) * d) by (nonlinear_arith);
    }
    if matches!(rest.cmp(&Big::of(0)), Ordering::Equal) {
        fitting(low)
    } else {
        None
    }
}

/// The whole number a value is, when it is one.
#[verus_spec(r =>
    ensures
        match r {
            Some(m) => formal::whole(value_of(*v)) == Some(m as int),
            None => formal::whole(value_of(*v)) is None,
        },
)]
pub(crate) fn whole(v: &Value) -> Option<i64> {
    let v = number(v)?;
    exactly(&fraction(&v))
}

/// The greatest whole number at most a value.
#[verus_spec(r =>
    ensures
        value_of(r) == match formal::number(value_of(*v)) {
            Some(v) => formal::cut_to_int(v, Fraction::Floor),
            None => value_of(Value::Missing),
        },
)]
pub fn floor(v: &Value) -> Value {
    match number(v) {
        Some(v) => cut(&fraction(&v), Fraction::Floor),
        None => Value::Missing,
    }
}

/// The least whole number at least a value.
#[verus_spec(r =>
    ensures
        value_of(r) == match formal::number(value_of(*v)) {
            Some(v) => formal::int_value(-formal::down(-formal::fraction(v).0, formal::fraction(v).1)),
            None => value_of(Value::Missing),
        },
)]
pub fn ceil(v: &Value) -> Value {
    let Some(v) = number(v) else {
        return Value::Missing;
    };
    let of = fraction(&v);
    match lowered(&of.top.turned(), &of.under) {
        Some((low, _)) => int(fitting(-low)),
        None => Value::Missing,
    }
}

verus! {

/// Whether two values are numbers, so that a power may be of them.
pub open(crate) spec fn both_numbers(a: Value, b: Value) -> bool {
    formal::number(value_of(a)) is Some && formal::number(value_of(b)) is Some
}

/// A power that does not fit an `int` never does again.
proof fn lemma_away(x: int, y: nat, more: nat)
    requires
        x >= 2 || x <= -2,
        !fits(vstd::arithmetic::power::pow(x, y)),
        y <= more,
    ensures
        !fits(vstd::arithmetic::power::pow(x, more)),
    decreases more - y,
{
    reveal(vstd::arithmetic::power::pow);
    if y < more {
        let done = vstd::arithmetic::power::pow(x, y);
        assert(x * done >= 2 * 0x8000_0000_0000_0000 || x * done <= -2 * 0x8000_0000_0000_0000)
            by (nonlinear_arith)
            requires
                x >= 2 || x <= -2,
                done >= 0x8000_0000_0000_0000 || done < -0x8000_0000_0000_0000,
        ;
        assert(vstd::arithmetic::power::pow(x, y + 1) == x * done);
        lemma_away(x, y + 1, more);
    }
}

/// The powers of 0, 1 and -1.
proof fn lemma_small(x: int, y: nat)
    requires
        -1 <= x <= 1,
    ensures
        vstd::arithmetic::power::pow(x, y) == if y == 0 || x == 1 {
            1int
        } else if x == 0 {
            0
        } else if y % 2 == 0 {
            1
        } else {
            -1
        },
    decreases y,
{
    reveal(vstd::arithmetic::power::pow);
    if y > 0 {
        lemma_small(x, (y - 1) as nat);
        let less = vstd::arithmetic::power::pow(x, (y - 1) as nat);
        assert(vstd::arithmetic::power::pow(x, y) == x * less);
        assert(x * less == if x == 1 {
            less
        } else if x == 0 {
            0
        } else {
            -less
        }) by (nonlinear_arith)
            requires
                -1 <= x <= 1,
        ;
    }
}

} // verus!

/// A power of a whole number, when it fits an `int`.
#[verus_spec(r =>
    requires
        y >= 0,
    ensures
        match r {
            Some(m) => m == vstd::arithmetic::power::pow(x as int, y as nat),
            None => !fits(vstd::arithmetic::power::pow(x as int, y as nat)),
        },
)]
#[expect(
    clippy::question_mark,
    reason = "the proof of `None` stands where it is returned"
)]
fn raised(x: i64, y: i64) -> Option<i64> {
    proof! { reveal(vstd::arithmetic::power::pow); }
    if x == 0 || x == 1 || x == -1 {
        proof! { lemma_small(x as int, y as nat); }
        return Some(if y == 0 || x == 1 {
            1
        } else if x == 0 {
            0
        } else if y % 2 == 0 {
            1
        } else {
            -1
        });
    }
    let mut out: i64 = 1;
    let mut i: i64 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= y,
            x >= 2 || x <= -2,
            out == vstd::arithmetic::power::pow(x as int, i as nat),
        decreases y - i,
    ))]
    while i < y {
        proof! {
            reveal(vstd::arithmetic::power::pow);
            assert(vstd::arithmetic::power::pow(x as int, (i + 1) as nat) == x * out);
        }
        let Some(more) = multiplied(x, out) else {
            proof! { lemma_away(x as int, (i + 1) as nat, y as nat); }
            return None;
        };
        out = more;
        i += 1;
    }
    Some(out)
}

/// The power of an `int` to an `int` that is not negative; `None` for others,
/// which no whole number gives.
#[verus_spec(r =>
    ensures
        r matches Some(r) ==> value_of(r) == formal::power(value_of(*a), value_of(*b)),
        r is None ==> both_numbers(*a, *b),
)]
pub fn power(a: &Value, b: &Value) -> Option<Value> {
    let (Some(x), Some(y)) = (number(a), number(b)) else {
        return Some(Value::Missing);
    };
    match (&x, &y) {
        (Value::Int(x), Value::Int(y)) if *y >= 0 => Some(int(raised(*x, *y))),
        _ => None,
    }
}

verus! {

/// 10 times a power of it, and how two compare.
pub(crate) proof fn lemma_tens(i: nat, k: nat)
    requires
        i <= k,
    ensures
        0 < formal::ten_to(i) <= formal::ten_to(k),
    decreases k,
{
    if i < k {
        lemma_tens(i, (k - 1) as nat);
    } else if k > 0 {
        lemma_tens((k - 1) as nat, (k - 1) as nat);
    }
}

/// A power of 10 is a multiple of the same power of 2.
pub(crate) proof fn lemma_even(j: nat, k: nat) -> (c: nat)
    requires
        j <= k,
    ensures
        c > 0,
        formal::ten_to(k) == c * two_to(j),
    decreases j,
{
    if j == 0 {
        lemma_tens(0, k);
        assert(two_to(0) == 1);
        assert(formal::ten_to(k) * 1 == formal::ten_to(k));
        formal::ten_to(k)
    } else {
        let less = lemma_even((j - 1) as nat, (k - 1) as nat);
        let half = two_to((j - 1) as nat);
        assert(10 * (less * half) == (5 * less) * (2 * half)) by (nonlinear_arith);
        assert(two_to(j) == 2 * half);
        5 * less
    }
}

} // verus!

/// 10 to a power.
#[verus_spec(r =>
    ensures
        r.is() == formal::ten_to(k as nat),
)]
pub(crate) fn tens(k: u32) -> Big {
    let mut out = Big::of(1);
    let mut i: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= k,
            out.is() == formal::ten_to(i as nat),
        decreases k - i,
    ))]
    while i < k {
        out = out.times_digit(10, 0);
        i += 1;
    }
    out
}

verus! {

/// A number rounded to whole ones of a size, from what is left of it.
proof fn lemma_settled(n: int, d: int, half: Half)
    requires
        d > 0,
    ensures
        ({
            let (low, rest) = (formal::down(n, d), n % d);
            let up = 2 * rest > d || 2 * rest == d && match half {
                Half::Up => true,
                Half::Away => n > 0,
                Half::Even => n % (2 * d) >= d,
            };
            &&& 0 <= rest < d
            &&& n - low * d == rest
            &&& formal::rounded(n, d, half) * d == if up {
                n - rest + d
            } else {
                n - rest
            }
        }),
{
    let (low, rest) = (n / d, n % d);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, d);
    vstd::arithmetic::div_mod::lemma_mod_bound(n, d);
    assert(d * low == low * d && (low + 1) * d == low * d + d) by (nonlinear_arith);
    let j = low / 2;
    if low % 2 == 1 {
        assert(low * d == j * (2 * d) + d) by (nonlinear_arith)
            requires
                low == 2 * j + 1,
        ;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(n, 2 * d, j, rest + d);
    } else {
        assert(low * d == j * (2 * d)) by (nonlinear_arith)
            requires
                low == 2 * j,
        ;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(n, 2 * d, j, rest);
    }
}

} // verus!

/// The nearest whole number to a fraction, times the divisor.
#[verus_spec(r =>
    requires
        under.is() > 0,
    ensures
        signed_of(r) == formal::rounded(signed_of(*top), under.is() as int, half) * under.is(),
)]
pub(crate) fn settled(top: &Signed, under: &Big, half: Half) -> Signed {
    let by = Signed {
        minus: false,
        size: under.again(),
    };
    let rest = leftover(top, &by, Whole::Floor);
    proof! {
        lemma_settled(signed_of(*top), under.is() as int, half);
        assert(two_to(1) == 2) by { assert(two_to(0) == 1); }
        assert(rest.size.is() * 2 == 2 * rest.size.is());
    }
    let twice_left = rest.size.doubled(1);
    let low = top.plus(&rest.turned());
    let up = match twice_left.cmp(under) {
        Ordering::Less => false,
        Ordering::Greater => true,
        Ordering::Equal => match half {
            Half::Up => true,
            Half::Away => !top.is_below() && !top.is_zero(),
            Half::Even => {
                let twice = Signed {
                    minus: false,
                    size: under.doubled(1),
                };
                proof! {
                    lemma_settled(signed_of(*top), twice.size.is() as int, half);
                }
                let more = leftover(top, &twice, Whole::Floor);
                !matches!(more.size.cmp(under), Ordering::Less)
            }
        },
    };
    if up { low.plus(&by) } else { low }
}

verus! {

/// A number far below what it is rounded to.
proof fn lemma_nothing(n: int, d: int, half: Half)
    requires
        -d < 2 * n < d,
    ensures
        formal::rounded(n, d, half) == 0,
{
    if n >= 0 {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(n, d, 0, n);
    } else {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(n, d, -1, n + d);
    }
}

/// More digits than a double has change nothing.
proof fn lemma_all_digits(n: int, d: int, scale: int, c: int, half: Half)
    requires
        d > 0,
        c > 0,
        scale == c * d,
    ensures
        formal::real_value(formal::rounded(n * scale, d, half), scale) == formal::real_value(n, d),
{
    assert(n * (c * d) == (n * c) * d) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(n * scale, d, n * c, 0);
    assert((n * c) * d == n * scale);
    lemma_nearest_times(n, d, c);
    assert(d * c == scale) by (nonlinear_arith)
        requires
            scale == c * d,
    ;
}

/// A whole number that does not fit, times one from 1 on.
proof fn lemma_no_fit(q: int, by: int)
    requires
        !fits(q),
        by >= 1,
    ensures
        !fits(q * by),
{
    assert(if q >= 0 {
        q * by >= q
    } else {
        q * by <= q
    }) by (nonlinear_arith)
        requires
            by >= 1,
    ;
}

} // verus!

/// Rounded to whole tens, hundreds and so on.
#[verus_spec(r =>
    requires
        of.under.is() > 0,
    ensures
        ({
            let ((n, d), scale) = (ratio_of(*of), formal::ten_to(k as nat) as int);
            value_of(r) == formal::int_value(formal::rounded(n, d * scale, half) * scale)
        }),
)]
fn round_up_to(of: &Ratio, half: Half, k: u64) -> Value {
    let twice = of.top.size.doubled(1);
    proof! { assert(two_to(1) == 2) by { assert(two_to(0) == 1); } }
    let mut scale = Big::of(1);
    let mut under = of.under.again();
    let mut i: u64 = 0;
    proof! { assert(of.under.is() * 1 == of.under.is()) by (nonlinear_arith); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= k,
            of.under.is() > 0,
            twice.is() == 2 * of.top.size.is(),
            scale.is() == formal::ten_to(i as nat),
            under.is() == of.under.is() * scale.is(),
        decreases k - i,
    ))]
    while i < k {
        if matches!(twice.cmp(&under), Ordering::Less) {
            proof! {
                lemma_tens(i as nat, k as nat);
                let (d, less, all) = (of.under.is() as int, scale.is() as int, formal::ten_to(k as nat) as int);
                assert(d * less <= d * all) by (nonlinear_arith) requires d > 0, less <= all;
                lemma_nothing(signed_of(of.top), d * all, half);
                assert(0 * all == 0);
            }
            return Value::Int(0);
        }
        proof! {
            let (d, less) = (of.under.is(), scale.is());
            assert((d * less) * 10 == d * (10 * less)) by (nonlinear_arith);
        }
        scale = scale.times_digit(10, 0);
        under = under.times_digit(10, 0);
        i += 1;
    }
    proof! {
        lemma_tens(0, k as nat);
        let (d, all) = (of.under.is() as int, scale.is() as int);
        assert(d * all > 0) by (nonlinear_arith) requires d > 0, all > 0;
    }
    let Some(whole) = rounded(&of.top, &under, half) else {
        proof! {
            lemma_no_fit(
                formal::rounded(signed_of(of.top), under.is() as int, half),
                scale.is() as int,
            );
        }
        return Value::Missing;
    };
    int(as_int(&signed(whole).by(&scale)))
}

/// Rounded to so many digits after the point; an `int` unless there are any.
#[verus_spec(r =>
    ensures
        value_of(r) == formal::round(value_of(*v), half, digits as int),
)]
pub fn round(v: &Value, half: Half, digits: i64) -> Value {
    let Some(v) = number(v) else {
        return Value::Missing;
    };
    let of = fraction(&v);
    if digits <= 0 {
        #[expect(
            clippy::cast_possible_truncation,
            clippy::cast_sign_loss,
            reason = "it is from 0 to 2^63"
        )]
        let many = -i128::from(digits) as u64;
        return round_up_to(&of, half, many);
    }
    proof_decl! { let ghost ((n, d), scale) = (ratio_of(of), formal::ten_to(digits as nat) as int); }
    if digits >= 1074 {
        proof! {
            let c = lemma_even(if v is Real { 1074 } else { 0 }, digits as nat);
            assert(two_to(0) == 1);
            lemma_all_digits(n, d, scale, c as int, half);
        }
        return real_value(&of.top, &of.under);
    }
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "0 to 1074"
    )]
    let scale = tens(digits as u32);
    // The rounded number over `scale`, both times the divisor.
    let top = settled(&of.top.by(&scale), &of.under, half);
    proof! {
        lemma_tens(0, digits as nat);
        let (d, all) = (of.under.is() as int, scale.is() as int);
        assert(all * d > 0) by (nonlinear_arith) requires d > 0, all > 0;
        lemma_nearest_times(formal::rounded(n * all, d, half), all, d);
    }
    real_value(&top, &scale.times(&of.under))
}

/// An operation on the bits of two whole numbers.
#[verus_verify]
#[derive(Clone, Copy)]
pub enum Bits {
    /// Those both have.
    And,
    /// Those one has at least.
    Or,
    /// Those only one has.
    Xor,
}

verus! {

/// What it is to the definition.
pub open spec fn bits_of(of: Bits) -> spec_fn(i64, i64) -> i64 {
    match of {
        Bits::And => |x: i64, y: i64| x & y,
        Bits::Or => |x: i64, y: i64| x | y,
        Bits::Xor => |x: i64, y: i64| x ^ y,
    }
}

} // verus!

/// The bits of two whole numbers together; `missing` when one is none.
#[verus_spec(r =>
    ensures
        value_of(r) == opentide_semantics::function::bits(value_of(*a), value_of(*b), bits_of(op)),
)]
pub fn bits(op: Bits, a: &Value, b: &Value) -> Value {
    let (Some(x), Some(y)) = (whole(a), whole(b)) else {
        return Value::Missing;
    };
    Value::Int(match op {
        Bits::And => x & y,
        Bits::Or => x | y,
        Bits::Xor => x ^ y,
    })
}
