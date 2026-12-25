//! The double nearest to a fraction whose parts fit 128 bits, once the powers of
//! 2 that both hold are left out. It gives none where they don't fit, and then
//! [`crate::nearest`] computes it with numbers of any size.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::sum;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{doublings, fraction, nearest_size, ratio, real_value, rounded};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::two_to;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Half;

use crate::double::taken_apart;
#[cfg(verus_keep_ghost)]
use crate::nearest::{lemma_rounded_times, lemma_skip};
#[cfg(verus_keep_ghost)]
use crate::rules::{lemma_cuts, lemma_grows, lemma_two_to};
#[cfg(verus_keep_ghost)]
use crate::sums::lemma_same_real;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{value_of, values_of};

verus! {

/// The powers of 2 are those of the bit operations.
proof fn lemma_same_powers(n: nat)
    ensures
        two_to(n) == vstd::arithmetic::power2::pow2(n),
    decreases n,
{
    if n == 0 {
        vstd::arithmetic::power2::lemma2_to64();
    } else {
        lemma_same_powers((n - 1) as nat);
        vstd::arithmetic::power2::lemma_pow2_unfold(n);
    }
}

} // verus!

/// A power of 2.
#[verus_spec(r =>
    requires
        k < 128,
    ensures
        r == two_to(k as nat),
)]
fn power(k: u32) -> u128 {
    proof! {
        lemma_same_powers(k as nat);
        lemma_grows(k as nat, 127);
        lemma_cuts();
        lemma_two_to(127, 1);
        assert(two_to(1) == 2) by { assert(two_to(0) == 1); }
        assert(1 * vstd::arithmetic::power2::pow2(k as nat) == vstd::arithmetic::power2::pow2(k as nat));
        vstd::bits::lemma_u128_shl_is_mul(1, k as u128);
    }
    1u128 << k
}

/// Times a power of 2, where it fits.
#[verus_spec(r =>
    ensures
        r matches Some(r) ==> r == n * two_to(k as nat),
)]
fn doubled(n: u128, k: u32) -> Option<u128> {
    if k >= 128 {
        return None;
    }
    let by = power(k);
    proof! { lemma_two_to(k as nat, 0); }
    if n > u128::MAX / by {
        return None;
    }
    proof! {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(u128::MAX as int, by as int);
        vstd::arithmetic::div_mod::lemma_mod_bound(u128::MAX as int, by as int);
        assert(n * by <= u128::MAX) by (nonlinear_arith)
            requires
                n <= u128::MAX as int / by as int,
                u128::MAX as int == by * (u128::MAX as int / by as int) + u128::MAX as int % by as int,
                u128::MAX as int % by as int >= 0,
                by > 0;
    }
    Some(n * by)
}

/// How many binary digits a number has. What uses it checks it.
#[verus_spec(r =>
    ensures
        0 <= r <= 128,
)]
fn length(n: u128) -> i64 {
    #[expect(clippy::cast_possible_truncation, reason = "each is one half")]
    let (high, low) = ((n >> 64) as u64, n as u64);
    let r = if high > 0 {
        128 - i64::from(high.leading_zeros())
    } else {
        64 - i64::from(low.leading_zeros())
    };
    if (0..=128).contains(&r) { r } else { 0 }
}

verus! {

/// What the bits are, from the parts without the powers of 2 that both hold.
proof fn lemma_bits(units: nat, by: nat, p: nat, n: nat, d: nat, c: nat, q: nat, rest: nat)
    requires
        by > 0,
        d > 0,
        c > 0,
        units == n * c,
        by * two_to(p) == d * c,
        n == q * d + rest,
        rest < d,
        q < two_to(53),
        p > 0 ==> q >= two_to(52),
    ensures
        doublings(units, by) == p,
        rounded(units as int, (by * two_to(p)) as int, Half::Even) == q + if 2 * rest > d || (2
            * rest == d && q % 2 == 1) {
            1int
        } else {
            0int
        },
{
    lemma_cuts();
    lemma_two_to(52, 1);
    assert(two_to(1) == 2) by {
        assert(two_to(0) == 1);
    }
    let most = two_to(53);
    let over = by * two_to(p);
    assert(n < most * d) by (nonlinear_arith)
        requires
            n == q * d + rest,
            rest < d,
            q + 1 <= most,
    ;
    assert(units < most * over) by (nonlinear_arith)
        requires
            units == n * c,
            over == d * c,
            n < most * d,
            c > 0,
    ;
    if p > 0 {
        let less = two_to((p - 1) as nat);
        assert(two_to(p) == 2 * less);
        assert(2 * n >= most * d) by (nonlinear_arith)
            requires
                n == q * d + rest,
                2 * q >= most,
                rest >= 0,
                d > 0,
        ;
        assert(units >= most * (by * less)) by (nonlinear_arith)
            requires
                units == n * c,
                by * (2 * less) == d * c,
                2 * n >= most * d,
                c > 0,
        ;
    }
    lemma_skip(units, by, p);
    assert(doublings(units, over) == 0);
    lemma_rounded_times(n as int, d as int, c as int, Half::Even);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        n as int,
        d as int,
        q as int,
        rest as int,
    );
}

/// 0 of anything is 0.
proof fn lemma_none(by: nat, a: nat)
    requires
        by > 0,
    ensures
        nearest_size(0nat * a, by) == 0,
{
    lemma_grows(0, 53);
    let most = two_to(53);
    assert(0 * a == 0 && 0 * two_to(1074) == 0) by (nonlinear_arith);
    assert(most * by > 0) by (nonlinear_arith)
        requires
            most >= 1,
            by > 0,
    ;
    assert(doublings(0, by) == 0);
    assert(0 * two_to(52) == 0) by (nonlinear_arith);
    assert(by * two_to(0) == by) by (nonlinear_arith)
        requires
            two_to(0) == 1,
    ;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(0, by as int, 0, 0);
}

} // verus!

/// The bits of the double nearest to a fraction, each part times a power of 2;
/// `None` where 128 bits don't do, or it is beyond the greatest.
#[verus_spec(r =>
    requires
        d > 0,
        up <= 0x10_0000,
        down <= 0x10_0000,
    ensures
        r matches Some(r) ==> r == nearest_size(n as nat * two_to(up as nat), d as nat * two_to(down as nat))
            && r < 0x7ff0_0000_0000_0000,
)]
pub(crate) fn quick_bits(n: u128, d: u128, up: u32, down: u32) -> Option<u64> {
    if n == 0 {
        proof! {
            lemma_two_to(down as nat, 0);
            assert(d as nat * two_to(down as nat) > 0) by (nonlinear_arith)
                requires d > 0, two_to(down as nat) >= 1;
            lemma_none(d as nat * two_to(down as nat), two_to(up as nat));
        }
        return Some(0);
    }
    let ahead = i64::from(up) + 1074 - i64::from(down);
    let guess = length(n) - length(d) + ahead - 53;
    let first = if guess < 0 { 0 } else { guess };
    if first > 2046 {
        return None;
    }
    match with_power(n, d, up, down, first) {
        Some(r) => Some(r),
        None => with_power(n, d, up, down, first + 1),
    }
}

/// The same, where the divisor is doubled this often; `None` where it is not.
#[verus_spec(r =>
    requires
        d > 0,
        0 <= p <= 2047,
        up <= 0x10_0000,
        down <= 0x10_0000,
    ensures
        r matches Some(r) ==> r == nearest_size(n as nat * two_to(up as nat), d as nat * two_to(down as nat))
            && r < 0x7ff0_0000_0000_0000,
)]
fn with_power(n: u128, d: u128, up: u32, down: u32, p: i64) -> Option<u64> {
    let ahead = i64::from(up) + 1074 - i64::from(down);
    // Either is doubled by what is left of the powers.
    #[expect(clippy::cast_possible_truncation, reason = "far below 2^32")]
    #[expect(clippy::cast_sign_loss, reason = "neither is below 0")]
    let (top, under) = if p >= ahead {
        (n, doubled(d, (p - ahead) as u32)?)
    } else {
        (doubled(n, (ahead - p) as u32)?, d)
    };
    proof_decl! {
        let ghost (a, b, k) = (two_to(up as nat), two_to(down as nat), two_to(p as nat));
        let ghost units = n as nat * a * two_to(1074);
        let ghost by = d as nat * b;
        let ghost c = if p >= ahead { two_to((up + 1074) as nat) } else { two_to((down + p) as nat) };
    }
    proof! {
        lemma_two_to(up as nat, 1074);
        lemma_two_to(down as nat, p as nat);
        let z = two_to(1074);
        assert(units == n * (a * z)) by (nonlinear_arith)
            requires units == n as nat * a * z;
        assert(by * k == d * (b * k)) by (nonlinear_arith)
            requires by == d as nat * b;
        assert(by > 0) by (nonlinear_arith) requires by == d as nat * b, d > 0, b >= 1;
        if p >= ahead {
            let s = (p - ahead) as nat;
            lemma_two_to(s, (up + 1074) as nat);
            lemma_two_to((up + 1074) as nat, 0);
            let x = two_to(s);
            assert(d * (x * c) == (d * x) * c) by (nonlinear_arith);
            assert(under > 0) by (nonlinear_arith) requires under == d * x, d > 0, x >= 1;
        } else {
            let s = (ahead - p) as nat;
            lemma_two_to(s, (down + p) as nat);
            lemma_two_to((down + p) as nat, 0);
            let x = two_to(s);
            assert(n * (x * c) == (n * x) * c) by (nonlinear_arith);
        }
        lemma_cuts();
        lemma_two_to(52, 1);
        assert(two_to(1) == 2) by { assert(two_to(0) == 1); }
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(top as int, under as int);
        vstd::arithmetic::div_mod::lemma_mod_bound(top as int, under as int);
    }
    let whole = top / under;
    if whole >= 0x20_0000_0000_0000 || (p > 0 && whole < 0x10_0000_0000_0000) {
        return None;
    }
    proof! {
        let (q, u) = (top as int / under as int, under as int);
        assert(q * u == u * q) by (nonlinear_arith);
        assert(0 <= whole * under <= top);
    }
    let rest = top - whole * under;
    proof! {
        lemma_bits(units, by, p as nat, top as nat, under as nat, c, whole as nat, rest as nat);
    }
    let far = under - rest;
    let up = rest > far || (rest == far && whole % 2 == 1);
    #[expect(clippy::cast_possible_truncation, reason = "53 bits at most")]
    let digits = if up { whole as u64 + 1 } else { whole as u64 };
    #[expect(clippy::cast_sign_loss, reason = "it is not below 0")]
    let bits = p as u64 * 0x10_0000_0000_0000 + digits;
    if bits < 0x7ff0_0000_0000_0000 {
        Some(bits)
    } else {
        None
    }
}

/// A number as its sign, digits and power of 2, in units of 2^-1074.
#[verus_verify]
#[derive(Clone, Copy)]
struct Parts {
    /// Whether it is below 0.
    minus: bool,
    /// Its digits.
    digits: u64,
    /// How often they are doubled.
    power: u32,
}

verus! {

/// The digits with their sign.
spec fn turned(minus: bool, n: int) -> int {
    if minus {
        -n
    } else {
        n
    }
}

/// How many units a number is.
spec fn units(of: Parts) -> int {
    turned(of.minus, of.digits as int) * two_to(of.power as nat)
}

/// Whether these are the parts of a number.
spec fn are_parts(of: Parts, v: Value) -> bool {
    let (n, d) = fraction(value_of(v));
    &&& of.power <= 2046
    &&& d > 0
    &&& units(of) * d == n * two_to(1074)
}

} // verus!

/// The parts of a number.
#[verus_spec(r =>
    ensures
        r matches Some(r) ==> are_parts(r, *of),
)]
fn parts(of: &Value) -> Option<Parts> {
    match of {
        Value::Int(n) => {
            let r = Parts {
                minus: *n < 0,
                digits: size(*n),
                power: 1074,
            };
            proof! {
                assert(units(r) * 1 == units(r));
            }
            Some(r)
        }
        Value::Real(bits) => {
            let (minus, digits, power) = taken_apart(*bits);
            proof! {
                lemma_grows(0, 1074);
                let (x, y) = (digits as int, two_to(power as nat) as int);
                assert((-x) * y == -(x * y)) by (nonlinear_arith);
            }
            Some(Parts {
                minus,
                digits,
                power,
            })
        }
        _ => None,
    }
}

/// How far a number is from 0.
#[verus_spec(r =>
    ensures
        n == turned(n < 0, r as int),
)]
fn size(n: i64) -> u64 {
    let wide = i128::from(n);
    #[expect(clippy::cast_possible_truncation, reason = "2^63 at most")]
    #[expect(clippy::cast_sign_loss, reason = "it is not below 0")]
    let r = (if wide < 0 { -wide } else { wide }) as u64;
    r
}

/// The `real` of a fraction, where [`quick_bits`] gives one.
#[verus_spec(r =>
    requires
        d > 0,
        up <= 0x10_0000,
        down <= 0x10_0000,
    ensures
        r matches Some(r) ==> value_of(r) == real_value(
            turned(minus, n as int) * two_to(up as nat),
            d as int * two_to(down as nat),
        ),
)]
fn quick(minus: bool, n: u128, d: u128, up: u32, down: u32) -> Option<Value> {
    let bits = quick_bits(n, d, up, down)?;
    proof! {
        lemma_cuts();
        lemma_two_to(up as nat, 0);
        lemma_two_to(down as nat, 0);
        let (x, y) = (n as int, two_to(up as nat) as int);
        assert((-x) * y == -(x * y)) by (nonlinear_arith);
        assert((x * y == 0) == (x == 0) && x * y >= 0) by (nonlinear_arith) requires x >= 0, y >= 1;
        assert(d * two_to(down as nat) > 0) by (nonlinear_arith)
            requires d > 0, two_to(down as nat) >= 1;
    }
    Some(Value::Real(if minus && n > 0 {
        0x8000_0000_0000_0000 + bits
    } else {
        bits
    }))
}

verus! {

/// Units over 2^1074 are the number.
proof fn lemma_product(x: int, y: int, a: Parts, b: Parts, n: int, d: int, m: int, e: int)
    requires
        units(a) * d == n * two_to(1074),
        units(b) * e == m * two_to(1074),
        d > 0,
        e > 0,
        x == turned(a.minus != b.minus, a.digits * b.digits),
        y == two_to((a.power + b.power) as nat),
    ensures
        real_value(x * y, 1 * two_to(2148) as int) == real_value(n * m, d * e),
{
    let (ua, ub, z) = (units(a), units(b), two_to(1074) as int);
    let (p, q) = (two_to(a.power as nat) as int, two_to(b.power as nat) as int);
    let (s, t) = (turned(a.minus, a.digits as int), turned(b.minus, b.digits as int));
    lemma_two_to(a.power as nat, b.power as nat);
    lemma_two_to(1074, 1074);
    let (i, j) = (a.digits as int, b.digits as int);
    assert((-i) * j == -(i * j) && i * (-j) == -(i * j) && (-i) * (-j) == i * j)
        by (nonlinear_arith);
    assert(x == s * t);
    assert(x * y == ua * ub) by (nonlinear_arith)
        requires
            x == s * t,
            y == p * q,
            ua == s * p,
            ub == t * q,
    ;
    assert((ua * ub) * (d * e) == (n * m) * (z * z)) by (nonlinear_arith)
        requires
            ua * d == n * z,
            ub * e == m * z,
    ;
    assert(d * e > 0) by (nonlinear_arith)
        requires
            d > 0,
            e > 0,
    ;
    assert(z * z > 0) by (nonlinear_arith)
        requires
            z >= 1,
    ;
    lemma_same_real(x * y, z * z, n * m, d * e);
}

} // verus!

/// The product of two numbers, where 128 bits do.
#[verus_spec(r =>
    ensures
        r matches Some(r) ==> ({
            let ((n, d), (m, e)) = (fraction(value_of(*a)), fraction(value_of(*b)));
            value_of(r) == real_value(n * m, d * e)
        }),
)]
pub(crate) fn quick_product(a: &Value, b: &Value) -> Option<Value> {
    let (x, y) = (parts(a)?, parts(b)?);
    proof! {
        assert(x.digits * y.digits <= u64::MAX * u64::MAX) by (nonlinear_arith)
            requires x.digits <= u64::MAX, y.digits <= u64::MAX;
        let ((n, d), (m, e)) = (fraction(value_of(*a)), fraction(value_of(*b)));
        lemma_product(
            turned(x.minus != y.minus, x.digits * y.digits),
            two_to((x.power + y.power) as nat) as int,
            x, y, n, d, m, e);
    }
    let digits = u128::from(x.digits) * u128::from(y.digits);
    quick(x.minus != y.minus, digits, 1, x.power + y.power, 2148)
}

/// The digits of a number with its sign, at a power of 2 that is not above its
/// own.
#[verus_spec(r =>
    requires
        low <= of.power,
    ensures
        r matches Some(r) ==> r * two_to(low as nat) == units(of)
            && -0x4000_0000_0000_0000_0000_0000_0000_0000 < r < 0x4000_0000_0000_0000_0000_0000_0000_0000,
)]
fn lined_up(of: Parts, low: u32) -> Option<i128> {
    let digits = doubled(u128::from(of.digits), of.power - low)?;
    if digits >= 0x4000_0000_0000_0000_0000_0000_0000_0000 {
        return None;
    }
    #[expect(clippy::cast_possible_wrap, reason = "below 2^126")]
    let digits = digits as i128;
    proof! {
        let (x, y, z) = (of.digits as int, two_to((of.power - low) as nat) as int, two_to(low as nat) as int);
        lemma_two_to((of.power - low) as nat, low as nat);
        assert((x * y) * z == x * (y * z)) by (nonlinear_arith);
        assert((-(x * y)) * z == -((x * y) * z)) by (nonlinear_arith);
        assert((-x) * (y * z) == -(x * (y * z))) by (nonlinear_arith);
    }
    Some(if of.minus { -digits } else { digits })
}

verus! {

/// Units added are the sum.
proof fn lemma_sum(
    a: Parts,
    b: Parts,
    n: int,
    d: int,
    m: int,
    e: int,
    less: bool,
    i: int,
    j: int,
    low: nat,
)
    requires
        units(a) * d == n * two_to(1074),
        units(b) * e == m * two_to(1074),
        d > 0,
        e > 0,
        i * two_to(low) == units(a),
        j * two_to(low) == units(b),
    ensures
        real_value((i + turned(less, j)) * two_to(low), 1 * two_to(1074) as int) == real_value(
            n * e + (if less {
                -1int
            } else {
                1
            }) * m * d,
            d * e,
        ),
{
    let (p, z) = (two_to(low) as int, two_to(1074) as int);
    let (ua, ub) = (units(a), units(b));
    let once = if less {
        -1int
    } else {
        1int
    };
    let (vb, vm) = (turned(less, ub), turned(less, m));
    lemma_grows(0, 1074);
    assert((-j) * p == -(j * p) && (-ub) * e == -(ub * e) && (-m) * z == -(m * z))
        by (nonlinear_arith);
    assert(once * m == vm) by (nonlinear_arith)
        requires
            once == if less {
                -1int
            } else {
                1int
            },
            vm == if less {
                -m
            } else {
                m
            },
    ;
    let whole = (i + turned(less, j)) * p;
    assert(whole == ua + vb) by (nonlinear_arith)
        requires
            whole == (i + turned(less, j)) * p,
            i * p == ua,
            turned(less, j) * p == vb,
    ;
    assert((ua + vb) * (d * e) == (ua * d) * e + (vb * e) * d) by (nonlinear_arith);
    assert((n * z) * e + (vm * z) * d == (n * e + vm * d) * z) by (nonlinear_arith);
    assert(d * e > 0) by (nonlinear_arith)
        requires
            d > 0,
            e > 0,
    ;
    lemma_same_real(whole, z, n * e + vm * d, d * e);
}

} // verus!

/// The sum of two numbers, or their difference, where 128 bits do.
#[verus_spec(r =>
    ensures
        r matches Some(r) ==> ({
            let ((n, d), (m, e)) = (fraction(value_of(*a)), fraction(value_of(*b)));
            value_of(r) == real_value(n * e + (if less { -1int } else { 1 }) * m * d, d * e)
        }),
)]
pub(crate) fn quick_sum(a: &Value, b: &Value, less: bool) -> Option<Value> {
    let (x, y) = (parts(a)?, parts(b)?);
    // 0 stands at any power.
    let low = if x.digits == 0 || (y.digits != 0 && y.power < x.power) {
        y.power
    } else {
        x.power
    };
    let (left, right) = (at_power(x, low)?, at_power(y, low)?);
    let sum = if less { left - right } else { left + right };
    #[expect(clippy::cast_sign_loss, reason = "it is not below 0")]
    let size = (if sum < 0 { -sum } else { sum }) as u128;
    proof! {
        let ((n, d), (m, e)) = (fraction(value_of(*a)), fraction(value_of(*b)));
        lemma_sum(x, y, n, d, m, e, less, left as int, right as int, low as nat);
    }
    quick(sum < 0, size, 1, low, 1074)
}

/// The same as [`lined_up`], and 0 at any power.
#[verus_spec(r =>
    ensures
        r matches Some(r) ==> r * two_to(low as nat) == units(of)
            && -0x4000_0000_0000_0000_0000_0000_0000_0000 < r < 0x4000_0000_0000_0000_0000_0000_0000_0000,
)]
fn at_power(of: Parts, low: u32) -> Option<i128> {
    if of.digits == 0 {
        proof! {
            assert(0 * two_to(low as nat) == 0 && 0 * two_to(of.power as nat) == 0) by (nonlinear_arith);
        }
        return Some(0);
    }
    if low > of.power {
        return None;
    }
    lined_up(of, low)
}

/// The quotient of two numbers, where 128 bits do.
#[verus_spec(r =>
    ensures
        r matches Some(r) ==> fraction(value_of(*b)).0 != 0 && ({
            let (n, d) = ratio(value_of(*a), value_of(*b));
            value_of(r) == real_value(n, d)
        }),
)]
pub(crate) fn quick_quotient(a: &Value, b: &Value) -> Option<Value> {
    let (x, y) = (parts(a)?, parts(b)?);
    if y.digits == 0 {
        return None;
    }
    // Enough digits for the 53 of the quotient and what is left.
    let top = doubled(u128::from(x.digits), 63)?;
    proof! {
        let ((n, d), (m, e)) = (fraction(value_of(*a)), fraction(value_of(*b)));
        lemma_quotient(x, y, n, d, m, e, top as int);
    }
    quick(
        x.minus != y.minus,
        top,
        u128::from(y.digits),
        x.power,
        y.power + 63,
    )
}

verus! {

/// Units over units are the quotient.
proof fn lemma_quotient(a: Parts, b: Parts, n: int, d: int, m: int, e: int, top: int)
    requires
        units(a) * d == n * two_to(1074),
        units(b) * e == m * two_to(1074),
        d > 0,
        e > 0,
        b.digits > 0,
        top == a.digits * two_to(63),
    ensures
        m != 0,
        real_value(
            turned(a.minus != b.minus, top) * two_to(a.power as nat),
            b.digits as int * two_to((b.power + 63) as nat),
        ) == if m < 0 {
            real_value(-(n * e), -(d * m))
        } else {
            real_value(n * e, d * m)
        },
{
    let z = two_to(1074) as int;
    let (p, q, k) = (
        two_to(a.power as nat) as int,
        two_to(b.power as nat) as int,
        two_to(63) as int,
    );
    lemma_grows(0, 1074);
    lemma_grows(0, a.power as nat);
    lemma_grows(0, b.power as nat);
    lemma_grows(0, 63);
    lemma_two_to(b.power as nat, 63);
    let (i, j) = (a.digits as int, b.digits as int);
    let below = j * q;
    assert(below > 0) by (nonlinear_arith)
        requires
            j > 0,
            q >= 1,
            below == j * q,
    ;
    assert((-j) * q == -(j * q)) by (nonlinear_arith);
    // The size of the second, and its sign.
    let size = turned(b.minus, m);
    assert(below * e == size * z) by (nonlinear_arith)
        requires
            size == if b.minus {
                -m
            } else {
                m
            },
            (if b.minus {
                -below
            } else {
                below
            }) * e == m * z,
    ;
    assert(size > 0) by (nonlinear_arith)
        requires
            below * e == size * z,
            below > 0,
            e > 0,
            z >= 1,
    ;
    assert((m < 0) == b.minus);
    let ua = units(a);
    let own = turned(b.minus, ua);
    let left = turned(a.minus != b.minus, top) * p;
    assert(left == own * k) by {
        let t = i * k;
        assert((-t) * p == -(t * p) && t * p == (i * p) * k && (-(i * p)) * k == -((i * p) * k) && (
        -i) * p == -(i * p)) by (nonlinear_arith)
            requires
                t == i * k,
        ;
    }
    let right = j * (q * k);
    assert(right == below * k) by (nonlinear_arith)
        requires
            right == j * (q * k),
            below == j * q,
    ;
    assert(right > 0) by (nonlinear_arith)
        requires
            right == below * k,
            below > 0,
            k >= 1,
    ;
    let whole = turned(b.minus, n * e);
    let under = d * size;
    assert(d * (-m) == -(d * m)) by (nonlinear_arith);
    assert(under > 0) by (nonlinear_arith)
        requires
            under == d * size,
            d > 0,
            size > 0,
    ;
    let sn = turned(b.minus, n);
    assert(own * d == sn * z) by (nonlinear_arith)
        requires
            ua * d == n * z,
            own == if b.minus {
                -ua
            } else {
                ua
            },
            sn == if b.minus {
                -n
            } else {
                n
            },
    ;
    assert(whole == sn * e) by (nonlinear_arith)
        requires
            whole == if b.minus {
                -(n * e)
            } else {
                n * e
            },
            sn == if b.minus {
                -n
            } else {
                n
            },
    ;
    // Both sides times z.
    assert((left * under) * z == (whole * right) * z) by {
        assert((left * under) * z == k * ((own * d) * (size * z))) by (nonlinear_arith)
            requires
                left == own * k,
                under == d * size,
        ;
        assert((whole * right) * z == k * ((sn * z) * (below * e))) by (nonlinear_arith)
            requires
                whole == sn * e,
                right == below * k,
        ;
    }
    assert(left * under == whole * right) by (nonlinear_arith)
        requires
            (left * under) * z == (whole * right) * z,
            z >= 1,
    ;
    lemma_same_real(left, right, whole, under);
}

} // verus!

verus! {

/// One number more: units are added, and so are the fractions.
proof fn lemma_one_more(out: int, x: int, low: int, n: int, d: int, m: int, e: int, z: int)
    requires
        out * low * d == n * z,
        x * low * e == m * z,
        d > 0,
        e > 0,
    ensures
        (out + x) * low * (d * e) == (n * e + m * d) * z,
        d * e > 0,
{
    let (a, b) = (out * low, x * low);
    assert((out + x) * low == a + b) by (nonlinear_arith)
        requires
            a == out * low,
            b == x * low,
    ;
    assert((a + b) * (d * e) == (a * d) * e + (b * e) * d) by (nonlinear_arith);
    assert((n * z) * e + (m * z) * d == (n * e + m * d) * z) by (nonlinear_arith);
    assert(d * e > 0) by (nonlinear_arith)
        requires
            d > 0,
            e > 0,
    ;
}

/// So many units over so many times 2^1074 are the mean, each doubled as often.
proof fn lemma_mean(out: int, low: int, n: int, d: int, z: int, count: int, by: int)
    requires
        out * low * d == n * z,
        d > 0,
        z > 0,
        count > 0,
        by >= 1,
    ensures
        real_value((out * by) * low, count * (z * by)) == real_value(n, d * count),
{
    let a = out * low;
    assert((out * by) * low == a * by) by (nonlinear_arith)
        requires
            a == out * low,
    ;
    assert((a * by) * (d * count) == (a * d) * (by * count)) by (nonlinear_arith);
    assert((n * z) * (by * count) == n * (count * (z * by))) by (nonlinear_arith);
    assert(count * (z * by) > 0 && d * count > 0) by (nonlinear_arith)
        requires
            d > 0,
            z > 0,
            count > 0,
            by >= 1,
    ;
    lemma_same_real((out * by) * low, count * (z * by), n, d * count);
}

} // verus!

/// The lowest power of 2 among some numbers that are not 0.
#[verus_spec(r =>
    ensures
        r <= 2046,
)]
fn lowest(of: &Vec<Value>) -> u32 {
    let mut low: u32 = 2046;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            low <= 2046,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if let Some(x) = parts(&of[i]) {
            if x.digits > 0 && x.power < low {
                low = x.power;
            }
        }
        i += 1;
    }
    low
}

/// The sum of some numbers, at the lowest power of 2 among them.
#[verus_spec(r =>
    requires
        low <= 2046,
    ensures
        r matches Some(r) ==> ({
            let (n, d) = sum(values_of(*of));
            &&& r * two_to(low as nat) * d == n * two_to(1074)
            &&& d > 0
            &&& -0x100_0000_0000_0000_0000_0000_0000_0000 <= r <= 0x100_0000_0000_0000_0000_0000_0000_0000
        }),
)]
fn added(of: &Vec<Value>, low: u32) -> Option<i128> {
    const MOST: i128 = 0x100_0000_0000_0000_0000_0000_0000_0000;
    let mut out: i128 = 0;
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = values_of(*of);
        let ghost l = two_to(low as nat) as int;
        let ghost z = two_to(1074) as int;
    }
    proof! {
        assert(0 * l == 0 && 0 * z == 0) by (nonlinear_arith);
        assert(all.take(0) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            low <= 2046,
            all == values_of(*of),
            all.len() == of@.len(),
            l == two_to(low as nat),
            z == two_to(1074),
            MOST == 0x100_0000_0000_0000_0000_0000_0000_0000,
            ({
                let (n, d) = sum(all.take(i as int));
                out * l * d == n * z && d > 0
            }),
            -MOST <= out <= MOST,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let one = parts(&of[i])?;
        let x = at_power(one, low)?;
        let next = out + x;
        proof! {
            let more = all.take(i + 1);
            assert(more.drop_last() =~= all.take(i as int));
            assert(more.last() == value_of(of@[i as int]));
            let ((n, d), (m, e)) = (sum(all.take(i as int)), fraction(more.last()));
            lemma_one_more(out as int, x as int, l, n, d, m, e, z);
            assert(sum(more) == (n * e + m * d, d * e));
        }
        if next > MOST || next < -MOST {
            return None;
        }
        out = next;
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    Some(out)
}

/// The sum of some numbers as a `real`, or their mean, where 128 bits do.
#[verus_spec(r =>
    requires
        middle ==> of@.len() > 0,
    ensures
        r matches Some(r) ==> ({
            let (n, d) = sum(values_of(*of));
            value_of(r) == real_value(n, if middle { d * of@.len() } else { d })
        }),
)]
pub(crate) fn quick_total(of: &Vec<Value>, middle: bool) -> Option<Value> {
    let low = lowest(of);
    let out = added(of, low)?;
    #[expect(clippy::cast_sign_loss, reason = "it is not below 0")]
    let size = (if out < 0 { -out } else { out }) as u128;
    let count = if middle { of.len() as u128 } else { 1 };
    // Enough digits for the 53 of the mean and what is left.
    let room = 126 - length(size);
    if room < 0 {
        return None;
    }
    #[expect(clippy::cast_possible_truncation, reason = "126 at most")]
    #[expect(clippy::cast_sign_loss, reason = "it is not below 0")]
    let more = if middle { room as u32 } else { 0 };
    let top = doubled(size, more)?;
    proof! {
        let (n, d) = sum(values_of(*of));
        let (l, z, by) = (two_to(low as nat) as int, two_to(1074) as int, two_to(more as nat) as int);
        lemma_grows(0, 1074);
        lemma_grows(0, more as nat);
        lemma_two_to(1074, more as nat);
        assert((-(size as int)) * by == -(size * by)) by (nonlinear_arith);
        assert(turned(out < 0, top as int) == out * by);
        lemma_mean(out as int, l, n, d, z, count as int, by);
        assert(d * 1 == d);
    }
    quick(out < 0, top, count, low, 1074 + more)
}

/// Whether some numbers are too far from each other for [`quick_total`]. Only
/// what the sum costs depends on it.
#[verus_spec]
pub(crate) fn is_far(of: &Vec<Value>) -> bool {
    added(of, lowest(of)).is_none()
}

/// Whether 128 bits do for the sum, the product and the quotient of two numbers:
/// neither is far from the other or from 1. Without a value there is nothing to
/// compute. Only what they cost depends on it.
#[verus_spec]
pub(crate) fn is_quick(a: &Value, b: &Value) -> bool {
    match (parts(a), parts(b)) {
        (Some(a), Some(b)) => {
            let plain = |p: Parts| p.digits == 0 || (p.power >= 600 && p.power <= 1500);
            let near =
                a.power <= b.power.saturating_add(62) && b.power <= a.power.saturating_add(62);
            plain(a) && plain(b) && (a.digits == 0 || b.digits == 0 || near)
        }
        _ => matches!(a, Value::Missing) || matches!(b, Value::Missing),
    }
}
