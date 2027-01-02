//! Whole numbers as doubles: which double is nearest to a fraction, and that one below 2^53 is
//! exact.
//!
//! What is proved: of the sizes of doubles ([`size_of`]), that a greater one is a greater number;
//! that a whole number below 2^53 is a double ([`lemma_small`]), and one from there on has one that
//! is no smaller ([`lemma_large`]); and that a time of whole seconds is, in seconds, that number
//! exactly ([`lemma_whole_seconds`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::number::{doublings, nearest, nearest_size, real_value, rounded};
use opentide_semantics::value::{Key, Value, key, scaled, two_to};
use opentide_semantics::words::Half;
use vstd::prelude::*;

verus! {

/// The bits of -0.0, and the sign of a double.
pub(crate) spec const SIGN: u64 = 0x8000_0000_0000_0000u64;

/// The size of a double from its bits, in units of 2^-1074.
pub(crate) open spec fn size_of(bits: nat) -> nat {
    let power = bits / two_to(52);
    let digits = bits % two_to(52);
    if power == 0 {
        digits
    } else {
        (two_to(52) + digits) * two_to((power - 1) as nat)
    }
}

pub(crate) proof fn lemma_two_to_above(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_two_to_above((n - 1) as nat);
    }
}

pub(crate) proof fn lemma_two_to_add(a: nat, b: nat)
    ensures
        two_to(a + b) == two_to(a) * two_to(b),
    decreases a,
{
    if a == 0 {
        assert(a + b == b);
        assert(two_to(0) == 1);
    } else {
        let before = (a - 1) as nat;
        lemma_two_to_add(before, b);
        assert((a + b - 1) as nat == before + b);
        assert(two_to(a + b) == 2 * two_to(before + b));
        assert(two_to(a) == 2 * two_to(before));
        let (x, y) = (two_to(before), two_to(b));
        assert(2 * (x * y) == (2 * x) * y) by (nonlinear_arith);
    }
}

/// What a double is worth in its bits.
pub(crate) proof fn lemma_scaled(bits: u64)
    ensures
        bits < SIGN ==> scaled(bits) == size_of(bits as nat),
        bits >= SIGN ==> scaled(bits) == -(size_of((bits - SIGN) as nat) as int),
{
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    let n = bits as nat;
    if bits < SIGN {
        assert(n / two_to(63) == 0);
        assert(n / two_to(52) < 2048);
    } else {
        let m = (bits - SIGN) as nat;
        assert(n / two_to(63) == 1);
        assert(n / 0x10_0000_0000_0000 == m / 0x10_0000_0000_0000 + 2048);
        assert(n % 0x10_0000_0000_0000 == m % 0x10_0000_0000_0000);
        assert(m / 0x10_0000_0000_0000 < 2048);
    }
}

/// 2 to a greater power is greater.
pub(crate) proof fn lemma_powers(a: nat, b: nat)
    requires
        a <= b,
    ensures
        0 < two_to(a) <= two_to(b),
{
    lemma_two_to_add((b - a) as nat, a);
    lemma_two_to_above(a);
    lemma_two_to_above((b - a) as nat);
    let (x, y) = (two_to((b - a) as nat), two_to(a));
    assert(x * y >= y) by (nonlinear_arith)
        requires
            x >= 1,
    ;
}

/// A greater double is a greater number.
pub(crate) proof fn lemma_size_grows(a: nat, b: nat)
    requires
        a < b,
    ensures
        size_of(a) < size_of(b),
{
    let whole = two_to(52);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    let (p, d) = (a / whole, a % whole);
    let (r, e) = (b / whole, b % whole);
    assert(p <= r);
    if p == r {
        assert(d < e);
        if p > 0 {
            let x = two_to((p - 1) as nat);
            lemma_two_to_above((p - 1) as nat);
            assert((whole + d) * x < (whole + e) * x) by (nonlinear_arith)
                requires
                    x > 0,
                    d < e,
            ;
        }
    } else {
        let y = two_to((r - 1) as nat);
        lemma_two_to_above((r - 1) as nat);
        assert((whole + e) * y >= whole * y) by (nonlinear_arith);
        if p == 0 {
            assert(whole * y >= whole) by (nonlinear_arith)
                requires
                    y >= 1,
            ;
        } else {
            let x = two_to((p - 1) as nat);
            lemma_two_to_above((p - 1) as nat);
            lemma_powers(p, (r - 1) as nat);
            assert(two_to(p) == 2 * x);
            assert((whole + d) * x < (2 * whole) * x) by (nonlinear_arith)
                requires
                    x > 0,
                    d < whole,
            ;
            assert((2 * whole) * x == whole * (2 * x)) by (nonlinear_arith);
            assert(whole * (2 * x) <= whole * y) by (nonlinear_arith)
                requires
                    2 * x <= y,
            ;
        }
    }
}

/// What the doublings of a number come to: it is below 2^53 of the last, and not
/// below 2^52 of it where there is one.
pub(crate) proof fn lemma_doublings(n: nat, d: nat)
    requires
        d > 0,
    ensures
        n < two_to(53) * (d * two_to(doublings(n, d))),
        doublings(n, d) > 0 ==> n >= two_to(52) * (d * two_to(doublings(n, d))),
    decreases n - d,
{
    assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(0) == 1);
    let most = two_to(53);
    if n < most * d || n < 2 * d {
        assert(most * d >= 2 * d) by (nonlinear_arith)
            requires
                most >= 2,
        ;
        assert(d * 1 == d);
    } else {
        lemma_doublings(n, 2 * d);
        let more = doublings(n, 2 * d);
        let x = two_to(more);
        assert(two_to(1 + more) == 2 * x);
        assert((2 * d) * x == d * (2 * x)) by (nonlinear_arith);
        if more == 0 {
            assert(two_to(52) * (d * 2) == most * d) by (nonlinear_arith)
                requires
                    most == 2 * two_to(52),
            ;
        }
    }
}

/// What the nearest double of a whole number is made of: `s` = `power * 2^52 + r`.
pub(crate) proof fn lemma_nearest_parts(n: nat) -> (parts: (nat, int))
    ensures
        ({
            let (p, r) = parts;
            let units = n * two_to(1074);
            &&& nearest_size(n, 1) == p * two_to(52) + r
            &&& p == doublings(units, 1)
            &&& r == rounded(units as int, two_to(p) as int, Half::Even)
            &&& units < two_to(53) * two_to(p)
            &&& p > 0 ==> units >= two_to(52) * two_to(p) && r >= two_to(52)
            &&& 0 <= r <= two_to(53)
        }),
{
    let units = n * two_to(1074);
    let p = doublings(units, 1);
    let x = two_to(p);
    lemma_doublings(units, 1);
    lemma_two_to_above(p);
    assert(1 * x == x);
    let r = rounded(units as int, x as int, Half::Even);
    let q = units as int / x as int;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(units as int, x as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(units as int, x as int);
    assert(q >= 0) by {
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(units as int, x as int);
    }
    assert(q < two_to(53)) by (nonlinear_arith)
        requires
            units == x * q + units as int % x as int,
            units as int % x as int >= 0,
            units < two_to(53) * x,
            x > 0,
    ;
    if p > 0 {
        assert(q >= two_to(52)) by (nonlinear_arith)
            requires
                units == x * q + units as int % x as int,
                units as int % (x as int) < x,
                units >= two_to(52) * x,
                x > 0,
        ;
    }
    assert(r == q || r == q + 1);
    (p, r)
}

/// A whole number below 2^53 is a double.
pub(crate) proof fn lemma_small(n: nat)
    requires
        n < two_to(53),
    ensures
        nearest_size(n, 1) < 1076 * two_to(52),
        size_of(nearest_size(n, 1)) == n * two_to(1074),
{
    let whole = two_to(52);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(53) == 2 * whole);
    let unit = two_to(1074);
    let units = n * unit;
    lemma_two_to_above(1074);
    let (p, r) = lemma_nearest_parts(n);
    let x = two_to(p);
    lemma_two_to_above(p);
    assert(units < two_to(53) * unit) by (nonlinear_arith)
        requires
            units == n * unit,
            n < two_to(53),
            unit > 0,
    ;
    if p > 1074 {
        lemma_powers(1075, p);
        assert(two_to(1075) == 2 * unit);
        assert(whole * x >= whole * (2 * unit)) by (nonlinear_arith)
            requires
                x >= 2 * unit,
        ;
        assert(whole * (2 * unit) == (2 * whole) * unit) by (nonlinear_arith);
        assert(false);
    }
    let more = two_to((1074 - p) as nat);
    lemma_two_to_add((1074 - p) as nat, p);
    let k = n * more;
    assert(units == k * x) by (nonlinear_arith)
        requires
            units == n * unit,
            unit == more * x,
            k == n * more,
    ;
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish(k as int, x as int);
    assert(k as int * x as int == x as int * k as int) by (nonlinear_arith);
    assert(units as int / x as int == k);
    assert(r == k) by {
        assert(units as int - k * x == 0);
    }
    assert(k < two_to(53)) by (nonlinear_arith)
        requires
            k * x < two_to(53) * x,
            x > 0,
    ;
    let s = nearest_size(n, 1);
    if p == 0 {
        assert(two_to(0) == 1);
        assert(k == units);
        if n > 0 {
            lemma_powers(53, 1074);
            assert(n * unit >= unit) by (nonlinear_arith)
                requires
                    n >= 1,
            ;
        }
        assert(n == 0);
        assert(0 * unit == 0) by (nonlinear_arith);
        assert(s == 0);
    } else {
        let digits = (r - whole) as nat;
        assert(s == (p + 1) * whole + digits) by (nonlinear_arith)
            requires
                s == p * whole + r,
                r == whole + digits,
        ;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
            s as int,
            whole as int,
            (p + 1) as int,
            digits as int,
        );
        assert(size_of(s) == (whole + digits) * x);
    }
}

/// One of 2^53 or more has a double that is no smaller, and one without a double is
/// beyond all of them.
pub(crate) proof fn lemma_large(n: nat)
    requires
        n >= two_to(53),
    ensures
        nearest_size(n, 1) >= 1076 * two_to(52),
        n * two_to(1074) >= size_of(1076 * two_to(52)),
        nearest_size(n, 1) >= 2047 * two_to(52) ==> n >= two_to(63),
{
    let whole = two_to(52);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(53) == 2 * whole);
    let unit = two_to(1074);
    let units = n * unit;
    lemma_two_to_above(1074);
    let (p, r) = lemma_nearest_parts(n);
    let x = two_to(p);
    assert(units >= two_to(53) * unit) by (nonlinear_arith)
        requires
            units == n * unit,
            n >= two_to(53),
    ;
    if p < 1075 {
        lemma_powers(p, 1074);
        assert(two_to(53) * x <= two_to(53) * unit) by (nonlinear_arith)
            requires
                x <= unit,
        ;
        assert(false);
    }
    assert(p * whole + r >= 1076 * whole) by (nonlinear_arith)
        requires
            p >= 1075,
            r >= whole,
    ;
    let least = 1076 * whole;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        least as int,
        whole as int,
        1076,
        0,
    );
    assert(two_to(1075) == 2 * unit);
    assert(size_of(least) == whole * (2 * unit));
    assert(whole * (2 * unit) == (2 * whole) * unit) by (nonlinear_arith);
    if nearest_size(n, 1) >= 2047 * whole && n < two_to(63) {
        assert(p >= 2045) by (nonlinear_arith)
            requires
                p * whole + r >= 2047 * whole,
                r <= 2 * whole,
                whole > 0,
        ;
        lemma_powers(1137, p);
        lemma_two_to_add(63, 1074);
        assert(x >= two_to(63) * unit);
        assert(whole * x >= x) by (nonlinear_arith)
            requires
                whole >= 1,
        ;
        assert(n * unit < two_to(63) * unit) by (nonlinear_arith)
            requires
                n < two_to(63),
                unit > 0,
        ;
        assert(false);
    }
}

/// Both parts of a fraction may be taken as many times.
pub(crate) proof fn lemma_more_doublings(n: nat, d: nat, c: nat)
    requires
        c > 0,
        d > 0,
    ensures
        doublings(n * c, d * c) == doublings(n, d),
    decreases n - d,
{
    let most = two_to(53);
    assert((n * c < most * (d * c)) == (n < most * d)) by (nonlinear_arith)
        requires
            c > 0,
    ;
    assert((n * c < 2 * (d * c)) == (n < 2 * d)) by (nonlinear_arith)
        requires
            c > 0,
    ;
    assert(d * c > 0) by (nonlinear_arith)
        requires
            c > 0,
            d > 0,
    ;
    if !(n < most * d || n < 2 * d) {
        assert(2 * (d * c) == (2 * d) * c) by (nonlinear_arith);
        lemma_more_doublings(n, 2 * d, c);
    }
}

/// The same of rounding it.
pub(crate) proof fn lemma_more_rounded(n: nat, d: nat, c: nat)
    requires
        c > 0,
        d > 0,
    ensures
        rounded((n * c) as int, (d * c) as int, Half::Even) == rounded(
            n as int,
            d as int,
            Half::Even,
        ),
{
    let (low, rest) = (n as int / d as int, n as int % d as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n as int, d as int);
    assert(d * c > 0) by (nonlinear_arith)
        requires
            c > 0,
            d > 0,
    ;
    assert(n * c == (d * c) * low + rest * c) by (nonlinear_arith)
        requires
            n == d * low + rest,
    ;
    assert(0 <= rest * c < d * c) by (nonlinear_arith)
        requires
            0 <= rest < d,
            c > 0,
    ;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        (n * c) as int,
        (d * c) as int,
        low,
        rest * c,
    );
    assert(low * (d * c) == (d * c) * low) by (nonlinear_arith);
    assert(low * d == d * low) by (nonlinear_arith);
    assert((2 * (rest * c) == d * c) == (2 * rest == d)) by (nonlinear_arith)
        requires
            c > 0,
    ;
    assert((2 * (rest * c) > d * c) == (2 * rest > d)) by (nonlinear_arith)
        requires
            c > 0,
    ;
}

/// The double nearest to a whole number of some parts is that nearest to the number.
proof fn lemma_nearest_whole(k: nat, d: nat)
    requires
        d > 0,
    ensures
        nearest_size(k * d, d) == nearest_size(k, 1),
{
    let unit = two_to(1074);
    let units = k * unit;
    assert((k * d) * unit == units * d) by (nonlinear_arith)
        requires
            units == k * unit,
    ;
    assert(1 * d == d);
    lemma_more_doublings(units, 1, d);
    let x = two_to(doublings(units, 1));
    lemma_two_to_above(doublings(units, 1));
    lemma_more_rounded(units, x, d);
    assert(d * x == x * d) by (nonlinear_arith);
    assert(1 * x == x);
}

/// A whole number below 2^53 is, as a double, that number exactly, also as a fraction.
pub(crate) proof fn lemma_whole_double(k: nat, d: nat)
    requires
        k < two_to(53),
        d > 0,
    ensures
        nearest((k * d) as int, d as int) is Some,
        scaled(nearest((k * d) as int, d as int)->0) == k * two_to(1074),
{
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    lemma_nearest_whole(k, d);
    lemma_small(k);
    assert(k * d >= 0) by (nonlinear_arith);
    lemma_scaled(nearest((k * d) as int, d as int)->0);
}

/// A time of whole seconds is, as a double, that number of them exactly.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_whole_seconds(n: int)
    requires
        n % 1_000_000_000 == 0,
        -0x8000_0000_0000_0000 <= n <= 0x7fff_ffff_ffff_ffff,
    ensures
        real_value(n, 1_000_000_000) is Real,
        key(real_value(n, 1_000_000_000)) == Key::Number((n / 1_000_000_000) * two_to(1074)),
{
    let d = 1_000_000_000nat;
    let k = n / 1_000_000_000;
    let size = (if k < 0 {
        -k
    } else {
        k
    }) as nat;
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    assert(n == k * 1_000_000_000);
    lemma_nearest_whole(size, d);
    lemma_small(size);
    let bits = nearest(n, 1_000_000_000)->0;
    lemma_scaled(bits);
    if n < 0 {
        assert(-(size * two_to(1074)) == k * two_to(1074)) by (nonlinear_arith)
            requires
                size == -k,
        ;
    }
}

} // verus!
