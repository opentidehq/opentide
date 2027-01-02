//! The double that is nearest to a double is that double, and equal fractions have one nearest
//! double.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::exact::{near, over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{doublings, is_finite, nearest, nearest_size, rounded};
#[cfg(verus_keep_ghost)]
use opentide_semantics::one_double::{lemma_near_grows, lemma_two_grows, rank};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{scaled, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Half;
use vstd::prelude::*;

verus! {

/// The bits of a zero with a sign.
pub(in crate::spl) spec const SIGN: u64 = 0x8000_0000_0000_0000u64;

/// What the doublings of a number come to: it is below 2^53 of the last, and not below 2^52
/// of it where there is one.
proof fn lemma_doublings(n: nat, d: nat)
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

/// A whole number of parts is rounded to itself.
proof fn lemma_whole_rounded(m: nat, d: nat)
    requires
        d > 0,
    ensures
        rounded((m * d) as int, d as int, Half::Even) == m,
{
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish(m as int, d as int);
    assert(d * m == m * d) by (nonlinear_arith);
}

/// The double nearest to `m * 2^(p-1)` units has the power `p` and these digits.
#[verifier::spinoff_prover]
proof fn lemma_size_again(p: nat, digits: nat)
    requires
        digits < two_to(52),
    ensures
        ({
            let size = if p == 0 {
                digits
            } else {
                (two_to(52) + digits) * two_to((p - 1) as nat)
            };
            nearest_size(size, two_to(1074)) == p * two_to(52) + digits
        }),
{
    assert(two_to(53) == 0x20_0000_0000_0000) by (compute);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    let k = two_to(1074);
    lemma_two_grows(1074, 1074);
    if p == 0 {
        let units = digits * k;
        assert(units < two_to(53) * k) by (nonlinear_arith)
            requires
                units == digits * k,
                digits < two_to(53),
                k > 0,
        ;
        assert(doublings(units, k) == 0);
        assert(two_to(0) == 1);
        lemma_whole_rounded(digits, k);
        assert(k * two_to(0) == k);
        assert(0 * two_to(52) == 0);
    } else {
        let q = (p - 1) as nat;
        let x = two_to(q);
        let m = two_to(52) + digits;
        let size = m * x;
        let units = size * k;
        let more = doublings(units, k);
        let y = two_to(more);
        lemma_doublings(units, k);
        lemma_two_grows(q, q);
        lemma_two_grows(more, more);
        assert(m * x < two_to(53) * y) by (nonlinear_arith)
            requires
                (m * x) * k < two_to(53) * (k * y),
                k > 0,
        ;
        assert(x < 2 * y) by (nonlinear_arith)
            requires
                m * x < two_to(53) * y,
                m >= two_to(52),
                two_to(53) == 2 * two_to(52),
                two_to(52) > 0,
        ;
        if more < q {
            lemma_two_grows(more + 1, q);
            assert(two_to(more + 1) == 2 * y);
            assert(false);
        }
        if more > q {
            assert(m * x >= two_to(52) * y) by (nonlinear_arith)
                requires
                    (m * x) * k >= two_to(52) * (k * y),
                    k > 0,
            ;
            assert(y < 2 * x) by (nonlinear_arith)
                requires
                    m * x >= two_to(52) * y,
                    m < two_to(53),
                    two_to(53) == 2 * two_to(52),
                    two_to(52) > 0,
                    x > 0,
            ;
            lemma_two_grows(q + 1, more);
            assert(two_to(q + 1) == 2 * x);
            assert(false);
        }
        let d = k * x;
        assert(d > 0) by (nonlinear_arith)
            requires
                d == k * x,
                k > 0,
                x > 0,
        ;
        assert(units == m * d) by (nonlinear_arith)
            requires
                units == (m * x) * k,
                d == k * x,
        ;
        lemma_whole_rounded(m, d);
        assert(q * two_to(52) + m == p * two_to(52) + digits) by (nonlinear_arith)
            requires
                q == p - 1,
                m == two_to(52) + digits,
        ;
    }
}

/// The double nearest to a double; none to an infinity.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_same_double(bits: u64)
    ensures
        nearest(scaled(bits), two_to(1074) as int) == (if !is_finite(bits) {
            None
        } else if bits == SIGN {
            Some(0u64)
        } else {
            Some(bits)
        }),
        scaled(SIGN) == 0,
        scaled(0) == 0,
        two_to(1074) > 0,
{
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    lemma_two_grows(1074, 1074);
    let n = bits as nat;
    let m = if bits < SIGN {
        n
    } else {
        (n - SIGN) as nat
    };
    let p = m / two_to(52);
    let digits = m % two_to(52);
    assert(n / 0x10_0000_0000_0000 % 2048 == p && n % 0x10_0000_0000_0000 == digits && p < 2048);
    lemma_size_again(p, digits);
    let size = if p == 0 {
        digits
    } else {
        (two_to(52) + digits) * two_to((p - 1) as nat)
    };
    assert(p * two_to(52) + digits == m) by (nonlinear_arith)
        requires
            two_to(52) == 0x10_0000_0000_0000,
            p == m / two_to(52),
            digits == m % two_to(52),
    ;
    if p > 0 {
        lemma_two_grows((p - 1) as nat, (p - 1) as nat);
        assert(size > 0) by (nonlinear_arith)
            requires
                size == (two_to(52) + digits) * two_to((p - 1) as nat),
                two_to(52) > 0,
                two_to((p - 1) as nat) > 0,
        ;
    }
    assert(size == 0 ==> m == 0);
    assert(is_finite(bits) <==> m < 2047 * 0x10_0000_0000_0000);
    assert(scaled(bits) == if bits < SIGN {
        size as int
    } else {
        -(size as int)
    });
}

/// Two fractions that are equal have one nearest double.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_same_nearest(n: int, d: int, k: int)
    requires
        d > 0,
        k > 0,
    ensures
        nearest(k * n, k * d) == nearest(n, d),
        k * d > 0,
{
    assert(k * d > 0) by (nonlinear_arith)
        requires
            d > 0,
            k > 0,
    ;
    let (m, e) = (k * n, k * d);
    assert(over(m, e) == over(n, d)) by (nonlinear_arith)
        requires
            m == k * n,
            e == k * d,
            d > 0,
            k > 0,
            over(m, e) == m as real / e as real,
            over(n, d) == n as real / d as real,
    ;
    lemma_near_grows(n, d, m, e);
    lemma_near_grows(m, e, n, d);
    assert(rank(near(n, d), n) == rank(near(m, e), m));
    assert((n < 0) == (m < 0) && (n > 0) == (m > 0)) by (nonlinear_arith)
        requires
            m == k * n,
            k > 0,
    ;
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
}

} // verus!
