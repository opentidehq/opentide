//! The theorem that a value told by the fractions on its two sides rounds to
//! one double at most (`exact`): no fraction known to be at most it is greater
//! than one known to be at least it, and rounding keeps the order.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_bound};

#[cfg(verus_keep_ghost)]
use crate::exact::*;
#[cfg(verus_keep_ghost)]
use crate::number::*;
#[cfg(verus_keep_ghost)]
use crate::powers::*;
#[cfg(verus_keep_ghost)]
use crate::value::two_to;
#[cfg(verus_keep_ghost)]
use crate::words::Half;

verus! {

// --- Rounding keeps the order ------------------------------------------------
/// A power of 2 is at least 1, and grows.
pub proof fn lemma_two_grows(a: nat, b: nat)
    requires
        a <= b,
    ensures
        1 <= two_to(a) <= two_to(b),
    decreases b,
{
    if a < b {
        lemma_two_grows(a, (b - 1) as nat);
    } else if a > 0 {
        lemma_two_grows((a - 1) as nat, (a - 1) as nat);
    }
}

/// The number of times a divisor is doubled is the first that is enough.
proof fn lemma_enough(n: nat, d: nat)
    requires
        d > 0,
    ensures
        n < two_to(53) * (d * two_to(doublings(n, d))),
        doublings(n, d) > 0 ==> n >= two_to(53) * (d * two_to((doublings(n, d) - 1) as nat)),
    decreases n - d,
{
    let c = two_to(53);
    lemma_two_grows(1, 53);
    assert(two_to(1) == 2) by {
        assert(two_to(0) == 1);
    }
    if n < c * d || n < 2 * d {
        assert(two_to(0) == 1);
        assert(d * 1 == d);
        assert(2 * d <= c * d) by (nonlinear_arith)
            requires
                2 <= c,
        ;
    } else {
        lemma_enough(n, 2 * d);
        let k = doublings(n, 2 * d);
        let x = two_to(k);
        assert((2 * d) * x == d * (2 * x)) by (nonlinear_arith);
        if k > 0 {
            let y = two_to((k - 1) as nat);
            assert((2 * d) * y == d * (2 * y)) by (nonlinear_arith);
        } else {
            assert(d * 1 == d);
        }
    }
}

/// Fractions round to whole numbers that stand as they do.
proof fn lemma_rounded_grows(n: int, d: int, m: int, e: int)
    requires
        d > 0,
        e > 0,
        n * e <= m * d,
    ensures
        rounded(n, d, Half::Even) <= rounded(m, e, Half::Even),
        down(n, d) <= rounded(n, d, Half::Even) <= down(n, d) + 1,
{
    lemma_fundamental_div_mod(n, d);
    lemma_fundamental_div_mod(m, e);
    lemma_mod_bound(n, d);
    lemma_mod_bound(m, e);
    let (p, r) = (n / d, n % d);
    let (q, s) = (m / e, m % e);
    assert(p * d == d * p && q * e == e * q) by (nonlinear_arith);
    assert(p <= q) by (nonlinear_arith)
        requires
            n == d * p + r,
            m == e * q + s,
            0 <= r,
            s < e,
            n * e <= m * d,
            d > 0,
            e > 0,
    ;
    if p == q {
        assert(r * e <= s * d) by (nonlinear_arith)
            requires
                n == d * p + r,
                m == e * p + s,
                n * e <= m * d,
        ;
        assert(2 * r >= d ==> 2 * s >= e) by (nonlinear_arith)
            requires
                r * e <= s * d,
                d > 0,
                e > 0,
        ;
        assert(2 * r > d ==> 2 * s > e) by (nonlinear_arith)
            requires
                r * e <= s * d,
                d > 0,
                e > 0,
        ;
    }
}

/// How large a quotient is, from how large its parts are.
proof fn lemma_down_within(n: int, d: int, low: int, high: int)
    requires
        d > 0,
        low * d <= n < high * d,
    ensures
        low <= down(n, d) < high,
{
    lemma_fundamental_div_mod(n, d);
    lemma_mod_bound(n, d);
    let (q, r) = (n / d, n % d);
    assert(low <= q < high) by (nonlinear_arith)
        requires
            n == d * q + r,
            0 <= r < d,
            low * d <= n < high * d,
            d > 0,
    ;
}

/// The size of a double grows with that of the fraction.
#[verifier::spinoff_prover]
proof fn lemma_size_grows(n: nat, d: nat, m: nat, e: nat)
    requires
        d > 0,
        e > 0,
        n * e <= m * d,
    ensures
        nearest_size(n, d) <= nearest_size(m, e),
{
    let least = two_to(1074);
    let (x, y) = (n * least, m * least);
    assert(x * e <= y * d) by (nonlinear_arith)
        requires
            x == n * least,
            y == m * least,
            n * e <= m * d,
    ;
    lemma_enough(x, d);
    lemma_enough(y, e);
    let (p, q) = (doublings(x, d), doublings(y, e));
    let (c, half) = (two_to(53), two_to(52));
    assert(c == 2 * half);
    lemma_two_grows(0, 52);
    let (f, g) = (two_to(p), two_to(q));
    lemma_two_grows(0, p);
    lemma_two_grows(0, q);
    let (df, eg) = (d * f, e * g);
    assert(df > 0) by (nonlinear_arith)
        requires
            df == d * f,
            d > 0,
            f > 0,
    ;
    assert(eg > 0) by (nonlinear_arith)
        requires
            eg == e * g,
            e > 0,
            g > 0,
    ;
    if p > q {
        lemma_two_grows(q, (p - 1) as nat);
        let w = two_to((p - 1) as nat);
        assert(false) by (nonlinear_arith)
            requires
                x >= c * (d * w),
                w >= g,
                y < c * (e * g),
                x * e <= y * d,
                d > 0,
                e > 0,
                c > 0,
        ;
    }
    if p == q {
        assert(x * eg <= y * df) by (nonlinear_arith)
            requires
                x * e <= y * d,
                eg == e * f,
                df == d * f,
                f > 0,
        ;
        lemma_rounded_grows(x as int, df as int, y as int, eg as int);
        assert(p * half == q * half);
    } else {
        lemma_two_grows(1, q);
        let w = two_to((q - 1) as nat);
        assert(0 * df == 0);
        lemma_down_within(x as int, df as int, 0, c as int);
        assert(half * eg <= y) by (nonlinear_arith)
            requires
                y >= c * (e * w),
                c == 2 * half,
                eg == e * g,
                g == 2 * w,
        ;
        lemma_down_within(y as int, eg as int, half as int, c as int);
        lemma_rounded_grows(x as int, df as int, x as int, df as int);
        lemma_rounded_grows(y as int, eg as int, y as int, eg as int);
        assert(p * half + c <= q * half + half) by (nonlinear_arith)
            requires
                p + 1 <= q,
                c == 2 * half,
        ;
    }
}

/// The fraction 0 is the size 0, and no smaller one is.
proof fn lemma_no_size(d: nat)
    requires
        d > 0,
    ensures
        nearest_size(0, d) == 0,
{
    assert(0 * two_to(1074) == 0);
    lemma_two_grows(1, 53);
    assert(two_to(1) == 2) by {
        assert(two_to(0) == 1);
    }
    assert(0 < two_to(53) * d) by (nonlinear_arith)
        requires
            two_to(53) >= 2,
            d > 0,
    ;
    assert(doublings(0, d) == 0);
    assert(two_to(0) == 1);
    assert(d * 1 == d);
    assert(0 * d == 0 && 1 * d == d) by (nonlinear_arith);
    lemma_down_within(0, d as int, 0, 1);
    assert(rounded(0, d as int, Half::Even) == 0);
    assert(0 * two_to(52) == 0) by (nonlinear_arith);
}

/// The doubles in their order, as whole numbers; `None` as beyond them all,
/// on the side of the fraction it stands for.
pub open spec fn rank(r: Option<u64>, n: int) -> int {
    match r {
        Some(bits) => if bits < 0x8000_0000_0000_0000 {
            bits as int
        } else {
            0x8000_0000_0000_0000 - bits
        },
        None => if n > 0 {
            0x8000_0000_0000_0000
        } else {
            -0x8000_0000_0000_0000
        },
    }
}

/// The size a fraction rounds to, no more than that of all beyond the greatest
/// double, with its sign.
proof fn lemma_rank(n: int, d: int)
    requires
        d > 0,
    ensures
        ({
            let size = nearest_size(
                (if n < 0 {
                    -n
                } else {
                    n
                }) as nat,
                d as nat,
            );
            let far = 0x7ff0_0000_0000_0000int;
            let most = if size < far {
                size as int
            } else {
                0x8000_0000_0000_0000
            };
            rank(near(n, d), n) == if n < 0 {
                -most
            } else {
                most
            }
        }),
        near(n, d) is None ==> n != 0,
{
    assert(two_to(63) == 0x8000_0000_0000_0000 && two_to(52) == 0x10_0000_0000_0000) by (compute);
    lemma_no_size(d as nat);
}

/// Rounding keeps the order of fractions.
pub proof fn lemma_near_grows(n: int, d: int, m: int, e: int)
    requires
        d > 0,
        e > 0,
        over(n, d) <= over(m, e),
    ensures
        rank(near(n, d), n) <= rank(near(m, e), m),
{
    lemma_over(n, d, m, e);
    lemma_rank(n, d);
    lemma_rank(m, e);
    if n >= 0 {
        assert(m >= 0) by (nonlinear_arith)
            requires
                n * e <= m * d,
                n >= 0,
                d > 0,
                e > 0,
        ;
        assert(n as nat * e as nat <= m as nat * d as nat);
        lemma_size_grows(n as nat, d as nat, m as nat, e as nat);
    } else if m < 0 {
        assert((-m) * d <= (-n) * e) by (nonlinear_arith)
            requires
                n * e <= m * d,
        ;
        lemma_size_grows((-m) as nat, e as nat, (-n) as nat, d as nat);
    }
}

/// Doubles of one rank are one.
proof fn lemma_same_rank(n: int, d: int, m: int, e: int)
    requires
        d > 0,
        e > 0,
        rank(near(n, d), n) == rank(near(m, e), m),
    ensures
        near(n, d) == near(m, e),
{
    lemma_rank(n, d);
    lemma_rank(m, e);
}

/// Whether no fraction on the one side is greater than one on the other.
pub open spec fn is_apart(of: Told) -> bool {
    forall|a: real, b: real| #[trigger] (of.below)(a) && #[trigger] (of.above)(b) ==> a <= b
}

/// The theorem: what is told so rounds to one double.
pub proof fn lemma_rounds_once(of: Told, r: Option<u64>)
    requires
        is_apart(of),
        rounds(of, r),
    ensures
        rounded_once(of) == r,
{
    let s = rounded_once(of);
    assert(rounds(of, s));
    let (n, d, m, e) = choose|n: int, d: int, m: int, e: int| #[trigger]
        both_round(of, r, n, d, m, e);
    let (k, f, l, g) = choose|n: int, d: int, m: int, e: int| #[trigger]
        both_round(of, s, n, d, m, e);
    assert(over(n, d) <= over(l, g));
    assert(over(k, f) <= over(m, e));
    lemma_near_grows(n, d, l, g);
    lemma_near_grows(k, f, m, e);
    lemma_side(of, r, n, d, m, e);
    lemma_side(of, s, k, f, l, g);
    lemma_same_rank(n, d, l, g);
}

/// Two fractions that round to one double have one rank.
proof fn lemma_side(of: Told, r: Option<u64>, n: int, d: int, m: int, e: int)
    requires
        is_apart(of),
        both_round(of, r, n, d, m, e),
    ensures
        rank(near(n, d), n) == rank(near(m, e), m),
{
    assert(over(n, d) <= over(m, e));
    lemma_near_grows(n, d, m, e);
    lemma_over(n, d, m, e);
    if r is None {
        lemma_rank(n, d);
        lemma_rank(m, e);
    }
}

} // verus!
