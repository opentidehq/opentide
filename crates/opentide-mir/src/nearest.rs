//! The double nearest to a fraction (specs/mir.md, "Functions"), computed with
//! whole numbers alone.

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{doublings, nearest as formal_nearest, nearest_size, rounded};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::two_to;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Half;

use crate::big::Big;
#[cfg(verus_keep_ghost)]
use crate::rules::{lemma_cuts, lemma_grows, lemma_two_to};

verus! {

/// A product and a power of 2, one power less.
proof fn lemma_half(of: nat, k: nat)
    requires
        k > 0,
    ensures
        of * two_to(k) == 2 * (of * two_to((k - 1) as nat)),
{
    let x = two_to((k - 1) as nat);
    assert(of * (2 * x) == 2 * (of * x)) by (nonlinear_arith);
}

/// A quotient from what is left below the divisor.
proof fn lemma_quotient(n: nat, d: nat, q: nat, rest: nat)
    requires
        n == q * d + rest,
        rest < d,
    ensures
        n as int / d as int == q,
        n - q * d == rest,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
        n as int,
        d as int,
        q as int,
        rest as int,
    );
}

} // verus!

/// A quotient below 2^`bits`, and what is left.
#[verus_spec(r =>
    requires
        bits <= 64,
        n.is() < d.is() * two_to(bits as nat),
    ensures
        n.is() == r.0 * d.is() + r.1.is(),
        r.1.is() < d.is(),
        r.0 < two_to(bits as nat),
)]
pub(crate) fn divided(n: &Big, d: &Big, bits: u32) -> (u64, Big) {
    let mut whole: u64 = 0;
    let mut rest = n.again();
    let mut k = bits;
    proof_decl! { let ghost by = d.is(); }
    proof! {
        assert(0 * by == 0) by (nonlinear_arith);
        lemma_grows(bits as nat, 64);
        lemma_cuts();
        lemma_two_to(63, 1);
        assert(two_to(1) == 2) by { assert(two_to(0) == 1); }
        assert(0 <= two_to(bits as nat) - 1);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= bits <= 64,
            by == d.is(),
            n.is() == whole * by + rest.is(),
            rest.is() < by * two_to(k as nat),
            whole + two_to(k as nat) <= two_to(bits as nat) <= 0x1_0000_0000_0000_0000,
        decreases k,
    ))]
    while k > 0 {
        k -= 1;
        proof! {
            lemma_half(by, (k + 1) as nat);
            lemma_grows(0, k as nat);
        }
        let step = d.doubled(k);
        if !matches!(rest.cmp(&step), Ordering::Less) {
            rest = rest.minus(&step);
            let one = power_of_two(k);
            proof! {
                let (w, o) = (whole as nat, one as nat);
                assert((w + o) * by == w * by + by * o) by (nonlinear_arith);
            }
            whole += one;
        }
    }
    proof! { assert(by * two_to(0) == by) by { assert(by * 1 == by) by (nonlinear_arith); } }
    (whole, rest)
}

/// A power of 2.
#[verus_spec(r =>
    requires
        k <= 63,
    ensures
        r == two_to(k as nat),
)]
fn power_of_two(k: u32) -> u64 {
    let mut out: u64 = 1;
    let mut i: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= k <= 63,
            out == two_to(i as nat),
        decreases k - i,
    ))]
    while i < k {
        proof! {
            lemma_grows((i + 1) as nat, 63);
            lemma_cuts();
        }
        out *= 2;
        i += 1;
    }
    out
}

verus! {

/// Doubling at once as often as the last of the steps allows.
pub(crate) proof fn lemma_skip(n: nat, d: nat, k: nat)
    requires
        d > 0,
        k > 0 ==> n >= two_to(53) * (d * two_to((k - 1) as nat)),
    ensures
        doublings(n, d) == k + doublings(n, d * two_to(k)),
    decreases k,
{
    if k == 0 {
        assert(d * 1 == d) by (nonlinear_arith);
    } else {
        let last = (k - 1) as nat;
        lemma_grows(0, last);
        lemma_cuts();
        lemma_two_to(52, 1);
        let (x, w, c) = (two_to(last), two_to(k), two_to(53));
        assert(d * x >= d) by (nonlinear_arith)
            requires
                x >= 1,
        ;
        assert(c * (d * x) >= c * d) by (nonlinear_arith)
            requires
                d * x >= d,
        ;
        assert(c * d >= 2 * d) by (nonlinear_arith)
            requires
                c >= 2,
        ;
        if last > 0 {
            let y = two_to((last - 1) as nat);
            assert(d * (2 * y) == (2 * d) * y) by (nonlinear_arith);
        }
        assert(d * (2 * x) == (2 * d) * x) by (nonlinear_arith);
        lemma_skip(n, 2 * d, last);
    }
}

/// A quotient of two numbers, both times another.
pub(crate) proof fn lemma_rounded_times(n: int, d: int, c: int, half: Half)
    requires
        d > 0,
        c > 0,
    ensures
        rounded(n * c, d * c, half) == rounded(n, d, half),
{
    let (q, rest) = (n / d, n % d);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, d);
    vstd::arithmetic::div_mod::lemma_mod_bound(n, d);
    assert(d * c > 0) by (nonlinear_arith)
        requires
            d > 0,
            c > 0,
    ;
    assert(n * c == q * (d * c) + rest * c) by (nonlinear_arith)
        requires
            n == d * q + rest,
    ;
    assert(0 <= rest * c < d * c) by (nonlinear_arith)
        requires
            0 <= rest < d,
            c > 0,
    ;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(n * c, d * c, q, rest * c);
    assert((2 * rest == d ==> 2 * (rest * c) == d * c) && (2 * rest < d ==> 2 * (rest * c) < d * c)
        && (2 * rest > d ==> 2 * (rest * c) > d * c)) by (nonlinear_arith)
        requires
            c > 0,
    ;
    assert((n > 0) == (n * c > 0)) by (nonlinear_arith)
        requires
            c > 0,
    ;
    assert(q * d == d * q) by (nonlinear_arith);
}

/// How often a divisor is doubled, both numbers times another.
proof fn lemma_doublings_times(n: nat, d: nat, c: nat)
    requires
        d > 0,
        c > 0,
    ensures
        doublings(n * c, d * c) == doublings(n, d),
    decreases n - d,
{
    let most = two_to(53);
    assert(d * c > 0) by (nonlinear_arith)
        requires
            d > 0,
            c > 0,
    ;
    assert(most * (d * c) == (most * d) * c) by (nonlinear_arith);
    assert(2 * (d * c) == (2 * d) * c) by (nonlinear_arith);
    assert((n < most * d) == (n * c < (most * d) * c)) by (nonlinear_arith)
        requires
            c > 0,
    ;
    assert((n < 2 * d) == (n * c < (2 * d) * c)) by (nonlinear_arith)
        requires
            c > 0,
    ;
    if !(n < most * d || n < 2 * d) {
        lemma_doublings_times(n, 2 * d, c);
    }
}

/// The double nearest to a fraction does not depend on how it is written.
pub(crate) proof fn lemma_nearest_times(n: int, d: int, c: int)
    requires
        d > 0,
        c > 0,
    ensures
        formal_nearest(n * c, d * c) == formal_nearest(n, d),
{
    let size = (if n < 0 {
        -n
    } else {
        n
    });
    assert((n * c < 0) == (n < 0) && (-n) * c == -(n * c)) by (nonlinear_arith)
        requires
            c > 0,
    ;
    assert(d * c > 0 && size * c >= 0) by (nonlinear_arith)
        requires
            d > 0,
            c > 0,
            size >= 0,
    ;
    let small = two_to(1074);
    let units = (size * small) as nat;
    assert((size * c) * small == (size * small) * c) by (nonlinear_arith);
    lemma_doublings_times(units, d as nat, c as nat);
    let by = two_to(doublings(units, d as nat));
    lemma_grows(0, doublings(units, d as nat));
    assert(d * by > 0) by (nonlinear_arith)
        requires
            d > 0,
            by > 0,
    ;
    assert((d * c) * by == (d * by) * c) by (nonlinear_arith);
    lemma_rounded_times(units as int, d * by, c, Half::Even);
}

} // verus!

/// Whether 53 binary digits hold a quotient once its divisor is doubled so
/// often.
#[verus_spec(r =>
    ensures
        r == (n.is() < two_to(53) * (d.is() * two_to(k as nat))),
)]
fn holds(n: &Big, d: &Big, k: u32) -> bool {
    proof! {
        let over = d.is() * two_to(k as nat);
        assert(two_to(53) * over == over * two_to(53)) by (nonlinear_arith);
    }
    matches!(n.cmp(&d.doubled(k).doubled(53)), Ordering::Less)
}

/// How often a divisor is doubled until 53 binary digits hold the quotient;
/// `None` for more often than any double allows.
#[verus_spec(r =>
    requires
        d.is() > 0,
    ensures
        match r {
            Some(k) => k <= 2046 && k == doublings(n.is(), d.is())
                && n.is() < two_to(53) * (d.is() * two_to(k as nat)),
            None => doublings(n.is(), d.is()) >= 2047,
        },
)]
fn doubled_until(n: &Big, d: &Big) -> Option<u32> {
    proof_decl! { let ghost (units, by) = (n.is(), d.is()); }
    let mut k: u32 = guess(n, d);
    if k > 0 && holds(n, d, k - 1) {
        k = 0;
    }
    proof! {
        assert(k > 0 ==> units >= two_to(53) * (by * two_to((k - 1) as nat)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= 2047,
            by == d.is() > 0,
            units == n.is(),
            k > 0 ==> units >= two_to(53) * (by * two_to((k - 1) as nat)),
        decreases 2047 - k,
    ))]
    while k < 2047 {
        if holds(n, d, k) {
            proof! { lemma_skip(units, by, k as nat); }
            return Some(k);
        }
        k += 1;
    }
    proof! { lemma_skip(units, by, k as nat); }
    None
}

/// A guess of it from how long the numbers are, below it when it is good. What
/// uses it checks it.
#[verus_spec(r =>
    ensures
        r <= 2047,
)]
fn guess(n: &Big, d: &Big) -> u32 {
    let (long, short) = (n.length(), d.length());
    if long <= short {
        return 0;
    }
    if long - short > 66 {
        return 2047;
    }
    #[expect(clippy::cast_possible_truncation, reason = "66 at most")]
    let bits = (long - short) as u32 * 32;
    bits.saturating_sub(85)
}

/// The double nearest to a fraction; `None` beyond the greatest.
#[verus_spec(r =>
    requires
        d.is() > 0,
    ensures
        r == formal_nearest(if minus { -(n.is() as int) } else { n.is() as int }, d.is() as int),
)]
pub(crate) fn nearest(minus: bool, n: &Big, d: &Big) -> Option<u64> {
    let units = n.doubled(1074);
    let some = !matches!(n.cmp(&Big::of(0)), Ordering::Equal);
    let size = nearest_bits(&units, d);
    proof! {
        assert(size is Some ==> size->0 == nearest_size(n.is(), d.is()));
        lemma_cuts();
    }
    match size {
        Some(size) if size < 0x7ff0_0000_0000_0000 => Some(if minus && some {
            0x8000_0000_0000_0000 + size
        } else {
            size
        }),
        _ => None,
    }
}

/// The bits of the double nearest to so many units of 2^-1074 by a divisor;
/// `None` for far too many.
#[verus_spec(r =>
    requires
        d.is() > 0,
    ensures
        ({
            let power = doublings(units.is(), d.is());
            let size = power * two_to(52) + rounded(
                units.is() as int, (d.is() * two_to(power)) as int, Half::Even);
            match r {
                Some(bits) => bits == size,
                None => size >= 2047 * two_to(52),
            }
        }),
)]
#[expect(
    clippy::question_mark,
    reason = "the proof of `None` stands where it is returned"
)]
fn nearest_bits(units: &Big, d: &Big) -> Option<u64> {
    proof_decl! {
        let ghost most = doublings(units.is(), d.is());
        let ghost over = d.is() * two_to(most);
    }
    proof! {
        lemma_cuts();
        lemma_two_to(52, 1);
        lemma_grows(0, most);
        assert(over > 0) by (nonlinear_arith)
            requires over == d.is() * two_to(most), d.is() > 0, two_to(most) >= 1;
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(units.is() as int, over as int);
    }
    let Some(power) = doubled_until(units, d) else {
        proof! {
            assert(most * two_to(52) >= 2047 * two_to(52)) by (nonlinear_arith)
                requires most >= 2047;
        }
        return None;
    };
    let by = d.doubled(power);
    proof! {
        assert(two_to(53) * over == over * two_to(53)) by (nonlinear_arith);
    }
    let (whole, rest) = divided(units, &by, 53);
    proof! {
        lemma_quotient(units.is(), over, whole as nat, rest.is());
    }
    let up = match rest.doubled(1).cmp(&by) {
        Ordering::Less => false,
        Ordering::Equal => whole % 2 == 1,
        Ordering::Greater => true,
    };
    proof! {
        assert(two_to(1) == 2) by { assert(two_to(0) == 1); }
        assert(power * 0x10_0000_0000_0000 <= 2046 * 0x10_0000_0000_0000);
        assert(opentide_semantics::number::down(units.is() as int, over as int) == whole);
        assert(rest.is() * two_to(1) == 2 * rest.is()) by (nonlinear_arith)
            requires two_to(1) == 2;
        assert(units.is() - whole as int * over as int == rest.is());
        assert(up == (2 * (units.is() - whole as int * over as int) > over || (2 * (units.is()
            - whole as int * over as int) == over && whole as int % 2 == 1)));
    }
    let digits = if up { whole + 1 } else { whole };
    proof! {
        assert(digits == rounded(units.is() as int, over as int, Half::Even));
        assert(most == power);
    }
    Some(u64::from(power) * 0x10_0000_0000_0000 + digits)
}
