//! `exp`, `log` and `pow`, rounded once (specs/mir.md, "Roots, logarithms and
//! angles").
//!
//! Each gives the double nearest to its value, or `None` there where it is
//! undefined or past the greatest double; `Unsettled` when `MOST_BITS`
//! (`crate::bounds`) do not settle it.
//!
//! A logarithm to a base is a quotient of two to the base e, and `x^y` is e to
//! the power of `y log x`. A power can lie half way between two doubles, as
//! `3^34` does, and then no two fractions around it tell which it rounds to:
//! one that a short fraction writes is computed as that fraction.

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::apart::{
    lemma_exp_apart, lemma_logarithm_apart, lemma_natural_apart, lemma_power_apart,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::exact::{
    self as formal, RealFunction, above_exp, below_exp, over, power_of, raised as raised_real,
    raised_to, real_function, writes,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::one_double::is_apart;
#[cfg(verus_keep_ghost)]
use opentide_semantics::powers::{
    lemma_equal, lemma_over, lemma_product, lemma_quotient, lemma_raised_one, lemma_raised_product,
    lemma_raised_sign, lemma_raised_sum, lemma_raised_to, lemma_raised_twice,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::two_to;

use crate::big::Big;
#[cfg(verus_keep_ghost)]
use crate::bounds::real_of;
use crate::bounds::{Bounds, FIRST_BITS, MOST_BITS, Unsettled, closer, settled, whole_part};
use crate::budget::Budget;
#[cfg(verus_keep_ghost)]
use crate::limit::{between_powers, lemma_opposite, lemma_powers, lemma_whole};
use crate::limit::{e_to, long};
#[cfg(verus_keep_ghost)]
use crate::logs::{is_log, lemma_over_turned};
use crate::logs::{log_of, log_size};
use crate::ratio::{Ratio, Signed};
#[cfg(verus_keep_ghost)]
use crate::ratio::{ratio_of, signed_of};
use crate::root::whole_root;
#[cfg(verus_keep_ghost)]
use crate::rules::lemma_two_to;

/// The most bits of a power that is computed as a fraction. One that lies half
/// way between two doubles has fewer: the least of them are units of 2^-1075.
#[verus_verify]
const MOST_EXACT: u32 = 2300;

/// e to the power of a fraction.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
    ensures
        r matches Ok(r) ==> forall|y: (int, int)| r == #[trigger] real_function(
            RealFunction::Exp, ratio_of(*x), y),
)]
pub(crate) fn exponential(x: &Ratio, budget: &Budget) -> Result<Option<u64>, Unsettled> {
    proof! {
        lemma_exp_apart(real_of(*x));
    }
    let mut bits = FIRST_BITS;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            x.under.is() > 0,
            is_apart(formal::exponential(real_of(*x))),
        decreases 2 * MOST_BITS - bits,
    ))]
    while 0 < bits && bits <= MOST_BITS {
        if let Ok(r) = e_to(x, x, bits) {
            proof! {
                reveal(real_function);
                assert(between_powers(formal::exponential(real_of(*x)), real_of(*x), real_of(*x)));
            }
            return Ok(r);
        }
        bits *= 2;
        closer(budget, bits)?;
    }
    Err(Unsettled)
}

/// The logarithm of a fraction to the base e.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
    ensures
        r matches Ok(r) ==> forall|y: (int, int)| r == #[trigger] real_function(
            RealFunction::Ln, ratio_of(*x), y),
)]
pub(crate) fn natural(x: &Ratio, budget: &Budget) -> Result<Option<u64>, Unsettled> {
    proof! {
        lemma_sign(ratio_of(*x).0, ratio_of(*x).1);
        lemma_natural_apart(real_of(*x));
    }
    if x.top.is_below() || x.top.is_zero() {
        proof! { reveal(real_function); }
        return Ok(None);
    }
    let mut bits = FIRST_BITS;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            x.under.is() > 0,
            x.top.size.is() > 0,
            ratio_of(*x).0 == x.top.size.is(),
            real_of(*x) > 0real,
            is_apart(formal::natural(real_of(*x))),
        decreases 2 * MOST_BITS - bits,
    ))]
    while 0 < bits && bits <= MOST_BITS {
        if let Some(by) = log_of(&x.top.size, &x.under, bits) {
            if let Ok(r) = settled(&by) {
                proof! { reveal(real_function); }
                return Ok(r);
            }
        }
        bits *= 2;
        closer(budget, bits)?;
    }
    Err(Unsettled)
}

verus! {

/// The sign of a fraction.
proof fn lemma_sign(n: int, d: int)
    requires
        d > 0,
    ensures
        (over(n, d) <= 0real) == (n <= 0),
        (over(n, d) == 0real) == (n == 0),
{
    lemma_over(n, d, 0, 1);
    lemma_over(0, 1, n, d);
    lemma_whole(0);
}

/// Numbers and what they are turned over stand the other way round.
proof fn lemma_turned_order(a: real, c: real, b: real, d: real)
    requires
        a > 0real,
        b > 0real,
        a * c == 1real,
        b * d == 1real,
        a <= b,
    ensures
        d <= c,
{
    assert(d <= c) by (nonlinear_arith)
        requires
            a > 0real,
            b > 0real,
            a * c == 1real,
            b * d == 1real,
            a <= b,
    ;
}

/// A power of a number turned over.
proof fn lemma_turned_power(x: real, n: nat)
    requires
        x > 0real,
    ensures
        1real / x > 0real,
        raised_real(x, n) > 0real,
        raised_real(1real / x, n) > 0real,
        raised_real(x, n) * raised_real(1real / x, n) == 1real,
        raised_to(x, -(n as int)) == raised_real(1real / x, n),
{
    let y = 1real / x;
    lemma_quotient(1real, x);
    assert(y > 0real) by (nonlinear_arith)
        requires
            y * x == 1real,
            x > 0real,
    ;
    lemma_raised_product(x, y, n);
    assert(x * y == 1real) by (nonlinear_arith)
        requires
            y * x == 1real,
    ;
    lemma_raised_one(n);
    lemma_raised_sign(x, n);
    lemma_raised_sign(y, n);
    lemma_raised_to(x, -(n as int));
    if n > 0 {
        let (a, b, p) = (raised_to(x, -(n as int)), raised_real(y, n), raised_real(x, n));
        assert(p * b == b * p) by (nonlinear_arith);
        lemma_equal(a, b, p);
    }
}

/// The number above 1 of the two that are each other turned over.
spec fn above_one(x: real) -> real {
    if x > 1real {
        x
    } else {
        1real / x
    }
}

/// Which side of a logarithm `p / q`, or its opposite, is on, from the powers
/// of the numbers above 1.
#[verifier::spinoff_prover]
proof fn lemma_side(x: real, base: real, p: nat, q: nat)
    requires
        x > 0real,
        base > 0real,
        p > 0,
        q > 0,
    ensures
        ({
            let of = formal::logarithm(x, base);
            let (a, b) = (raised_real(above_one(base), p), raised_real(above_one(x), q));
            let v = over(p as int, q as int);
            let w = over(-(p as int), q as int);
            let alike = (x > 1real) == (base > 1real);
            &&& a <= b && alike && base != 1real ==> (of.below)(v)
            &&& a <= b && !alike && base != 1real ==> (of.above)(w)
            &&& a >= b && alike && base != 1real ==> (of.above)(v)
            &&& a >= b && !alike && base != 1real ==> (of.below)(w)
        }),
{
    let (a, b) = (raised_real(above_one(base), p), raised_real(above_one(x), q));
    lemma_turned_power(x, q);
    lemma_turned_power(base, p);
    let (xq, xi) = (raised_real(x, q), raised_real(1real / x, q));
    let (bp, bi) = (raised_real(base, p), raised_real(1real / base, p));
    assert(raised_to(base, p as int) == bp);
    assert(raised_to(base, -(p as int)) == bi);
    assert(xi * xq == 1real && bi * bp == 1real) by (nonlinear_arith)
        requires
            xq * xi == 1real,
            bp * bi == 1real,
    ;
    if a <= b {
        if base > 1real && x <= 1real {
            lemma_turned_order(bp, bi, xi, xq);
        } else if base <= 1real && x <= 1real {
            lemma_turned_order(bi, bp, xi, xq);
        }
    }
    if a >= b {
        if base > 1real && x <= 1real {
            lemma_turned_order(xi, xq, bp, bi);
        } else if base <= 1real && x <= 1real {
            lemma_turned_order(xi, xq, bi, bp);
        }
    }
    assert(writes(p as int, q, over(p as int, q as int)));
    assert(writes(-(p as int), q, over(-(p as int), q as int)));
}

/// A quotient of a logarithm by another, in one unit, against their powers:
/// `c` units are at most the logarithm of `x`, and `d` units at least that of
/// `b`.
proof fn lemma_quotient_side(c: int, s: nat, x: real, d: int, t: nat, b: real)
    requires
        c > 0,
        d > 0,
        b >= 0real,
        above_exp(over(c, two_to(s) as int), x),
        below_exp(over(d, two_to(t) as int), b),
    ensures
        raised_real(b, (c * two_to(t)) as nat) <= raised_real(x, (d * two_to(s)) as nat),
        c * two_to(t) > 0,
        d * two_to(s) > 0,
{
    let (ts, tt) = (two_to(s) as int, two_to(t) as int);
    lemma_two_to(s, 0);
    lemma_two_to(t, 0);
    let (i, j) = (c * tt, d * ts);
    assert(i > 0 && j > 0) by (nonlinear_arith)
        requires
            i == c * tt,
            j == d * ts,
            c > 0,
            d > 0,
            ts > 0,
            tt > 0,
    ;
    lemma_product(c, tt);
    lemma_product(d, ts);
    let (y, z) = (over(c, ts), over(d, tt));
    lemma_over(c, ts, 0, 1);
    lemma_over(d, tt, 0, 1);
    let (cr, dr, sr, tr) = (c as real, d as real, ts as real, tt as real);
    assert(z * (cr * tr) == y * (dr * sr)) by (nonlinear_arith)
        requires
            y * sr == cr,
            z * tr == dr,
    ;
    lemma_powers(y, x, j as nat, z, b, i as nat);
}

/// The logarithm of 1.
proof fn lemma_log_of_one(base: real)
    ensures
        (formal::logarithm(1real, base).below)(over(0, 1)),
        (formal::logarithm(1real, base).above)(over(0, 1)),
{
    lemma_raised_one(1);
    assert(writes(0, 1, over(0, 1)));
    assert(raised_to(base, 0) == 1real);
}

} // verus!

/// The logarithm of a fraction to another base; `Unsettled` for a base that is
/// not above 0 or is 1, which no module has.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
        base.under.is() > 0,
    ensures
        r matches Ok(r) ==> r == real_function(RealFunction::Log, ratio_of(*x), ratio_of(*base)),
)]
pub(crate) fn logarithm(
    x: &Ratio,
    base: &Ratio,
    budget: &Budget,
) -> Result<Option<u64>, Unsettled> {
    proof! {
        lemma_sign(ratio_of(*x).0, ratio_of(*x).1);
        lemma_sign(ratio_of(*base).0, ratio_of(*base).1);
    }
    if x.top.is_below() || x.top.is_zero() {
        proof! { reveal(real_function); }
        return Ok(None);
    }
    if base.top.is_below() || base.top.is_zero() {
        return Err(Unsettled);
    }
    let falls = match base.top.size.cmp(&base.under) {
        Ordering::Less => true,
        Ordering::Equal => return Err(Unsettled),
        Ordering::Greater => false,
    };
    let order = x.top.size.cmp(&x.under);
    proof! {
        lemma_over(ratio_of(*x).0, ratio_of(*x).1, 1, 1);
        lemma_over(1, 1, ratio_of(*x).0, ratio_of(*x).1);
        lemma_over(ratio_of(*base).0, ratio_of(*base).1, 1, 1);
        lemma_over(1, 1, ratio_of(*base).0, ratio_of(*base).1);
        lemma_whole(1);
        lemma_logarithm_apart(real_of(*x), real_of(*base));
        lemma_log_of_one(real_of(*base));
    }
    if matches!(order, Ordering::Equal) {
        let r = settled(&Bounds {
            low: whole(0),
            high: whole(0),
        });
        proof! { reveal(real_function); }
        return r;
    }
    let minus = matches!(order, Ordering::Less) != falls;
    let mut bits = FIRST_BITS;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            x.under.is() > 0,
            base.under.is() > 0,
            x.top.size.is() > 0,
            base.top.size.is() > 0,
            ratio_of(*x).0 == x.top.size.is(),
            ratio_of(*base).0 == base.top.size.is(),
            real_of(*x) > 0real,
            real_of(*base) > 0real,
            real_of(*base) != 1real,
            (real_of(*x) > 1real) == (x.top.size.is() > x.under.is()),
            (real_of(*base) > 1real) == (base.top.size.is() > base.under.is()),
            minus == ((real_of(*x) > 1real) != (real_of(*base) > 1real)),
            is_apart(formal::logarithm(real_of(*x), real_of(*base))),
        decreases 2 * MOST_BITS - bits,
    ))]
    while 0 < bits && bits <= MOST_BITS {
        if let Some(by) = quotient(x, base, minus, bits) {
            if let Ok(r) = settled(&by) {
                proof! { reveal(real_function); }
                return Ok(r);
            }
        }
        bits *= 2;
        closer(budget, bits)?;
    }
    Err(Unsettled)
}

/// Around a logarithm to a base, to so many bits.
#[verus_spec(r =>
    requires
        bits <= MOST_BITS,
        x.under.is() > 0,
        base.under.is() > 0,
        x.top.size.is() > 0,
        base.top.size.is() > 0,
        ratio_of(*x).0 == x.top.size.is(),
        ratio_of(*base).0 == base.top.size.is(),
        real_of(*x) > 0real,
        real_of(*base) > 0real,
        real_of(*base) != 1real,
        (real_of(*x) > 1real) == (x.top.size.is() > x.under.is()),
        (real_of(*base) > 1real) == (base.top.size.is() > base.under.is()),
        minus == ((real_of(*x) > 1real) != (real_of(*base) > 1real)),
    ensures
        r matches Some(r) ==> crate::bounds::around(r, formal::logarithm(real_of(*x), real_of(*base))),
)]
fn quotient(x: &Ratio, base: &Ratio, minus: bool, bits: u32) -> Option<Bounds> {
    let of = log_size(&x.top.size, &x.under, bits)?;
    let by = log_size(&base.top.size, &base.under, bits)?;
    let less = Ratio {
        top: Signed {
            minus,
            size: of.low.doubled(by.places),
        },
        under: by.high.doubled(of.places),
    };
    let more = Ratio {
        top: Signed {
            minus,
            size: of.high.doubled(by.places),
        },
        under: by.low.doubled(of.places),
    };
    proof! {
        let (a, b) = (real_of(*x), real_of(*base));
        lemma_over_turned(x.top.size.is() as int, x.under.is() as int);
        lemma_over_turned(base.top.size.is() as int, base.under.is() as int);
        let (c, d) = (above_one(a), above_one(b));
        lemma_turned_power(a, 0);
        lemma_turned_power(b, 0);
        assert(is_log(of, c) && is_log(by, d));
        lemma_quotient_side(of.low.is() as int, of.places as nat, c, by.high.is() as int, by.places as nat, d);
        lemma_quotient_side(by.low.is() as int, by.places as nat, d, of.high.is() as int, of.places as nat, c);
        lemma_side(a, b, less.top.size.is(), less.under.is());
        lemma_side(a, b, more.top.size.is(), more.under.is());
    }
    Some(if minus {
        Bounds {
            low: more,
            high: less,
        }
    } else {
        Bounds {
            low: less,
            high: more,
        }
    })
}

/// A small whole number as a fraction.
#[verus_spec(r =>
    ensures
        ratio_of(r) == (n as int, 1int),
)]
fn whole(n: u32) -> Ratio {
    Ratio {
        top: Signed {
            minus: false,
            size: Big::of(u128::from(n)),
        },
        under: Big::of(1),
    }
}

verus! {

/// A power that may be below 0 as one of the number turned over.
proof fn lemma_power_turned(x: real, n: nat, q: nat)
    requires
        x > 0real,
    ensures
        power_of(x, -(n as int), q) == power_of(1real / x, n as int, q),
{
    lemma_turned_power(x, n);
    let (a, b) = (power_of(x, -(n as int), q), power_of(1real / x, n as int, q));
    assert(raised_to(x, -(n as int)) == raised_to(1real / x, n as int));
    assert(a.below =~= b.below);
    assert(a.above =~= b.above);
}

/// A quotient of whole numbers and what is left, of a number and its opposite.
proof fn lemma_whole_exponent(p: int, size: nat, q: int, w: int)
    requires
        q > 0,
        p == size || p == -(size as int),
        w * q <= size < (w + 1) * q,
    ensures
        size == w * q ==> p % q == 0 && (p / q) % 2 == w % 2,
        size != w * q ==> p % q != 0,
{
    let left = size - w * q;
    assert(left < q) by (nonlinear_arith)
        requires
            left == size - w * q,
            size < (w + 1) * q,
    ;
    if p == size {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(p, q, w, left);
    } else if left == 0 {
        assert(p == (-w) * q) by (nonlinear_arith)
            requires
                p == -(w * q),
        ;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(p, q, -w, 0);
    } else {
        assert(p == (-w - 1) * q + (q - left)) by (nonlinear_arith)
            requires
                p == -(w * q + left),
        ;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(p, q, -w - 1, q - left);
    }
}

} // verus!

/// A fraction to the power of another.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
        y.under.is() > 0,
    ensures
        r matches Ok(r) ==> r == real_function(RealFunction::Pow, ratio_of(*x), ratio_of(*y)),
)]
pub(crate) fn raised(x: &Ratio, y: &Ratio, budget: &Budget) -> Result<Option<u64>, Unsettled> {
    proof! {
        reveal(real_function);
        lemma_sign(ratio_of(*x).0, ratio_of(*x).1);
    }
    if x.top.is_zero() {
        return Ok(if y.top.is_zero() {
            crate::bounds::near(&whole(1))
        } else if y.top.is_below() {
            None
        } else {
            Some(0)
        });
    }
    let mut odd = false;
    if x.top.is_below() {
        let (times, rest) = whole_part(&y.top.size, &y.under);
        proof! {
            lemma_whole_exponent(ratio_of(*y).0, y.top.size.is(), y.under.is() as int, times.is() as int);
        }
        if rest {
            return Ok(None);
        }
        odd = is_odd(&times);
    }
    proof! {
        let (n, d) = (x.top.size.is() as int, x.under.is() as int);
        lemma_over_turned(n, d);
        lemma_opposite(n, d);
        lemma_power_turned(over(n, d), y.top.size.is(), y.under.is());
    }
    let r = if y.top.is_below() {
        power(&x.under, &x.top.size, &y.top.size, &y.under, budget)?
    } else {
        power(&x.top.size, &x.under, &y.top.size, &y.under, budget)?
    };
    Ok(if odd { opposite(r) } else { r })
}

/// Whether a number is odd.
#[verus_spec(r =>
    ensures
        r == (of.is() % 2 == 1),
)]
fn is_odd(of: &Big) -> bool {
    let _ = of.many();
    of.digit(0) % 2 == 1
}

/// A double with the other sign; a zero stays as it is.
#[verus_spec(r =>
    ensures
        r == formal::opposite(of),
)]
fn opposite(of: Option<u64>) -> Option<u64> {
    match of {
        Some(0) => of,
        Some(bits) if bits >= 0x8000_0000_0000_0000 => Some(bits - 0x8000_0000_0000_0000),
        Some(bits) => Some(bits + 0x8000_0000_0000_0000),
        None => None,
    }
}

verus! {

/// Between which powers of e a power lies: the logarithm times the exponent.
proof fn lemma_through_e(x: real, p: nat, q: nat, low: (int, int), high: (int, int))
    requires
        x > 0real,
        p > 0,
        q > 0,
        low.1 > 0,
        high.1 > 0,
        above_exp(over(low.0, low.1), x),
        below_exp(over(high.0, high.1), x),
    ensures
        between_powers(
            power_of(x, p as int, q),
            over(low.0 * p, low.1 * q),
            over(high.0 * p, high.1 * q),
        ),
{
    let (c, d) = (over(low.0, low.1), over(high.0, high.1));
    let (s, t) = (over(low.0 * p, low.1 * q), over(high.0 * p, high.1 * q));
    lemma_times(low.0, low.1, p as int, q as int);
    lemma_times(high.0, high.1, p as int, q as int);
    let of = power_of(x, p as int, q);
    assert forall|a: real| a >= 0real && #[trigger] below_exp(s, a) implies (of.below)(a) by {
        lemma_powers(c, x, p, s, a, q);
    }
    assert forall|b: real| b >= 0real && #[trigger] above_exp(t, b) implies (of.above)(b) by {
        lemma_powers(t, b, q, d, x, p);
    }
}

/// A fraction times another.
proof fn lemma_times(n: int, d: int, p: int, q: int)
    requires
        d > 0,
        q > 0,
    ensures
        d * q > 0,
        over(n * p, d * q) * q as real == over(n, d) * p as real,
{
    assert(d * q > 0) by (nonlinear_arith)
        requires
            d > 0,
            q > 0,
    ;
    lemma_over(n * p, d * q, 0, 1);
    lemma_over(n, d, 0, 1);
    lemma_product(n, p);
    lemma_product(d, q);
    let (x, y) = (over(n * p, d * q), over(n, d));
    let (nr, dr, pr, qr) = (n as real, d as real, p as real, q as real);
    assert((x * qr) * dr == (y * pr) * dr) by (nonlinear_arith)
        requires
            x * (dr * qr) == nr * pr,
            y * dr == nr,
    ;
    lemma_equal(x * qr, y * pr, dr);
}

/// 1 to any power, and any number to the power of 0.
proof fn lemma_one(x: real, p: nat, q: nat)
    requires
        x == 1real || p == 0,
    ensures
        (power_of(x, p as int, q).below)(over(1, 1)),
        (power_of(x, p as int, q).above)(over(1, 1)),
{
    lemma_whole(1);
    lemma_raised_one(p);
    lemma_raised_one(q);
}

} // verus!

/// A fraction above 0 to the power of one from 0 on.
#[verus_spec(r =>
    requires
        n.is() > 0,
        d.is() > 0,
        q.is() > 0,
    ensures
        r matches Ok(r) ==> r == formal::rounded_once(
            power_of(over(n.is() as int, d.is() as int), p.is() as int, q.is())),
)]
fn power(n: &Big, d: &Big, p: &Big, q: &Big, budget: &Budget) -> Result<Option<u64>, Unsettled> {
    proof_decl! { let ghost x = over(n.is() as int, d.is() as int); }
    proof! {
        lemma_over_turned(n.is() as int, d.is() as int);
        lemma_over(n.is() as int, d.is() as int, 1, 1);
        lemma_whole(1);
        lemma_power_apart(x, p.is() as int, q.is());
    }
    let none = matches!(p.cmp(&Big::of(0)), Ordering::Equal);
    if none || matches!(n.cmp(d), Ordering::Equal) {
        proof! { lemma_one(x, p.is(), q.is()); }
        return settled(&Bounds {
            low: whole(1),
            high: whole(1),
        });
    }
    if let Some(by) = exact(n, d, p, q) {
        return settled(&by);
    }
    let mut bits = FIRST_BITS;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n.is() > 0,
            d.is() > 0,
            p.is() > 0,
            q.is() > 0,
            x == over(n.is() as int, d.is() as int) > 0real,
            is_apart(power_of(x, p.is() as int, q.is())),
        decreases 2 * MOST_BITS - bits,
    ))]
    while 0 < bits && bits <= MOST_BITS {
        // The exponent of e may have as many as 11 bits before its point.
        if let Some(log) = log_of(n, d, bits + 11) {
            let (low, high) = (times(&log.low, p, q), times(&log.high, p, q));
            proof! { lemma_through_e(x, p.is(), q.is(), ratio_of(log.low), ratio_of(log.high)); }
            if let Ok(r) = e_to(&low, &high, bits) {
                return Ok(r);
            }
        }
        bits *= 2;
        closer(budget, bits)?;
    }
    Err(Unsettled)
}

/// A fraction times one from 0 on.
#[verus_spec(r =>
    requires
        of.under.is() > 0,
        q.is() > 0,
    ensures
        ratio_of(r) == (ratio_of(*of).0 * p.is(), ratio_of(*of).1 * q.is()),
        r.under.is() > 0,
)]
fn times(of: &Ratio, p: &Big, q: &Big) -> Ratio {
    proof! { lemma_times(ratio_of(*of).0, ratio_of(*of).1, p.is() as int, q.is() as int); }
    Ratio {
        top: of.top.by(p),
        under: of.under.times(q),
    }
}

verus! {

/// Two whole numbers and the same times a power of 2 make one fraction.
proof fn lemma_lowest(a: int, b: int, by: int)
    requires
        b > 0,
        by > 0,
    ensures
        b * by > 0,
        over(a * by, b * by) == over(a, b),
{
    assert(b * by > 0) by (nonlinear_arith)
        requires
            b > 0,
            by > 0,
    ;
    assert((a * by) * b == a * (b * by)) by (nonlinear_arith);
    lemma_over(a * by, b * by, a, b);
}

/// A root of the two sides of a fraction is one of the fraction.
proof fn lemma_root_of(a: int, b: int, i: nat, x: real)
    requires
        b > 0,
        raised_real(over(a * a, b * b), two_to(i)) == x,
    ensures
        raised_real(over(a, b), two_to(i + 1)) == x,
{
    let (r, s) = (over(a, b), over(a * a, b * b));
    assert(b * b > 0) by (nonlinear_arith)
        requires
            b > 0,
    ;
    lemma_product(a, a);
    lemma_product(b, b);
    lemma_over(a, b, 0, 1);
    lemma_over(a * a, b * b, 0, 1);
    let (ar, br) = (a as real, b as real);
    let bb = br * br;
    assert((r * r) * bb == s * bb) by (nonlinear_arith)
        requires
            r * br == ar,
            s * bb == ar * ar,
            bb == br * br,
    ;
    lemma_equal(r * r, s, bb);
    assert(raised_real(r, 2) == r * r) by {
        assert(raised_real(r, 0) == 1real);
        assert(raised_real(r, 1) == r * raised_real(r, 0));
        assert(raised_real(r, 2) == r * raised_real(r, 1));
    }
    lemma_raised_twice(r, 2, two_to(i));
    assert(two_to(i + 1) == 2 * two_to(i));
}

/// A power of both sides of a fraction is one of the fraction.
proof fn lemma_both_sides(a: int, b: int, n: nat, c: int, d: int)
    requires
        b > 0,
        d > 0,
        c as real == raised_real(a as real, n),
        d as real == raised_real(b as real, n),
    ensures
        over(c, d) == raised_real(over(a, b), n),
{
    let (r, s) = (over(a, b), over(c, d));
    lemma_over(a, b, 0, 1);
    lemma_over(c, d, 0, 1);
    lemma_raised_product(r, b as real, n);
    lemma_equal(s, raised_real(r, n), d as real);
}

/// The power that a power of a root is: `r^k` for `r` with `r^j = x` and
/// `p / q = k / j`.
proof fn lemma_exact(r: real, j: nat, x: real, p: nat, q: nat, k: nat)
    requires
        raised_real(r, j) == x,
        p * j == k * q,
    ensures
        raised_real(raised_real(r, k), q) == raised_to(x, p as int),
{
    lemma_raised_twice(r, k, q);
    lemma_raised_twice(r, j, p);
    assert(j * p == p * j) by (nonlinear_arith);
}

} // verus!

/// A power as a fraction, on both sides of itself, when it is a short one;
/// nothing when it is long, or none.
#[verus_spec(r =>
    requires
        numerator.is() > 0,
        divisor.is() > 0,
        by.is() > 0,
    ensures
        r matches Some(r) ==> crate::bounds::around(r,
            power_of(over(numerator.is() as int, divisor.is() as int), times.is() as int, by.is())),
)]
fn exact(numerator: &Big, divisor: &Big, times: &Big, by: &Big) -> Option<Bounds> {
    // The exponent is a whole number by 2^halvings: so many square roots have to
    // be fractions too.
    let (whole, halvings) = lowest(times, by);
    let halvings = halvings.as_power()?;
    if matches!(
        whole.cmp(&Big::of(u128::from(MOST_EXACT))),
        Ordering::Greater
    ) {
        return None;
    }
    let _ = whole.many();
    let digit = whole.digit(0);
    proof! { lemma_small(whole.is(), digit as nat, whole.from(1)); }
    let (mut above, mut below) = lowest(numerator, divisor);
    let mut done: u32 = 0;
    proof_decl! { let ghost x = over(numerator.is() as int, divisor.is() as int); }
    proof! {
        assert(two_to(0) == 1);
        let root = over(above.is() as int, below.is() as int);
        assert(raised_real(root, 1) == root * raised_real(root, 0));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            done <= halvings,
            above.is() > 0,
            below.is() > 0,
            raised_real(over(above.is() as int, below.is() as int), two_to(done as nat)) == x,
        decreases halvings - done,
    ))]
    while done < halvings {
        let (root, some) = whole_root(&above)?;
        let (other, more) = whole_root(&below)?;
        if some || more {
            return None;
        }
        proof! {
            assert(root.is() > 0 && other.is() > 0) by (nonlinear_arith)
                requires root.is() * root.is() > 0, other.is() * other.is() > 0;
            lemma_root_of(root.is() as int, other.is() as int, done as nat, x);
        }
        above = root;
        below = other;
        done += 1;
    }
    let bits = u64::from((long(&above) + long(&below)).saturating_sub(2));
    proof! {
        assert(bits * digit <= 0x20_0000 * 2300) by (nonlinear_arith)
            requires bits <= 0x20_0000, digit <= 2300;
    }
    if bits * u64::from(digit) > u64::from(MOST_EXACT) {
        return None;
    }
    let (top, under) = (to_the(&above, digit), to_the(&below, digit));
    proof! {
        lemma_raised_sign(below.is() as real, digit as nat);
        lemma_raised_sign(above.is() as real, digit as nat);
        lemma_both_sides(above.is() as int, below.is() as int, digit as nat, top.is() as int, under.is() as int);
        lemma_over(times.is() as int, by.is() as int, digit as int, two_to(halvings as nat) as int);
        lemma_exact(over(above.is() as int, below.is() as int), two_to(halvings as nat), x, times.is(), by.is(), digit as nat);
        lemma_over_turned(top.is() as int, under.is() as int);
    }
    let power = Ratio {
        top: Signed {
            minus: false,
            size: top,
        },
        under,
    };
    Some(Bounds {
        low: Ratio {
            top: Signed {
                minus: false,
                size: power.top.size.again(),
            },
            under: power.under.again(),
        },
        high: power,
    })
}

verus! {

/// A number below 2^32 is its one digit.
proof fn lemma_small(n: nat, digit: nat, above: nat)
    requires
        n < crate::big::base(),
        n == digit + crate::big::base() * above,
    ensures
        n == digit,
{
}

} // verus!

verus! {

/// A power from the one of half the exponent.
proof fn lemma_halves(x: real, many: nat, half: int, power: int)
    requires
        half as real == raised_real(x, many / 2),
        power as real == (if many % 2 == 1 {
            half as real * half as real * x
        } else {
            half as real * half as real
        }),
    ensures
        power as real == raised_real(x, many),
{
    let less = many / 2;
    lemma_raised_sum(x, less, less);
    if many % 2 == 1 {
        lemma_raised_sum(x, less + less, 1);
        assert(raised_real(x, 1) == x * raised_real(x, 0));
        assert(many == less + less + 1);
    } else {
        assert(many == less + less);
    }
}

} // verus!

/// A number to a power, by the power of half as much.
#[verus_spec(r =>
    ensures
        r.is() as real == raised_real(of.is() as real, many as nat),
    decreases many,
)]
fn to_the(of: &Big, many: u32) -> Big {
    if many == 0 {
        return Big::of(1);
    }
    let half = to_the(of, many / 2);
    // Without the zeros at its end, which each step would double.
    let square = half.times(&half).short();
    let power = if many % 2 == 1 {
        square.times(of)
    } else {
        square
    };
    proof! {
        let (h, o) = (half.is() as int, of.is() as int);
        lemma_product(h, h);
        lemma_product(h * h, o);
        lemma_halves(o as real, many as nat, h, power.is() as int);
    }
    power
}

/// The two sides of a fraction without the powers of 2 that both have.
#[verus_spec(r =>
    requires
        d.is() > 0,
    ensures
        over(r.0.is() as int, r.1.is() as int) == over(n.is() as int, d.is() as int),
        r.1.is() > 0,
        n.is() > 0 ==> r.0.is() > 0,
)]
fn lowest(n: &Big, d: &Big) -> (Big, Big) {
    let by = twos(n).min(twos(d));
    let ((a, some), (b, more)) = (n.halved(by), d.halved(by));
    if some || more {
        return (n.again(), d.again());
    }
    proof! {
        let t = two_to(by as nat) as int;
        lemma_two_to(by as nat, 0);
        assert(0 * t == 0);
        lemma_lowest(a.is() as int, b.is() as int, t);
    }
    (a, b)
}

/// How often 2 divides a number of a usual size: a guess and no more to
/// whoever uses it.
#[verus_spec(r =>
    ensures
        r <= 0x20_0000,
)]
fn twos(of: &Big) -> u32 {
    let mut out: u32 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= 0x8000,
            out == 32 * i,
        decreases 0x8000 - i,
    ))]
    while i < 0x8000 && of.digit(i) == 0 {
        i += 1;
        out += 32;
    }
    let mut last = of.digit(i);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out <= 0x20_0000,
        decreases last,
    ))]
    while last > 0 && last % 2 == 0 && out < 0x20_0000 {
        last /= 2;
        out += 1;
    }
    out
}
