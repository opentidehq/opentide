//! e to a power, between two fractions (specs/mir.md, "Roots, logarithms and
//! angles").
//!
//! `(1 + x/n)^n` is at most e to the power of `x`, and `1 / (1 - x/n)^n` at
//! least it. For `n = 2^k` each is a number squared `k` times, which is
//! computed in units of 2^-q and always rounded down. The two are apart by
//! some `x^2/n` of their size.

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::exact::{
    self as formal, Told, above_exp, below_exp, both_round, over, raised, raised_to,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::one_double::{is_apart, lemma_near_grows, lemma_rounds_once, rank};
#[cfg(verus_keep_ghost)]
use opentide_semantics::powers::{
    lemma_apart, lemma_equal, lemma_over, lemma_product, lemma_quotient, lemma_raised_grows,
    lemma_raised_one, lemma_raised_product, lemma_raised_sign, lemma_raised_sum, lemma_raised_to,
    lemma_raised_twice,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::two_to;

use crate::big::Big;
use crate::bounds::{Bounds, Unsettled, near, settled, whole_part};
#[cfg(verus_keep_ghost)]
use crate::bounds::{around, real_of};
use crate::ratio::{Ratio, Signed};
#[cfg(verus_keep_ghost)]
use crate::ratio::{ratio_of, signed_of};
#[cfg(verus_keep_ghost)]
use crate::rules::lemma_two_to;

/// From here on e to a power is past the greatest double, and below its
/// opposite nearer to 0 than to the least: 2^1100 is less than it.
#[verus_verify]
const FAR: u32 = 1100;

verus! {

// --- Powers of e and of others -----------------------------------------------
/// From powers of e to powers of what lies beside them: when e to the power of
/// `c` is at most `x`, and `b` at most e to the power of `d`, then `b^i` is at
/// most `x^j` where `d i` is `c j`.
pub(crate) proof fn lemma_powers(c: real, x: real, j: nat, d: real, b: real, i: nat)
    requires
        above_exp(c, x),
        below_exp(d, b),
        b >= 0real,
        i > 0,
        j > 0,
        d * i as real == c * j as real,
    ensures
        raised(b, i) <= raised(x, j),
{
    let n = choose|n: nat|
        n > 0 && n as real - c > 0real && x * #[trigger] raised(1real - c / n as real, n) >= 1real;
    let m = choose|m: nat|
        m > 0 && m as real + d > 0real && b <= #[trigger] raised(1real + d / m as real, m);
    let (u, v) = (1real + d / m as real, 1real - c / n as real);
    let all = d * i as real;
    let (mi, nj) = ((m * i) as nat, (n * j) as nat);
    lemma_product(m as int, i as int);
    lemma_product(n as int, j as int);
    let (mr, nr, ir, jr) = (m as real, n as real, i as real, j as real);
    assert(mr * ir > 0real && nr * jr > 0real) by (nonlinear_arith)
        requires
            mr > 0real,
            nr > 0real,
            ir > 0real,
            jr > 0real,
    ;
    lemma_same_share(d, mr, ir);
    lemma_same_share(c, nr, jr);
    assert(mr * ir + all > 0real) by (nonlinear_arith)
        requires
            all == d * ir,
            mr + d > 0real,
            ir > 0real,
    ;
    assert(nr * jr - all > 0real) by (nonlinear_arith)
        requires
            all == c * jr,
            nr - c > 0real,
            jr > 0real,
    ;
    lemma_apart(all, mi, nj);
    lemma_raised_twice(u, m, i);
    lemma_raised_twice(v, n, j);
    let (p, q) = (raised(u, m), raised(v, n));
    lemma_raised_grows(b, p, i);
    lemma_raised_product(x, q, j);
    lemma_raised_one(j);
    lemma_raised_grows(1real, x * q, j);
    lemma_quotient(c, nr);
    assert(v > 0real) by (nonlinear_arith)
        requires
            v == 1real - c / nr,
            (c / nr) * nr == c,
            nr - c > 0real,
            nr > 0real,
    ;
    lemma_raised_sign(v, n);
    lemma_raised_sign(q, j);
    let (pi, qj, xj, bi) = (raised(p, i), raised(q, j), raised(x, j), raised(b, i));
    assert(bi <= xj) by (nonlinear_arith)
        requires
            bi <= pi,
            pi * qj <= 1real,
            xj * qj >= 1real,
            qj > 0real,
    ;
}

/// A quotient with both sides times another number.
proof fn lemma_same_share(x: real, y: real, by: real)
    requires
        y > 0real,
        by > 0real,
    ensures
        (x * by) / (y * by) == x / y,
{
    assert(y * by > 0real) by (nonlinear_arith)
        requires
            y > 0real,
            by > 0real,
    ;
    lemma_quotient(x * by, y * by);
    lemma_quotient(x, y);
    let (p, q) = ((x * by) / (y * by), x / y);
    assert(p * (y * by) == q * (y * by)) by (nonlinear_arith)
        requires
            p * (y * by) == x * by,
            q * y == x,
    ;
    lemma_equal(p, q, y * by);
}

/// What lies on one side of a power of e lies, turned over, on the other side
/// of the opposite power.
pub(crate) proof fn lemma_turned_over(c: real, x: real)
    requires
        x > 0real,
    ensures
        below_exp(c, x) ==> above_exp(-c, 1real / x),
        above_exp(c, x) ==> below_exp(-c, 1real / x),
{
    let y = 1real / x;
    lemma_quotient(1real, x);
    if below_exp(c, x) {
        let n = choose|n: nat|
            n > 0 && n as real + c > 0real && x <= #[trigger] raised(1real + c / n as real, n);
        lemma_opposite_share(c, n as real);
        let p = raised(1real - (-c) / n as real, n);
        assert(y * p >= 1real) by (nonlinear_arith)
            requires
                y * x == 1real,
                p >= x,
                x > 0real,
        ;
    }
    if above_exp(c, x) {
        let n = choose|n: nat|
            n > 0 && n as real - c > 0real && x * #[trigger] raised(1real - c / n as real, n)
                >= 1real;
        lemma_opposite_share(c, n as real);
        let p = raised(1real + (-c) / n as real, n);
        assert(y <= p) by (nonlinear_arith)
            requires
                y * x == 1real,
                x * p >= 1real,
                x > 0real,
        ;
    }
}

/// The opposite of a quotient.
proof fn lemma_opposite_share(x: real, y: real)
    requires
        y > 0real,
    ensures
        (-x) / y == -(x / y),
{
    lemma_quotient(-x, y);
    lemma_quotient(x, y);
    let (p, q) = ((-x) / y, -(x / y));
    assert(p * y == q * y) by (nonlinear_arith)
        requires
            p * y == -x,
            (x / y) * y == x,
            q == -(x / y),
    ;
    lemma_equal(p, q, y);
}

/// A whole number as a fraction.
pub(crate) proof fn lemma_whole(n: int)
    ensures
        over(n, 1) == n as real,
{
    lemma_over(n, 1, 0, 1);
    assert(1int as real == 1real);
}

/// The opposite of a fraction.
pub(crate) proof fn lemma_opposite(n: int, d: int)
    requires
        d > 0,
    ensures
        over(-n, d) == -over(n, d),
{
    lemma_opposite_share(n as real, d as real);
}

/// 1 is e to the power of 0.
pub(crate) proof fn lemma_no_power()
    ensures
        below_exp(0real, 1real),
        above_exp(0real, 1real),
{
    lemma_raised_one(1);
    lemma_whole(1);
    let x = 0real;
    assert(1real + x / 1nat as real == 1real);
    lemma_last(1, 1, x, 1);
    assert(-x == x);
}

// --- Squaring ----------------------------------------------------------------
/// What the first number stands for: 1 and the share of `x`, rounded down.
proof fn lemma_first(u: int, v: int, falls: bool, part: int, g: int, k: int, t: int)
    requires
        v > 0,
        k > 0,
        g > 0,
        t == g * k,
        falls ==> part * v >= u * g && part < t,
        !falls ==> part * v <= u * g,
        u >= 0,
        part >= 0,
    ensures
        ({
            let x = if falls {
                -over(u, v)
            } else {
                over(u, v)
            };
            let c = if falls {
                t - part
            } else {
                t + part
            };
            &&& over(c, t) <= 1real + x / k as real
            &&& over(c, t) > 0real
            &&& k as real + x > 0real
        }),
{
    let x = if falls {
        -over(u, v)
    } else {
        over(u, v)
    };
    let c = if falls {
        t - part
    } else {
        t + part
    };
    assert(t > 0) by (nonlinear_arith)
        requires
            t == g * k,
            g > 0,
            k > 0,
    ;
    lemma_product(g, k);
    lemma_product(part, v);
    lemma_product(u, g);
    lemma_over(u, v, 0, 1);
    lemma_over(c, t, 0, 1);
    let (ur, vr, pr, gr, kr, tr, cr) = (
        u as real,
        v as real,
        part as real,
        g as real,
        k as real,
        t as real,
        c as real,
    );
    let (o, h, y) = (over(u, v), x / kr, over(c, t));
    lemma_quotient(x, kr);
    let e = 1real + h;
    // c / t against 1 + x / k, both times t v
    assert(tr * h == gr * x) by (nonlinear_arith)
        requires
            tr == gr * kr,
            h * kr == x,
    ;
    if falls {
        assert(pr >= gr * o) by (nonlinear_arith)
            requires
                pr * vr >= ur * gr,
                o * vr == ur,
                vr > 0real,
        ;
        assert(gr * x == -(gr * o)) by (nonlinear_arith)
            requires
                x == -o,
        ;
    } else {
        assert(pr <= gr * o) by (nonlinear_arith)
            requires
                pr * vr <= ur * gr,
                o * vr == ur,
                vr > 0real,
        ;
    }
    assert(cr <= tr + tr * h);
    assert(y <= e) by (nonlinear_arith)
        requires
            y * tr == cr,
            cr <= tr + tr * h,
            e == 1real + h,
            tr > 0real,
    ;
    assert(y > 0real) by (nonlinear_arith)
        requires
            y * tr == cr,
            cr > 0real,
            tr > 0real,
    ;
    assert(kr + x > 0real) by (nonlinear_arith)
        requires
            h * kr == x,
            1real + h > 0real,
            kr > 0real,
    ;
}

/// One squaring in units of 2^-q, rounded down to units of 2^h more.
proof fn lemma_squared(c: int, d: int, q: nat, h: nat, b: real, i: nat)
    requires
        h <= 2 * q,
        c >= 0,
        d >= 0,
        d * two_to(h) <= c * c,
        over(c, two_to(q) as int) <= raised(b, two_to(i)),
    ensures
        over(d, two_to((2 * q - h) as nat) as int) <= raised(b, two_to(i + 1)),
{
    let (t, u, w) = (two_to(q) as int, two_to((2 * q - h) as nat) as int, two_to(h) as int);
    lemma_two_to(q, q);
    lemma_two_to((2 * q - h) as nat, h);
    lemma_two_to(h, 0);
    let (x, y, p) = (over(c, t), over(d, u), raised(b, two_to(i)));
    lemma_raised_sum(b, two_to(i), two_to(i));
    assert(two_to(i + 1) == two_to(i) + two_to(i));
    lemma_product(d, w);
    lemma_product(c, c);
    lemma_product(t, t);
    lemma_product(u, w);
    lemma_over(c, t, 0, 1);
    lemma_over(0, 1, c, t);
    lemma_over(d, u, 0, 1);
    assert(over(0, 1) == 0real);
    let (cr, dr, tr, ur, wr) = (c as real, d as real, t as real, u as real, w as real);
    let uw = ur * wr;
    assert(uw > 0real) by (nonlinear_arith)
        requires
            uw == ur * wr,
            ur > 0real,
            wr > 0real,
    ;
    assert(y * uw <= (x * x) * uw) by (nonlinear_arith)
        requires
            y * ur == dr,
            x * tr == cr,
            dr * wr <= cr * cr,
            uw == ur * wr,
            uw == tr * tr,
    ;
    assert(y <= x * x) by (nonlinear_arith)
        requires
            y * uw <= (x * x) * uw,
            uw > 0real,
    ;
    assert(x * x <= p * p) by (nonlinear_arith)
        requires
            0real <= x <= p,
    ;
}

/// What the last number says of e to the power of `x`.
proof fn lemma_last(c: int, t: int, x: real, n: nat)
    requires
        c > 0,
        t > 0,
        n > 0,
        n as real + x > 0real,
        over(c, t) <= raised(1real + x / n as real, n),
    ensures
        below_exp(x, over(c, t)),
        above_exp(-x, over(t, c)),
{
    lemma_opposite_share(x, n as real);
    lemma_over(c, t, 0, 1);
    lemma_over(t, c, 0, 1);
    let (a, b, p) = (over(c, t), over(t, c), raised(1real - (-x) / n as real, n));
    let (cr, tr) = (c as real, t as real);
    assert(b > 0real && b * a == 1real) by (nonlinear_arith)
        requires
            a * tr == cr,
            b * cr == tr,
            cr > 0real,
            tr > 0real,
    ;
    assert(b * p >= 1real) by (nonlinear_arith)
        requires
            b * a == 1real,
            p >= a,
            b > 0real,
    ;
}

} // verus!

/// `(1 + x/n)^n` for the fraction `x` or for its opposite, and `n = 2^times`,
/// rounded down, and its units: 2^-q for the second number. Each step keeps
/// some `keep` bits. Nothing where rounding leaves nothing.
#[verus_spec(r =>
    requires
        under.is() > 0,
        times <= keep <= 2 * MOST_LONG,
    ensures
        r matches Some((r, units)) ==> {
            let x = if falls { -over(top.is() as int, under.is() as int) } else { over(top.is() as int, under.is() as int) };
            &&& r.is() > 0
            &&& below_exp(x, over(r.is() as int, two_to(units as nat) as int))
            &&& above_exp(-x, over(two_to(units as nat) as int, r.is() as int))
        },
)]
pub(crate) fn climbed(
    top: &Big,
    under: &Big,
    falls: bool,
    times: u32,
    keep: u32,
) -> Option<(Big, u32)> {
    let mut units = keep;
    let (part, more) = whole_part(&top.doubled(units - times), under);
    let one = Big::of(1).doubled(units);
    let part = if falls && more {
        part.plus(&Big::of(1))
    } else {
        part
    };
    proof_decl! {
        let ghost t = two_to(units as nat);
        let ghost n = two_to(times as nat);
        let ghost x = if falls { -over(top.is() as int, under.is() as int) } else { over(top.is() as int, under.is() as int) };
        let ghost b = 1real + x / n as real;
    }
    proof! {
        lemma_two_to((units - times) as nat, times as nat);
        lemma_two_to(times as nat, 0);
        lemma_two_to(units as nat, 0);
        assert(1 * t == t);
    }
    if falls && !matches!(part.cmp(&one), Ordering::Less) {
        return None;
    }
    let mut power = if falls {
        one.minus(&part)
    } else {
        one.plus(&part)
    };
    proof! {
        lemma_first(top.is() as int, under.is() as int, falls, part.is() as int, two_to((units - times) as nat) as int, n as int, t as int);
        assert(two_to(0) == 1);
        assert(raised(b, 1) == b * raised(b, 0));
    }
    let mut done: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            done <= times,
            units <= 2 * MOST_LONG,
            over(power.is() as int, two_to(units as nat) as int) <= raised(b, two_to(done as nat)),
        decreases times - done,
    ))]
    while done < times {
        let square = power.times(&power);
        let more = long(&square).saturating_sub(keep).min(2 * units);
        let (next, _) = square.halved(more);
        proof! { lemma_squared(power.is() as int, next.is() as int, units as nat, more as nat, b, done as nat); }
        power = next;
        units = 2 * units - more;
        if units > 2 * MOST_LONG {
            return None;
        }
        done += 1;
    }
    if matches!(power.cmp(&Big::of(0)), Ordering::Equal) {
        return None;
    }
    proof! {
        lemma_two_to(units as nat, 0);
        lemma_last(power.is() as int, two_to(units as nat) as int, x, n);
    }
    Some((power, units))
}

// --- Far from 0 --------------------------------------------------------------
/// Whether a fraction is `FAR` from 0, or farther.
#[verus_spec(r =>
    ensures
        r == (of.top.size.is() >= FAR * of.under.is()),
)]
fn is_far(of: &Ratio) -> bool {
    !matches!(
        of.top.size.cmp(&of.under.times_digit(FAR, 0)),
        Ordering::Less
    )
}

verus! {

/// A power of 2 as one of whole numbers.
proof fn lemma_two_raised(n: nat)
    ensures
        raised(2real, n) == two_to(n) as real,
    decreases n,
{
    if n > 0 {
        lemma_two_raised((n - 1) as nat);
    }
}

/// A power of a whole number is one.
proof fn lemma_whole_raised(m: int, x: real, n: nat) -> (r: int)
    requires
        x == m as real,
        m >= 0,
    ensures
        raised(x, n) == r as real,
        r >= 0,
    decreases n,
{
    if n == 0 {
        1
    } else {
        let less = lemma_whole_raised(m, x, (n - 1) as nat);
        lemma_product(m, less);
        assert(m * less >= 0) by (nonlinear_arith)
            requires
                m >= 0,
                less >= 0,
        ;
        m * less
    }
}

/// Some whole number is at least e to a power.
proof fn lemma_some_above(u: int, v: int) -> (r: int)
    requires
        v > 0,
    ensures
        r >= 0,
        above_exp(over(u, v), r as real),
{
    // 1 - (u/v)/n is (n v - u)/(n v), and so at least 1/(n v)
    let n = (if u > 0 {
        u + 1
    } else {
        1
    }) as nat;
    let x = over(u, v);
    lemma_over(u, v, n as int, 1);
    lemma_over(n as int, 1, u, v);
    assert(over(n as int, 1) == n as real);
    let w = n as int * v;
    assert(w >= u + 1 && w > 0) by (nonlinear_arith)
        requires
            w == n as int * v,
            n >= u + 1,
            n >= 1,
            v >= 1,
    ;
    lemma_product(n as int, v);
    let nr = n as real;
    let vr = v as real;
    let wr = w as real;
    let ur = u as real;
    let h = x / nr;
    lemma_quotient(x, nr);
    let s = 1real - h;
    assert(wr * s == wr - ur) by (nonlinear_arith)
        requires
            wr == nr * vr,
            s == 1real - h,
            h * nr == x,
            x * vr == ur,
    ;
    assert(nr - x > 0real) by (nonlinear_arith)
        requires
            x * vr == ur,
            nr * vr >= ur + 1real,
            vr > 0real,
    ;
    let r = lemma_whole_raised(w, wr, n);
    lemma_raised_product(wr, s, n);
    lemma_raised_one(n);
    lemma_raised_grows(1real, wr * s, n);
    r
}

/// 0 is at most e to any power.
proof fn lemma_none_below(u: int, v: int)
    requires
        v > 0,
    ensures
        below_exp(over(u, v), 0real),
{
    let r = lemma_some_above(-u, v);
    let x = over(u, v);
    lemma_over(u, v, -u, v);
    lemma_opposite_share(u as real, v as real);
    assert(over(-u, v) == -x);
    let n = choose|n: nat|
        n > 0 && n as real - (-x) > 0real && r as real * #[trigger] raised(
            1real - (-x) / n as real,
            n,
        ) >= 1real;
    lemma_opposite_share(x, n as real);
    lemma_quotient(x, n as real);
    let (h, nr) = (x / n as real, n as real);
    assert(1real + h > 0real) by (nonlinear_arith)
        requires
            h * nr == x,
            nr + x > 0real,
            nr > 0real,
    ;
    lemma_raised_sign(1real + h, n);
}

/// 2^1100 is at most e to a power from 1100 on, and its inverse at least the
/// opposite power.
proof fn lemma_far(x: real)
    requires
        x >= 1100real,
    ensures
        below_exp(x, two_to(1100) as real),
        above_exp(-x, over(1, two_to(1100) as int)),
{
    let n = 1100nat;
    let nr = n as real;
    lemma_quotient(x, nr);
    let h = x / nr;
    assert(h >= 1real) by (nonlinear_arith)
        requires
            h * nr == x,
            x >= nr,
            nr > 0real,
    ;
    lemma_two_raised(n);
    lemma_raised_grows(2real, 1real + h, n);
    lemma_two_to(n, 0);
    let t = two_to(n) as int;
    lemma_whole(t);
    lemma_last(t, 1, x, n);
}

/// What far from 0 is, as a number.
proof fn lemma_far_real(u: int, v: int)
    requires
        v > 0,
        u >= 1100 * v,
    ensures
        over(u, v) >= 1100real,
        over(-u, v) == -over(u, v),
{
    lemma_over(1100, 1, u, v);
    assert(over(1100, 1) == 1100real);
    lemma_opposite_share(u as real, v as real);
}

/// Whether a value is at least what e to the power of `s` is, and at most what
/// it is to the power of `t`.
pub open(crate) spec fn between_powers(of: Told, s: real, t: real) -> bool {
    &&& forall|a: real| a >= 0real && #[trigger] below_exp(s, a) ==> (of.below)(a)
    &&& forall|b: real| b >= 0real && #[trigger] above_exp(t, b) ==> (of.above)(b)
}

/// A value from 2^1100 on is past the greatest double.
proof fn lemma_past(of: Told, m: int)
    requires
        is_apart(of),
        near_int(two_to(1100) as int) is None,
        (of.below)(two_to(1100) as real),
        (of.above)(m as real),
    ensures
        formal::rounded_once(of) is None,
{
    let t = two_to(1100) as int;
    lemma_two_to(1100, 0);
    lemma_whole(t);
    lemma_whole(m);
    lemma_near_grows(t, 1, m, 1);
    assert(both_round(of, None, t, 1, m, 1));
    lemma_rounds_once(of, None);
}

/// The double nearest to a whole number.
spec fn near_int(n: int) -> Option<u64> {
    formal::near(n, 1)
}

} // verus!

/// The double nearest to a value between e to the power of one fraction and to
/// that of another, `None` past the greatest; `Unsettled` when the bits
/// do not tell.
#[verus_spec(r =>
    requires
        low.under.is() > 0,
        high.under.is() > 0,
    ensures
        r matches Ok(r) ==> forall|of: Told| is_apart(of) && between_powers(of, real_of(*low), real_of(*high))
            ==> #[trigger] formal::rounded_once(of) == r,
)]
pub(crate) fn e_to(low: &Ratio, high: &Ratio, bits: u32) -> Result<Option<u64>, Unsettled> {
    let (falls, sinks) = (low.top.is_below(), high.top.is_below());
    let far = Big::of(1).doubled(FAR);
    proof! {
        assert(1 * two_to(1100) == two_to(1100));
        lemma_two_to(1100, 0);
        lemma_opposite_share(low.top.size.is() as real, low.under.is() as real);
        lemma_opposite_share(high.top.size.is() as real, high.under.is() as real);
    }
    if !falls && is_far(low) {
        return past(low, high, far);
    }
    if sinks && is_far(high) {
        let by = Bounds {
            low: whole(Big::of(0)),
            high: Ratio {
                top: whole(Big::of(1)).top,
                under: far,
            },
        };
        proof! {
            lemma_none_below(ratio_of(*low).0, ratio_of(*low).1);
            lemma_far_real(high.top.size.is() as int, high.under.is() as int);
            lemma_far(-real_of(*high));
            assert(over(0, 1) == 0real);
            lemma_over(1, two_to(1100) as int, 0, 1);
        }
        return settled(&by);
    }
    let (k, keep) = steps(low, bits);
    let Some((under, q)) = climbed(&low.top.size, &low.under, falls, k, keep) else {
        return Err(Unsettled);
    };
    let (k, keep) = steps(high, bits);
    let Some((least, p)) = climbed(&high.top.size, &high.under, !sinks, k, keep) else {
        return Err(Unsettled);
    };
    let by = Bounds {
        low: Ratio {
            top: whole(under).top,
            under: Big::of(1).doubled(q),
        },
        high: Ratio {
            top: whole(Big::of(1).doubled(p)).top,
            under: least,
        },
    };
    proof! {
        lemma_two_to(q as nat, 0);
        lemma_two_to(p as nat, 0);
        assert(1 * two_to(q as nat) == two_to(q as nat) && 1 * two_to(p as nat) == two_to(p as nat));
        lemma_over(0, 1, ratio_of(by.low).0, ratio_of(by.low).1);
        lemma_over(0, 1, ratio_of(by.high).0, ratio_of(by.high).1);
        assert(over(0, 1) == 0real);
    }
    settled(&by)
}

/// A whole number as a fraction.
#[verus_spec(r =>
    ensures
        ratio_of(r) == (n.is() as int, 1int),
        r.top.size.is() == n.is(),
)]
fn whole(n: Big) -> Ratio {
    Ratio {
        top: Signed {
            minus: false,
            size: n,
        },
        under: Big::of(1),
    }
}

/// The answer for a value from 2^1100 on.
#[verus_spec(r =>
    requires
        low.under.is() > 0,
        high.under.is() > 0,
        signed_of(low.top) >= FAR * low.under.is(),
        far.is() == two_to(1100),
    ensures
        r matches Ok(r) ==> forall|of: Told| is_apart(of) && between_powers(of, real_of(*low), real_of(*high))
            ==> #[trigger] formal::rounded_once(of) == r,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof reads them")
)]
fn past(low: &Ratio, high: &Ratio, far: Big) -> Result<Option<u64>, Unsettled> {
    if near(&whole(far)).is_some() {
        return Err(Unsettled);
    }
    proof! {
        lemma_far_real(ratio_of(*low).0, ratio_of(*low).1);
        lemma_far(real_of(*low));
        let m = lemma_some_above(ratio_of(*high).0, ratio_of(*high).1);
        assert forall|of: Told| is_apart(of) && between_powers(of, real_of(*low), real_of(*high))
            implies #[trigger] formal::rounded_once(of) == None::<u64> by {
            lemma_past(of, m);
        }
    }
    Ok(None)
}

/// How often to square for so many bits of e to a power, and how many bits to
/// keep: a choice that no proof rests on.
#[verus_spec(r =>
    ensures
        r.0 <= r.1 <= MOST_LONG,
)]
fn steps(of: &Ratio, bits: u32) -> (u32, u32) {
    let bits = bits.min(0x1_0000);
    let k = bits + 2 * bits_of(most_whole(of)) + 2;
    // Each squaring doubles the error of rounding.
    (k, k + bits + 8)
}

/// The whole part of the size of a fraction, or `FAR` when it is that far.
#[verus_spec(r =>
    ensures
        r <= FAR,
)]
fn most_whole(of: &Ratio) -> u32 {
    let mut low: u32 = 0;
    let mut high: u32 = FAR;
    // Between the two, by halves.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            low <= high <= FAR,
        decreases high - low,
    ))]
    while low < high {
        let half = low + (high - low) / 2 + 1;
        let half = if half > high { high } else { half };
        if matches!(
            of.top.size.cmp(&of.under.times_digit(half, 0)),
            Ordering::Less
        ) {
            high = half - 1;
        } else {
            low = half;
        }
    }
    low
}

/// How many bits a number has.
#[verus_spec(r =>
    ensures
        r <= 32,
)]
pub(crate) fn bits_of(n: u32) -> u32 {
    let mut rest = n;
    let mut many: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            many <= 32,
        decreases rest,
    ))]
    while rest > 0 && many < 32 {
        rest /= 2;
        many += 1;
    }
    many
}

/// The most bits that a fraction is read to have.
#[verus_verify]
pub(crate) const MOST_LONG: u32 = 0x10_0000;

/// How many bits a number has, or `MOST_LONG`.
#[verus_spec(r =>
    ensures
        r <= MOST_LONG,
)]
pub(crate) fn long(of: &Big) -> u32 {
    let many = of.length();
    if many == 0 {
        return 0;
    }
    if many > 0x7fff {
        return MOST_LONG;
    }
    #[expect(clippy::cast_possible_truncation, reason = "it is small")]
    let below = (many - 1) as u32 * 32;
    below + bits_of(of.digit(many - 1))
}
