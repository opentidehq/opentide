//! Where the point at an angle lies on the circle: its cosine and its sine,
//! but for a known error (specs/mir.md, "Roots, logarithms and angles").
//!
//! The point at the angle `x` is the limit of `(1 + ix/n)^n`, and for
//! `n = 2^k` that is `k` squarings, whatever the size of `x`. They are done in
//! whole numbers of a small unit, and the error of each is carried along.

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::exact::{Point, at_angle, may_be_at, off, over, product, repeated, turned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::powers::{lemma_equal, lemma_over, lemma_product, lemma_quotient};
#[cfg(verus_keep_ghost)]
use opentide_semantics::turns::{lemma_repeated_twice, step};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::two_to;

use crate::big::Big;
#[cfg(verus_keep_ghost)]
use crate::bounds::real_of;
use crate::bounds::{MOST_BITS, whole_part};
#[cfg(verus_keep_ghost)]
use crate::ratio::signed_of;
use crate::ratio::{Ratio, Signed};
#[cfg(verus_keep_ghost)]
use crate::rules::lemma_two_to;

/// A square of the plane that a point lies in, in units of `2^-scale`.
#[verus_verify]
pub(crate) struct Spot {
    /// Its middle, from left to right.
    pub across: Signed,
    /// Its middle, from below to above.
    pub up: Signed,
    /// How far it reaches from there on each side.
    pub off: Big,
    /// The unit.
    pub scale: u32,
}

verus! {

/// Whether a number is no further than that from a whole one.
pub open(crate) spec fn nears(x: real, n: int, far: int) -> bool {
    n as real - far as real <= x <= n as real + far as real
}

/// Whether a point lies in a square.
pub open(crate) spec fn lies_in(p: Point, s: Spot) -> bool {
    let unit = two_to(s.scale as nat) as real;
    &&& nears(p.across * unit, signed_of(s.across), s.off.is() as int)
    &&& nears(p.up * unit, signed_of(s.up), s.off.is() as int)
}

/// Whether the point at an angle is known to lie in a square.
pub open(crate) spec fn spots(s: Spot, x: real) -> bool {
    exists|k: nat| #[trigger] all_in(s, x, k)
}

/// Whether every point does that `k` squarings leave.
pub open(crate) spec fn all_in(s: Spot, x: real, k: nat) -> bool {
    x * x <= two_to(k) as real && forall|p: Point| #[trigger] may_be_at(x, k, p) ==> lies_in(p, s)
}

/// What holds of every point of the square holds at the angle.
pub(crate) proof fn lemma_spots(s: Spot, x: real, is: spec_fn(Point) -> bool)
    requires
        spots(s, x),
        forall|p: Point| #[trigger] lies_in(p, s) ==> is(p),
    ensures
        at_angle(x, is),
{
    let k = choose|k: nat| #[trigger] all_in(s, x, k);
    assert(opentide_semantics::exact::all_at(x, k, is));
}

/// A power of 2 as a number, and twice it.
proof fn lemma_unit(q: nat)
    ensures
        two_to(q) as real >= 1real,
        q > 0 ==> two_to(q) as real == 2real * two_to((q - 1) as nat) as real,
{
    lemma_two_to(q, 0);
}

/// How far a square's parts are from those of a square nearby: `x` and `y` are
/// at most `e` from `c` and `s`.
proof fn lemma_products(x: real, y: real, c: real, s: real, e: real, size: real)
    requires
        c - e <= x <= c + e,
        s - e <= y <= s + e,
        e >= 0real,
        size >= c && size >= -c,
    ensures
        ({
            let far = e * (size + (if s < 0real {
                -s
            } else {
                s
            }) + e);
            &&& -2real * far <= (x * x - y * y) - (c + s) * (c - s) <= 2real * far
            &&& -far <= x * y - c * s <= far
        }),
{
    let (a, b) = (x - c, y - s);
    let t = if s < 0real {
        -s
    } else {
        s
    };
    let (ec, es, ee) = (e * size, e * t, e * e);
    assert(e * (size + t + e) == ec + es + ee) by (nonlinear_arith)
        requires
            ec == e * size,
            es == e * t,
            ee == e * e,
    ;
    lemma_two_products(a, c, e, size);
    lemma_two_products(b, s, e, t);
    lemma_two_products(b, c, e, size);
    lemma_two_products(a, s, e, t);
    lemma_two_products(a, a, e, e);
    lemma_two_products(b, b, e, e);
    lemma_two_products(a, b, e, e);
    assert(a * a >= 0real && b * b >= 0real) by (nonlinear_arith);
    assert(x * x == c * c + 2real * (a * c) + a * a) by (nonlinear_arith)
        requires
            x == c + a,
    ;
    assert(y * y == s * s + 2real * (b * s) + b * b) by (nonlinear_arith)
        requires
            y == s + b,
    ;
    assert((c + s) * (c - s) == c * c - s * s) by (nonlinear_arith);
    assert(x * y == c * s + b * c + a * s + a * b) by (nonlinear_arith)
        requires
            x == c + a,
            y == s + b,
    ;
}

/// A product is no greater than that of what its factors are at most.
proof fn lemma_two_products(a: real, b: real, c: real, d: real)
    requires
        -c <= a <= c,
        -d <= b <= d,
    ensures
        -(c * d) <= a * b <= c * d,
{
    assert(-(c * d) <= a * b <= c * d) by (nonlinear_arith)
        requires
            -c <= a <= c,
            -d <= b <= d,
    ;
}

/// The error of a square, and what cutting it adds, in whole units.
proof fn lemma_total(
    x: real,
    y: real,
    reach: real,
    far: real,
    half: real,
    unit: real,
    off: real,
    some: bool,
    lost: bool,
)
    requires
        unit == 2real * half,
        half > 0real,
        -2real * reach <= x <= 2real * reach,
        -unit <= y <= unit,
        !lost ==> y == 0real,
        reach <= (far + 1real) * half,
        !some ==> reach == far * half,
        off == far + (if some {
            1real
        } else {
            0real
        }) + (if lost {
            1real
        } else {
            0real
        }),
    ensures
        -(off * unit) <= x + y <= off * unit,
{
    let all = far * half;
    assert((far + 1real) * half == all + half) by (nonlinear_arith)
        requires
            all == far * half,
    ;
    assert(far * unit == 2real * all && (far + 1real) * unit == 2real * all + unit && (far + 2real)
        * unit == 2real * all + 2real * unit) by (nonlinear_arith)
        requires
            all == far * half,
            unit == 2real * half,
    ;
}

/// A number whose multiple is near that of a whole number is near it.
proof fn lemma_cut(z: real, n: int, far: int, unit: real)
    requires
        unit > 0real,
        -(far as real * unit) <= z * unit - n as real * unit <= far as real * unit,
    ensures
        nears(z, n, far),
{
    let (m, f) = (n as real, far as real);
    assert(m - f <= z <= m + f) by (nonlinear_arith)
        requires
            unit > 0real,
            -(f * unit) <= z * unit - m * unit <= f * unit,
    ;
}

} // verus!

/// A number cut to a power of 2, towards 0, and whether that lost anything.
#[verus_spec(r =>
    ensures
        ({
            let (n, m, by) = (signed_of(*of), signed_of(r.0), two_to(power as nat) as int);
            &&& -by <= n - m * by <= by
            &&& !r.1 ==> n == m * by
        }),
)]
fn cut(of: &Signed, power: u32) -> (Signed, bool) {
    let (size, more) = of.size.halved(power);
    proof! {
        let (m, by) = (size.is() as int, two_to(power as nat) as int);
        assert((m + 1) * by == m * by + by && (-m) * by == -(m * by)) by (nonlinear_arith);
    }
    (
        Signed {
            minus: of.minus,
            size,
        },
        more,
    )
}

/// The square that the product of a point with itself lies in, for a point of
/// a square.
#[verus_spec(r =>
    requires
        s.scale > 0,
    ensures
        r.scale == s.scale,
        forall|p: Point| #[trigger] lies_in(p, s) ==> lies_in(product(p, p), r),
)]
fn squared(s: Spot) -> Spot {
    proof_decl! { let ghost was = s; }
    let Spot {
        across: c,
        up: s,
        off: e,
        scale,
    } = s;
    let reach = c.size.plus(&s.size).plus(&e);
    let (up, lost) = cut(&c.times(&s), scale - 1);
    let (across, too) = cut(&c.plus(&s).times(&c.plus(&s.turned())), scale);
    let (far, some) = e.times(&reach).halved(scale - 1);
    let more = (if some { 1 } else { 0 }) + (if lost || too { 1 } else { 0 });
    let r = Spot {
        across,
        up,
        off: far.plus(&Big::of(more)),
        scale,
    };
    proof! {
        assert forall|p: Point| #[trigger] lies_in(p, was) implies lies_in(product(p, p), r) by {
            lemma_squared(p, was, r, far.is() as int, some, lost || too);
        }
    }
    r
}

verus! {

/// Why the square of a point lies in the square that `squared` gives.
#[verifier::spinoff_prover]
proof fn lemma_squared(p: Point, s: Spot, r: Spot, far: int, some: bool, lost: bool)
    requires
        s.scale > 0,
        r.scale == s.scale,
        lies_in(p, s),
        far >= 0,
        r.off.is() == far + (if some {
            1int
        } else {
            0
        }) + (if lost {
            1int
        } else {
            0
        }),
        ({
            let (c, u, e) = (signed_of(s.across), signed_of(s.up), s.off.is() as int);
            let (unit, half) = (
                two_to(s.scale as nat) as int,
                two_to((s.scale - 1) as nat) as int,
            );
            let (a, b) = ((c + u) * (c - u), c * u);
            let (m, n) = (signed_of(r.across), signed_of(r.up));
            let all = e * (s.across.size.is() + s.up.size.is() + e);
            &&& -unit <= a - m * unit <= unit
            &&& -half <= b - n * half <= half
            &&& !lost ==> a == m * unit && b == n * half
            &&& all <= (far + 1) * half
            &&& !some ==> all == far * half
        }),
    ensures
        lies_in(product(p, p), r),
{
    let (c, u, e) = (signed_of(s.across), signed_of(s.up), s.off.is() as int);
    let (unit, half) = (two_to(s.scale as nat) as int, two_to((s.scale - 1) as nat) as int);
    let (m, n) = (signed_of(r.across), signed_of(r.up));
    lemma_unit(s.scale as nat);
    let (v, h) = (unit as real, half as real);
    let (x, y) = (p.across * v, p.up * v);
    let (cr, ur, er) = (c as real, u as real, e as real);
    let size = s.across.size.is() as int;
    let other = s.up.size.is() as int;
    lemma_products(x, y, cr, ur, er, size as real);
    // The whole numbers of the code, as numbers.
    let (a, b) = ((c + u) * (c - u), c * u);
    let all = e * (size + other + e);
    lemma_product(c + u, c - u);
    lemma_product(c, u);
    lemma_product(e, size + other + e);
    lemma_product(m, unit);
    lemma_product(n, half);
    lemma_product(far, half);
    lemma_product(far + 1, half);
    let reach = er * (size as real + (if ur < 0real {
        -ur
    } else {
        ur
    }) + er);
    assert(reach == all as real);
    // The parts of the product.
    let q = product(p, p);
    let (z, w) = (q.across * v, q.up * v);
    assert(z * v == x * x - y * y) by (nonlinear_arith)
        requires
            z == (p.across * p.across - p.up * p.up) * v,
            x == p.across * v,
            y == p.up * v,
    ;
    assert(w * v == 2real * (x * y)) by (nonlinear_arith)
        requires
            w == (p.across * p.up + p.up * p.across) * v,
            x == p.across * v,
            y == p.up * v,
    ;
    let (fr, mr, nr) = (far as real, m as real, n as real);
    let o = r.off.is() as real;
    let (ar, br) = (a as real, b as real);
    assert(ar == (cr + ur) * (cr - ur) && br == cr * ur);
    lemma_total(z * v - ar, ar - mr * v, reach, fr, h, v, o, some, lost);
    lemma_total(w * v - 2real * br, 2real * (br - nr * h), reach, fr, h, v, o, some, lost);
    assert(nr * v == 2real * (nr * h)) by (nonlinear_arith)
        requires
            v == 2real * h,
    ;
    lemma_cut(z, m, r.off.is() as int, v);
    lemma_cut(w, n, r.off.is() as int, v);
}

} // verus!

/// The square that the first step towards an angle lies in, `(1, x/2^k)`.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
    ensures
        r.scale == scale,
        lies_in(step(real_of(*x), k as nat), r),
)]
fn first(x: &Ratio, k: u32, scale: u32) -> Spot {
    let under = x.under.doubled(k);
    proof! {
        lemma_two_to(k as nat, 0);
        assert(x.under.is() * two_to(k as nat) > 0) by (nonlinear_arith)
            requires
                x.under.is() > 0,
                two_to(k as nat) >= 1;
    }
    let (size, some) = whole_part(&x.top.size.doubled(scale), &under);
    let r = Spot {
        across: Signed {
            minus: false,
            size: Big::of(1).doubled(scale),
        },
        up: Signed {
            minus: x.top.minus,
            size,
        },
        off: Big::of(if some { 1 } else { 0 }),
        scale,
    };
    proof! {
        lemma_first(
            signed_of(x.top), x.under.is() as int, k as nat, scale as nat,
            x.top.minus, x.top.size.is() as int, size.is() as int, some,
        );
    }
    r
}

verus! {

/// The share of an angle in units, cut towards 0.
proof fn lemma_first(
    n: int,
    d: int,
    k: nat,
    scale: nat,
    minus: bool,
    size: int,
    whole: int,
    some: bool,
)
    requires
        d > 0,
        n == if minus {
            -size
        } else {
            size
        },
        whole * (d * two_to(k)) <= size * two_to(scale) <= (whole + 1) * (d * two_to(k)),
        !some ==> size * two_to(scale) == whole * (d * two_to(k)),
    ensures
        ({
            let p = step(over(n, d), k);
            let unit = two_to(scale) as real;
            let far = if some {
                1int
            } else {
                0
            };
            &&& p.across * unit == (1 * two_to(scale)) as real
            &&& nears(
                p.up * unit,
                if minus {
                    -whole
                } else {
                    whole
                },
                far,
            )
        }),
{
    let x = over(n, d);
    let (t, u) = (two_to(k) as int, two_to(scale) as int);
    lemma_unit(k);
    lemma_unit(scale);
    lemma_over(n, d, 0, 1);
    let (tr, ur, dr) = (t as real, u as real, d as real);
    lemma_quotient(x, tr);
    let share = x / tr;
    let m = if minus {
        -whole
    } else {
        whole
    };
    let by = d * t;
    let z = share * ur;
    lemma_product(d, t);
    lemma_product(n, u);
    lemma_product(m, by);
    let b = by as real;
    assert(b > 0real) by (nonlinear_arith)
        requires
            b == dr * tr,
            dr > 0real,
            tr >= 1real,
    ;
    assert(z * b == n as real * ur) by (nonlinear_arith)
        requires
            z == share * ur,
            b == dr * tr,
            share * tr == x,
            x * dr == n as real,
    ;
    let far = if some {
        1int
    } else {
        0
    };
    assert(-(far * by) <= n * u - m * by <= far * by) by {
        assert((whole + 1) * by == whole * by + by && (-whole) * by == -(whole * by) && (-size) * u
            == -(size * u) && 1 * by == by && 0 * by == 0) by (nonlinear_arith);
    }
    lemma_product(far, by);
    lemma_cut(z, m, far, b);
}

/// The point that the squarings have come to lies near that at the angle.
proof fn lemma_last(
    (n, d): (int, int),
    size: int,
    (nn, dd): (int, int),
    k: nat,
    scale: nat,
    whole: int,
    some: bool,
)
    requires
        d > 0,
        size == n || size == -n,
        nn == size * size,
        dd == d * d,
        nn <= dd * two_to(k),
        nn * two_to(scale) <= (whole + 1) * (dd * two_to(k)),
        !some ==> nn * two_to(scale) == whole * (dd * two_to(k)),
    ensures
        ({
            let x = over(n, d);
            &&& x * x <= two_to(k) as real
            &&& off(x, k) * two_to(scale) as real <= (whole + if some {
                1int
            } else {
                0
            }) as real
        }),
{
    let x = over(n, d);
    let (t, u) = (two_to(k) as int, two_to(scale) as int);
    lemma_unit(k);
    lemma_over(n, d, 0, 1);
    let (tr, dr, nr) = (t as real, d as real, n as real);
    assert(nn == n * n) by (nonlinear_arith)
        requires
            nn == size * size,
            size == n || size == -n,
    ;
    lemma_product(n, n);
    lemma_product(d, d);
    let (ddr, nnr, xx) = (dd as real, nn as real, x * x);
    assert(ddr > 0real) by (nonlinear_arith)
        requires
            ddr == dr * dr,
            dr > 0real,
    ;
    assert(xx * ddr == nnr) by (nonlinear_arith)
        requires
            xx == x * x,
            ddr == dr * dr,
            nnr == nr * nr,
            x * dr == nr,
    ;
    lemma_quotient(xx, tr);
    lemma_share(xx, off(x, k), nn, dd, t, u, whole, some);
}

/// The square of an angle, `nn / dd`, and its share, in units.
proof fn lemma_share(
    xx: real,
    share: real,
    nn: int,
    dd: int,
    t: int,
    unit: int,
    whole: int,
    some: bool,
)
    requires
        dd > 0,
        t > 0,
        xx * dd as real == nn as real,
        share * t as real == xx,
        nn <= dd * t,
        nn * unit <= (whole + 1) * (dd * t),
        !some ==> nn * unit == whole * (dd * t),
    ensures
        xx <= t as real,
        share * unit as real <= (whole + if some {
            1int
        } else {
            0
        }) as real,
{
    let far = whole + if some {
        1int
    } else {
        0
    };
    let by = dd * t;
    lemma_product(dd, t);
    lemma_product(nn, unit);
    lemma_product(far, by);
    let (d, tr, n, u, b) = (dd as real, t as real, nn as real, unit as real, by as real);
    assert(xx <= tr) by (nonlinear_arith)
        requires
            xx * d <= d * tr,
            d > 0real,
    ;
    assert((share * u) * b == n * u) by (nonlinear_arith)
        requires
            b == d * tr,
            share * tr == xx,
            xx * d == n,
    ;
    assert(b > 0real) by (nonlinear_arith)
        requires
            b == d * tr,
            d > 0real,
            tr > 0real,
    ;
    let f = far as real;
    assert(share * u <= f) by (nonlinear_arith)
        requires
            (share * u) * b <= f * b,
            b > 0real,
    ;
}

/// A square with room for how far the limit is.
proof fn lemma_wider(x: real, k: nat, s: Spot, r: Spot, far: int)
    requires
        lies_in(turned(x, k), s),
        off(x, k) * two_to(s.scale as nat) as real <= far as real,
        r.scale == s.scale,
        r.across == s.across,
        r.up == s.up,
        r.off.is() == s.off.is() + far,
        x * x <= two_to(k) as real,
    ensures
        all_in(r, x, k),
{
    let unit = two_to(s.scale as nat) as real;
    lemma_unit(s.scale as nat);
    let (q, o) = (turned(x, k), off(x, k));
    assert forall|p: Point| #[trigger] may_be_at(x, k, p) implies lies_in(p, r) by {
        lemma_moved(p.across, q.across, o, unit);
        lemma_moved(p.up, q.up, o, unit);
    }
}

/// Two numbers that are near each other, in units.
proof fn lemma_moved(a: real, b: real, o: real, unit: real)
    requires
        b - o <= a <= b + o,
        unit > 0real,
    ensures
        b * unit - o * unit <= a * unit <= b * unit + o * unit,
{
    assert(b * unit - o * unit <= a * unit <= b * unit + o * unit) by (nonlinear_arith)
        requires
            b - o <= a <= b + o,
            unit > 0real,
    ;
}

} // verus!

/// How many binary digits a number has, for one of a usual size.
// unproved(no-promise): only guesses are made of it, which are checked
#[verus_spec(r =>
    ensures
        r matches Some(r) ==> r <= 0x20_0000,
)]
pub(crate) fn binary_digits(of: &Big) -> Option<u32> {
    let many = of.length();
    if many > 0x1_0000 {
        return None;
    }
    if many == 0 {
        return Some(0);
    }
    #[expect(clippy::cast_possible_truncation, reason = "it is small")]
    let below = (many - 1) as u32 * 32;
    let mut last = of.digit(many - 1);
    let mut here: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            here <= 32,
        decreases last,
    ))]
    while last > 0 && here < 32 {
        last /= 2;
        here += 1;
    }
    Some(below + here)
}

/// How often to square for so many binary digits of the sine, and in which
/// unit: `k` and `q`, for steps of `x/2^k` in units of `2^-q`.
///
/// The point is off by `x^2/2^k`, which is to be small beside the sine, so
/// beside `x` for a small `x`. Each squaring doubles the error, or takes it up
/// to three times once the angle is no longer small.
// unproved(no-promise): how close the result comes, which its error says
#[verus_spec(r =>
    requires
        bits <= 2 * MOST_BITS,
    ensures
        r matches Some((k, q)) ==> q > 0,
)]
fn steps(x: &Ratio, bits: u32) -> Option<(u32, u32)> {
    let (n, d) = (binary_digits(&x.top.size)?, binary_digits(&x.under)?);
    if n == 0 {
        return Some((0, 1));
    }
    if n >= d {
        let many = n - d;
        let k = bits + 2 * many + 4;
        Some((k, bits + k + many / 2 + 8))
    } else {
        let many = d - n;
        let k = (bits + 4).saturating_sub(many);
        Some((k, bits + k + many + 8))
    }
}

/// Where the point at an angle lies, to about so many binary digits of its
/// sine; nothing for an angle of more digits than any number has.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
        bits <= 2 * MOST_BITS,
    ensures
        r matches Some(s) ==> spots(s, real_of(*x)),
)]
pub(crate) fn spot(x: &Ratio, bits: u32) -> Option<Spot> {
    let (k, scale) = steps(x, bits)?;
    let top = x.top.size.times(&x.top.size);
    let under = x.under.times(&x.under).doubled(k);
    if matches!(top.cmp(&under), Ordering::Greater) {
        return None;
    }
    let mut s = first(x, k, scale);
    let mut i: u32 = 0;
    proof_decl! { let ghost (at, from) = (real_of(*x), step(real_of(*x), k as nat)); }
    proof! {
        assert(two_to(0) == 1 && two_to(1) == 2 * two_to(0));
        lemma_once(from);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= k,
            scale > 0,
            s.scale == scale,
            lies_in(repeated(from, two_to(i as nat)), s),
        decreases k - i,
    ))]
    while i < k {
        proof! {
            lemma_repeated_twice(from, two_to(i as nat));
            assert(two_to(i as nat + 1) == 2 * two_to(i as nat));
        }
        s = squared(s);
        i += 1;
    }
    proof! {
        let (d, t) = (x.under.is(), two_to(k as nat));
        lemma_two_to(k as nat, 0);
        assert((d * d) * t > 0) by (nonlinear_arith)
            requires
                d > 0,
                t >= 1;
    }
    let (whole, some) = whole_part(&top.doubled(scale), &under);
    let far = whole.plus(&Big::of(if some { 1 } else { 0 }));
    let Spot {
        across, up, off, ..
    } = s;
    let r = Spot {
        across,
        up,
        off: off.plus(&far),
        scale,
    };
    proof! {
        lemma_last(
            (signed_of(x.top), x.under.is() as int), x.top.size.is() as int,
            ((x.top.size.is() * x.top.size.is()) as int, (x.under.is() * x.under.is()) as int),
            k as nat, scale as nat, whole.is() as int, some,
        );
        assert(repeated(from, two_to(k as nat)) == turned(at, k as nat));
        lemma_wider(at, k as nat, s, r, far.is() as int);
    }
    Some(r)
}

verus! {

/// A point to the power of 1.
proof fn lemma_once(p: Point)
    ensures
        repeated(p, 1) == p,
{
    let (a, b) = (p.across, p.up);
    assert(repeated(p, 1) == product(p, repeated(p, 0)));
    assert(a * 1real - b * 0real == a && a * 0real + b * 1real == b) by (nonlinear_arith);
}

} // verus!
