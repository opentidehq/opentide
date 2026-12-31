//! The sine, the cosine, the tangent and the angles they come from, rounded
//! once (specs/mir.md, "Roots, logarithms and angles").
//!
//! Each gives the double nearest to its value, or `None` there where it is
//! undefined or past the greatest double; `Unsettled` when `MOST_BITS`
//! (`crate::bounds`) do not settle it.

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::apart::lemma_circle_apart;
#[cfg(verus_keep_ghost)]
use opentide_semantics::exact::{self as formal, Point, RealFunction, Told, over, real_function};
#[cfg(verus_keep_ghost)]
use opentide_semantics::one_double::is_apart;
#[cfg(verus_keep_ghost)]
use opentide_semantics::powers::{lemma_over, lemma_product, lemma_quotient};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::two_to;

use crate::arcs::{Sought, sought};
#[cfg(verus_keep_ghost)]
use crate::arcs::{lemma_angle_scaled, lemma_steep_scaled};
use crate::big::Big;
use crate::bounds::{Bounds, FIRST_BITS, MOST_BITS, Unsettled, closer, settled};
#[cfg(verus_keep_ghost)]
use crate::bounds::{around, real_of};
use crate::budget::Budget;
use crate::circle::{Spot, spot};
#[cfg(verus_keep_ghost)]
use crate::circle::{lemma_spots, lies_in, nears, spots};
use crate::ratio::{Ratio, Signed};
#[cfg(verus_keep_ghost)]
use crate::ratio::{ratio_of, signed_of};
#[cfg(verus_keep_ghost)]
use crate::rules::lemma_two_to;

/// What is read off the point at an angle.
#[derive(Clone, Copy)]
#[verus_verify]
enum Part {
    /// How far up it lies.
    Sine,
    /// How far to the right.
    Cosine,
    /// The one by the other.
    Tangent,
}

verus! {

/// Its value at an angle.
spec fn part_of(part: Part, x: real) -> Told {
    match part {
        Part::Sine => formal::sine(x),
        Part::Cosine => formal::cosine(x),
        Part::Tangent => formal::tangent(x),
    }
}

/// The least and the greatest number that is near a whole one, in units.
proof fn lemma_ends(x: real, n: int, far: int, unit: int)
    requires
        unit > 0,
        nears(x * unit as real, n, far),
    ensures
        over(n - far, unit) <= x <= over(n + far, unit),
{
    let u = unit as real;
    let (a, b) = (over(n - far, unit), over(n + far, unit));
    lemma_over(n - far, unit, 0, 1);
    lemma_over(n + far, unit, 0, 1);
    assert(a <= x <= b) by (nonlinear_arith)
        requires
            a * u <= x * u <= b * u,
            u > 0real,
    ;
}

/// What bounds of a sine, a cosine or a tangent have to be.
proof fn lemma_read(s: Spot, by: Bounds, part: Part, x: real)
    requires
        spots(s, x),
        by.low.under.is() > 0,
        by.high.under.is() > 0,
        forall|p: Point| #[trigger]
            lies_in(p, s) ==> match part {
                Part::Sine => real_of(by.low) <= p.up <= real_of(by.high),
                Part::Cosine => real_of(by.low) <= p.across <= real_of(by.high),
                Part::Tangent => p.across != 0real && real_of(by.low) <= p.up / p.across <= real_of(
                    by.high,
                ),
            },
    ensures
        around(by, part_of(part, x)),
{
    let (a, b) = (real_of(by.low), real_of(by.high));
    match part {
        Part::Sine => {
            lemma_spots(s, x, |p: Point| a <= p.up);
            lemma_spots(s, x, |p: Point| p.up <= b);
        },
        Part::Cosine => {
            lemma_spots(s, x, |p: Point| a <= p.across);
            lemma_spots(s, x, |p: Point| p.across <= b);
        },
        Part::Tangent => {
            lemma_spots(s, x, |p: Point| p.across != 0real && a <= p.up / p.across);
            lemma_spots(s, x, |p: Point| p.across != 0real && p.up / p.across <= b);
        },
    }
}

} // verus!

/// The number that lies below or above a whole one, in units.
#[verus_spec(r =>
    ensures
        r.under.is() == two_to(scale as nat),
        r.under.is() > 0,
        signed_of(r.top) == signed_of(*n) + if down { -(far.is() as int) } else { far.is() as int },
)]
fn end(n: &Signed, far: &Big, down: bool, scale: u32) -> Ratio {
    proof! {
        lemma_two_to(scale as nat, 0);
        assert(1 * two_to(scale as nat) == two_to(scale as nat));
    }
    Ratio {
        top: n.plus(&Signed {
            minus: down,
            size: far.again(),
        }),
        under: Big::of(1).doubled(scale),
    }
}

/// The double nearest to a sine, a cosine or a tangent, if where the point lies
/// tells.
#[verus_spec(r =>
    ensures
        r matches Ok(r) ==> forall|x: real| #[trigger] spots(*s, x) && is_apart(part_of(part, x))
            ==> r == formal::rounded_once(part_of(part, x)),
)]
fn read(part: Part, s: &Spot) -> Result<Option<u64>, Unsettled> {
    proof! { lemma_two_to(s.scale as nat, 0); }
    let of = match part {
        Part::Sine => &s.up,
        Part::Cosine => &s.across,
        Part::Tangent => return settled(&read_tangent(s)?),
    };
    let by = Bounds {
        low: end(of, &s.off, true, s.scale),
        high: end(of, &s.off, false, s.scale),
    };
    proof! {
        let unit = two_to(s.scale as nat) as int;
        assert forall|p: Point| #[trigger] lies_in(p, *s) implies match part {
            Part::Sine => real_of(by.low) <= p.up <= real_of(by.high),
            _ => real_of(by.low) <= p.across <= real_of(by.high),
        } by {
            lemma_ends(p.up, signed_of(s.up), s.off.is() as int, unit);
            lemma_ends(p.across, signed_of(s.across), s.off.is() as int, unit);
        }
        assert forall|x: real| #[trigger] spots(*s, x) implies around(by, part_of(part, x)) by {
            lemma_read(*s, by, part, x);
        }
    }
    settled(&by)
}

/// Bounds of a tangent; `Unsettled` when the cosine may be 0.
#[verus_spec(r =>
    ensures
        r matches Ok(by) ==> by.low.under.is() > 0 && by.high.under.is() > 0 && forall|x: real|
            #[trigger] spots(*s, x) ==> around(by, part_of(Part::Tangent, x)),
)]
fn read_tangent(s: &Spot) -> Result<Bounds, Unsettled> {
    let across = &s.across.size;
    if !matches!(across.cmp(&s.off), Ordering::Greater) {
        return Err(Unsettled);
    }
    // As seen from the side of the axis where the cosine is above 0.
    let up = Signed {
        minus: s.up.minus != s.across.minus,
        size: s.up.size.again(),
    };
    let (near, far) = (across.minus(&s.off), across.plus(&s.off));
    let low = end(&up, &s.off, true, 0).top;
    let high = end(&up, &s.off, false, 0).top;
    let by = Bounds {
        low: Ratio {
            under: if low.is_below() {
                near.again()
            } else {
                far.again()
            },
            top: low,
        },
        high: Ratio {
            under: if high.is_below() { far } else { near },
            top: high,
        },
    };
    proof! {
        assert forall|p: Point| #[trigger] lies_in(p, *s) implies p.across != 0real
            && real_of(by.low) <= p.up / p.across <= real_of(by.high) by {
            lemma_tangent(p, *s, by);
        }
        assert forall|x: real| #[trigger] spots(*s, x) implies around(by, part_of(Part::Tangent, x)) by {
            lemma_read(*s, by, Part::Tangent, x);
        }
    }
    Ok(by)
}

verus! {

/// Why the tangent lies between the two.
proof fn lemma_tangent(p: Point, s: Spot, by: Bounds)
    requires
        lies_in(p, s),
        ({
            let (c, e) = (s.across.size.is() as int, s.off.is() as int);
            let u = if s.across.minus {
                -signed_of(s.up)
            } else {
                signed_of(s.up)
            };
            &&& c > e
            &&& signed_of(by.low.top) == u - e
            &&& signed_of(by.high.top) == u + e
            &&& by.low.under.is() == if u - e < 0 {
                c - e
            } else {
                c + e
            }
            &&& by.high.under.is() == if u + e < 0 {
                c + e
            } else {
                c - e
            }
        }),
    ensures
        p.across != 0real,
        real_of(by.low) <= p.up / p.across <= real_of(by.high),
{
    let unit = two_to(s.scale as nat) as real;
    lemma_two_to(s.scale as nat, 0);
    let (x, y) = if s.across.minus {
        (-(p.across * unit), -(p.up * unit))
    } else {
        (p.across * unit, p.up * unit)
    };
    let (c, e) = (s.across.size.is() as int, s.off.is() as int);
    assert(x > 0real);
    assert(p.across != 0real) by {
        if p.across == 0real {
            assert(0real * unit == 0real);
        }
    }
    let t = p.up / p.across;
    lemma_quotient(p.up, p.across);
    assert(t * x == y) by (nonlinear_arith)
        requires
            t * p.across == p.up,
            (x == p.across * unit && y == p.up * unit) || (x == -(p.across * unit) && y == -(p.up
                * unit)),
    ;
    let a = signed_of(by.low.top);
    let m = by.low.under.is() as int;
    let b = signed_of(by.high.top);
    let n = by.high.under.is() as int;
    lemma_over(a, m, 0, 1);
    lemma_over(b, n, 0, 1);
    let u = if s.across.minus {
        -signed_of(s.up)
    } else {
        signed_of(s.up)
    };
    assert((c - e) as real <= x && x <= (c + e) as real);
    assert((u - e) as real <= y && y <= (u + e) as real);
    assert(a == u - e && b == u + e);
    assert(m == (if a < 0 {
        c - e
    } else {
        c + e
    }));
    assert(n == (if b < 0 {
        c + e
    } else {
        c - e
    }));
    lemma_at_most(t, x, y, over(a, m), a as real, m as real);
    lemma_product_minus(t, x);
    lemma_product_minus(over(b, n), n as real);
    let less = -(b as real);
    assert(less < 0real ==> n as real <= x);
    assert(less > 0real ==> x <= n as real);
    lemma_at_most(-t, x, -y, -over(b, n), less, n as real);
}

/// A product with the sign of one side turned.
proof fn lemma_product_minus(a: real, b: real)
    ensures
        (-a) * b == -(a * b),
{
    assert((-a) * b == -(a * b)) by (nonlinear_arith);
}

/// Why a fraction is at most a quotient: its numerator is, and its denominator is on the right side.
proof fn lemma_at_most(t: real, x: real, y: real, r: real, a: real, m: real)
    requires
        t * x == y,
        r * m == a,
        x > 0real,
        m > 0real,
        a <= y,
        a < 0real ==> m <= x,
        a > 0real ==> x <= m,
    ensures
        r <= t,
{
    // r x and a stand as x and m do.
    let z = r * x;
    assert(z <= a) by (nonlinear_arith)
        requires
            z == r * x,
            r * m == a,
            x > 0real,
            m > 0real,
            a < 0real ==> m <= x,
            a > 0real ==> x <= m,
    ;
    assert(r <= t) by (nonlinear_arith)
        requires
            r * x <= t * x,
            x > 0real,
    ;
}

} // verus!

/// The double nearest to what is read off the point at an angle.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
    ensures
        r matches Ok(r) ==> r == formal::rounded_once(part_of(part, real_of(*x))),
)]
fn turned(part: Part, x: &Ratio, budget: &Budget) -> Result<Option<u64>, Unsettled> {
    proof! { lemma_circle_apart(real_of(*x)); }
    let mut bits = FIRST_BITS;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            x.under.is() > 0,
            is_apart(part_of(part, real_of(*x))),
        decreases 2 * MOST_BITS - bits,
    ))]
    while 0 < bits && bits <= MOST_BITS {
        let Some(s) = spot(x, bits) else {
            return Err(Unsettled);
        };
        if let Ok(r) = read(part, &s) {
            return Ok(r);
        }
        bits *= 2;
        closer(budget, bits)?;
    }
    Err(Unsettled)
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

/// The sine of an angle.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
    ensures
        r matches Ok(r) ==> forall|y: (int, int)| r == #[trigger] real_function(
            RealFunction::Sin, ratio_of(*x), y),
)]
pub(crate) fn sine(x: &Ratio, budget: &Budget) -> Result<Option<u64>, Unsettled> {
    proof! { reveal(real_function); }
    turned(Part::Sine, x, budget)
}

/// The cosine of an angle.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
    ensures
        r matches Ok(r) ==> forall|y: (int, int)| r == #[trigger] real_function(
            RealFunction::Cos, ratio_of(*x), y),
)]
pub(crate) fn cosine(x: &Ratio, budget: &Budget) -> Result<Option<u64>, Unsettled> {
    proof! { reveal(real_function); }
    turned(Part::Cosine, x, budget)
}

/// The tangent of an angle.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
    ensures
        r matches Ok(r) ==> forall|y: (int, int)| r == #[trigger] real_function(
            RealFunction::Tan, ratio_of(*x), y),
)]
pub(crate) fn tangent(x: &Ratio, budget: &Budget) -> Result<Option<u64>, Unsettled> {
    proof! { reveal(real_function); }
    turned(Part::Tangent, x, budget)
}

/// The angle from -pi/2 to pi/2 with this sine.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
    ensures
        r matches Ok(r) ==> forall|y: (int, int)| r == #[trigger] real_function(
            RealFunction::Asin, ratio_of(*x), y),
)]
pub(crate) fn arcsine(x: &Ratio, budget: &Budget) -> Result<Option<u64>, Unsettled> {
    proof! {
        reveal(real_function);
        lemma_unit_sides(signed_of(x.top), x.under.is() as int);
    }
    let (n, d) = (&x.top.size, &x.under);
    if matches!(n.cmp(d), Ordering::Greater) {
        return Ok(None);
    }
    let (nn, dd) = (n.times(n), d.times(d));
    proof! { lemma_sine_square(signed_of(x.top), n.is() as int, d.is() as int); }
    let r = sought(
        &Sought::Slope {
            twice: false,
            v: dd.minus(&nn),
            u: nn,
        },
        budget,
    )?;
    Ok(if x.top.is_below() { opposite(r) } else { r })
}

/// The angle from 0 to pi with this cosine.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
    ensures
        r matches Ok(r) ==> forall|y: (int, int)| r == #[trigger] real_function(
            RealFunction::Acos, ratio_of(*x), y),
)]
pub(crate) fn arccosine(x: &Ratio, budget: &Budget) -> Result<Option<u64>, Unsettled> {
    proof! {
        reveal(real_function);
        lemma_unit_sides(signed_of(x.top), x.under.is() as int);
    }
    let (size, under) = (&x.top.size, &x.under);
    if matches!(size.cmp(under), Ordering::Greater) {
        return Ok(None);
    }
    let (less, more) = (under.minus(size), under.plus(size));
    proof! { lemma_cosine_square(signed_of(x.top), under.is() as int); }
    let (u, v) = if x.top.minus {
        (more, less)
    } else {
        (less, more)
    };
    sought(&Sought::Slope { twice: true, u, v }, budget)
}

/// The angle between -pi/2 and pi/2 with this tangent.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
    ensures
        r matches Ok(r) ==> forall|y: (int, int)| r == #[trigger] real_function(
            RealFunction::Atan, ratio_of(*x), y),
)]
pub(crate) fn arctangent(x: &Ratio, budget: &Budget) -> Result<Option<u64>, Unsettled> {
    proof! {
        reveal(real_function);
        lemma_over(1, 1, 0, 1);
        assert(over(1, 1) == 1real);
    }
    angle(
        x,
        &Ratio {
            top: Signed {
                minus: false,
                size: Big::of(1),
            },
            under: Big::of(1),
        },
        budget,
    )
}

verus! {

/// Where a fraction stands beside -1, 0 and 1.
proof fn lemma_unit_sides(n: int, d: int)
    requires
        d > 0,
    ensures
        (over(n, d) < -1real) == (n < -d),
        (over(n, d) > 1real) == (n > d),
        (over(n, d) < 0real) == (n < 0),
{
    lemma_over(n, d, 1, 1);
    lemma_over(-1, 1, n, d);
    lemma_over(0, 1, n, d);
    lemma_over(1, 1, 0, 1);
    lemma_over(-1, 1, 0, 1);
    lemma_over(0, 1, 0, 1);
    assert(over(1, 1) == 1real && over(-1, 1) == -1real && over(0, 1) == 0real);
}

/// The square of the tangent of the angle whose sine is `n / d`.
proof fn lemma_sine_square(n: int, size: int, d: int)
    requires
        d > 0,
        n == size || n == -size,
        0 <= size <= d,
    ensures
        size * size <= d * d,
        d * d > 0,
        ({
            let a = over(n, d);
            formal::steep(1real, a * a, 1real - a * a) == formal::steep(
                1real,
                (size * size) as real,
                (d * d - size * size) as real,
            )
        }),
{
    let a = over(n, d);
    let (nr, dr) = (n as real, d as real);
    lemma_over(n, d, 0, 1);
    let (nn, dd) = (size * size, d * d);
    assert(nn <= dd && dd > 0 && nn == n * n) by (nonlinear_arith)
        requires
            nn == size * size,
            dd == d * d,
            0 <= size <= d,
            d > 0,
            n == size || n == -size,
    ;
    lemma_product(n, n);
    lemma_product(d, d);
    let (aa, by) = (a * a, dd as real);
    assert(aa * by == nn as real) by (nonlinear_arith)
        requires
            aa == a * a,
            by == dr * dr,
            a * dr == nr,
            nn as real == nr * nr,
    ;
    assert((1real - aa) * by == by - aa * by) by (nonlinear_arith);
    lemma_steep_scaled(1real, aa, 1real - aa, by);
}

/// The square of the tangent of half the angle whose cosine is `n / d`.
proof fn lemma_cosine_square(n: int, d: int)
    requires
        d > 0,
    ensures
        ({
            let a = over(n, d);
            formal::steep(2real, 1real - a, 1real + a) == formal::steep(
                2real,
                (d - n) as real,
                (d + n) as real,
            )
        }),
{
    let a = over(n, d);
    let by = d as real;
    lemma_over(n, d, 0, 1);
    assert((1real - a) * by == by - a * by && (1real + a) * by == by + a * by) by (nonlinear_arith);
    lemma_steep_scaled(2real, 1real - a, 1real + a, by);
}

/// The angle of a point of fractions, and that of one of whole numbers.
proof fn lemma_point(x: (int, int), y: (int, int))
    requires
        x.1 > 0,
        y.1 > 0,
    ensures
        ({
            let (a, b) = (over(x.0, x.1), over(y.0, y.1));
            let (m, n) = (x.0 * y.1, y.0 * x.1);
            &&& (a < 0real) == (m < 0)
            &&& (b < 0real) == (y.0 < 0)
            &&& (b == 0real) == (y.0 == 0)
            &&& formal::angle_of(a, b) == formal::angle_of(m as real, n as real)
            &&& formal::angle_of(a, -b) == formal::angle_of(m as real, -(n as real))
        }),
{
    let (a, b) = (over(x.0, x.1), over(y.0, y.1));
    let (d, e) = (x.1, y.1);
    let (m, n) = (x.0 * e, y.0 * d);
    lemma_over(x.0, d, 0, 1);
    lemma_over(0, 1, x.0, d);
    lemma_over(y.0, e, 0, 1);
    lemma_over(0, 1, y.0, e);
    assert(over(0, 1) == 0real);
    assert((x.0 < 0) == (m < 0)) by (nonlinear_arith)
        requires
            m == x.0 * e,
            e > 0,
    ;
    lemma_product(x.0, e);
    lemma_product(y.0, d);
    lemma_product(d, e);
    let by = (d * e) as real;
    let (dr, er) = (d as real, e as real);
    assert(by > 0real) by (nonlinear_arith)
        requires
            by == dr * er,
            dr > 0real,
            er > 0real,
    ;
    let (xr, yr) = (x.0 as real, y.0 as real);
    assert(a * by == xr * er && b * by == yr * dr && (-b) * by == -(yr * dr)) by (nonlinear_arith)
        requires
            by == dr * er,
            a * dr == xr,
            b * er == yr,
    ;
    lemma_angle_scaled(a, b, by);
    lemma_angle_scaled(a, -b, by);
}

} // verus!

/// The angle of the point `(x, y)`.
#[verus_spec(r =>
    requires
        y.under.is() > 0,
        x.under.is() > 0,
    ensures
        r matches Ok(r) ==> r == real_function(RealFunction::Atan2, ratio_of(*y), ratio_of(*x)),
)]
pub(crate) fn angle(y: &Ratio, x: &Ratio, budget: &Budget) -> Result<Option<u64>, Unsettled> {
    proof! { reveal(real_function); }
    let to_x = x.top.by(&y.under);
    let to_y = y.top.size.times(&x.under);
    proof! {
        lemma_point(ratio_of(*x), ratio_of(*y));
        let (n, e) = (y.top.size.is() as int, x.under.is() as int);
        assert((-n) * e == -(n * e) && (n * e == 0) == (n == 0)) by (nonlinear_arith)
            requires
                n >= 0,
                e > 0;
    }
    if y.top.is_zero() && !to_x.is_below() {
        return Ok(Some(0));
    }
    let r = sought(&Sought::Point { x: to_x, y: to_y }, budget)?;
    Ok(if y.top.is_below() { opposite(r) } else { r })
}
