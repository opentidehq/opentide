//! The angle whose point lies in a known direction, rounded once (specs/mir.md,
//! "Roots, logarithms and angles").
//!
//! The angle is guessed, and what is proved is the check of the guess: that the
//! points a little before it and a little behind it (`crate::circle`) lie on
//! the two sides of the direction.

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::apart::{lemma_angle_apart, lemma_steep_apart};
#[cfg(verus_keep_ghost)]
use opentide_semantics::exact::{self as formal, Point, Told, at_angle, over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::one_double::is_apart;
#[cfg(verus_keep_ghost)]
use opentide_semantics::powers::{lemma_over, lemma_product};
#[cfg(verus_keep_ghost)]
use opentide_semantics::turns::lemma_enough_steps;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::two_to;

use crate::big::Big;
use crate::bounds::{Bounds, FIRST_BITS, MOST_BITS, Unsettled, closer, settled, whole_part};
#[cfg(verus_keep_ghost)]
use crate::bounds::{around, real_of};
use crate::budget::Budget;
use crate::circle::{Spot, binary_digits, spot};
#[cfg(verus_keep_ghost)]
use crate::circle::{lemma_spots, lies_in, spots};
#[cfg(verus_keep_ghost)]
use crate::ratio::signed_of;
use crate::ratio::{Ratio, Signed};
use crate::root::whole_root;
#[cfg(verus_keep_ghost)]
use crate::rules::lemma_two_to;

/// What is known of an angle.
#[verus_verify]
pub(crate) enum Sought {
    /// It is that of the point `(x, y)`, from 0 to pi.
    Point {
        /// Where the point stands from left to right.
        x: Signed,
        /// How far above the axis it is.
        y: Big,
    },
    /// The square of its tangent is `u / v`, from 0 to pi/2.
    Slope {
        /// Whether twice the angle is wanted.
        twice: bool,
        /// What the square of the sine is in proportion to.
        u: Big,
        /// What that of the cosine is.
        v: Big,
    },
}

verus! {

/// The angle in the words of the definition.
pub open(crate) spec fn told_of(of: Sought) -> Told {
    match of {
        Sought::Point { x, y } => formal::angle_of(signed_of(x) as real, y.is() as real),
        Sought::Slope { twice, u, v } => formal::steep(
            times_of(twice) as real,
            u.is() as real,
            v.is() as real,
        ),
    }
}

/// How often the angle is wanted.
pub open(crate) spec fn times_of(twice: bool) -> int {
    if twice {
        2
    } else {
        1
    }
}

/// Whether there is such an angle, and it is not the 0 of a point on the axis.
pub open(crate) spec fn is_one(of: Sought) -> bool {
    match of {
        Sought::Point { x, y } => y.is() > 0 || signed_of(x) < 0,
        Sought::Slope { u, v, .. } => u.is() > 0 || v.is() > 0,
    }
}

/// Two conditions that say the same say it at the same angles.
proof fn lemma_same_at(x: real, is: spec_fn(Point) -> bool, also: spec_fn(Point) -> bool)
    requires
        forall|p: Point| #[trigger] is(p) == also(p),
    ensures
        at_angle(x, is) == at_angle(x, also),
{
    assert(is =~= also);
}

/// A direction does not depend on how far away its point is.
pub(crate) proof fn lemma_angle_scaled(x: real, y: real, by: real)
    requires
        by > 0real,
    ensures
        formal::angle_of(x, y) == formal::angle_of(x * by, y * by),
{
    let (of, also) = (formal::angle_of(x, y), formal::angle_of(x * by, y * by));
    assert forall|p: Point|
        #![trigger p.across, p.up]
        (y * p.across >= x * p.up) == ((y * by) * p.across >= (x * by) * p.up) && (y * p.across <= x
            * p.up) == ((y * by) * p.across <= (x * by) * p.up) by {
        lemma_sides_scaled(y, p.across, x, p.up, by);
    }
    assert forall|a: real| #[trigger] (of.below)(a) == (also.below)(a) by {
        lemma_same_at(
            a,
            |p: Point| p.up >= 0real && y * p.across >= x * p.up,
            |p: Point| p.up >= 0real && (y * by) * p.across >= (x * by) * p.up,
        );
    }
    assert forall|b: real| #[trigger] (of.above)(b) == (also.above)(b) by {
        lemma_same_at(
            b,
            |p: Point| p.up <= 0real || y * p.across <= x * p.up,
            |p: Point| p.up <= 0real || (y * by) * p.across <= (x * by) * p.up,
        );
    }
    assert(of.below =~= also.below);
    assert(of.above =~= also.above);
}

/// Two products, each with a further factor above 0.
proof fn lemma_sides_scaled(a: real, b: real, c: real, d: real, by: real)
    requires
        by > 0real,
    ensures
        (a * b <= c * d) == ((a * by) * b <= (c * by) * d),
        (a * b >= c * d) == ((a * by) * b >= (c * by) * d),
{
    let (m, n) = (a * b, c * d);
    assert((a * by) * b == m * by && (c * by) * d == n * by) by (nonlinear_arith)
        requires
            m == a * b,
            n == c * d,
    ;
    assert((m <= n) == (m * by <= n * by) && (m >= n) == (m * by >= n * by)) by (nonlinear_arith)
        requires
            by > 0real,
    ;
}

/// Nor does the square of a tangent.
pub(crate) proof fn lemma_steep_scaled(times: real, u: real, v: real, by: real)
    requires
        by > 0real,
    ensures
        formal::steep(times, u, v) == formal::steep(times, u * by, v * by),
{
    let (of, also) = (formal::steep(times, u, v), formal::steep(times, u * by, v * by));
    assert forall|p: Point|
        #![trigger p.across, p.up]
        (p.up * p.up * v <= p.across * p.across * u) == (p.up * p.up * (v * by) <= p.across
            * p.across * (u * by)) && (p.up * p.up * v >= p.across * p.across * u) == (p.up * p.up
            * (v * by) >= p.across * p.across * (u * by)) by {
        let (s, c) = (p.up * p.up, p.across * p.across);
        lemma_sides_scaled(v, s, u, c, by);
        assert(s * v == v * s && c * u == u * c && s * (v * by) == (v * by) * s && c * (u * by) == (
        u * by) * c) by (nonlinear_arith);
    }
    assert forall|a: real| #[trigger] (of.below)(a) == (also.below)(a) by {
        lemma_same_at(
            a / times,
            |p: Point| p.across >= 0real && p.up * p.up * v <= p.across * p.across * u,
            |p: Point|
                p.across >= 0real && p.up * p.up * (v * by) <= p.across * p.across * (u * by),
        );
    }
    assert forall|b: real| #[trigger] (of.above)(b) == (also.above)(b) by {
        lemma_same_at(
            b / times,
            |p: Point| p.across <= 0real || p.up * p.up * v >= p.across * p.across * u,
            |p: Point|
                p.across <= 0real || p.up * p.up * (v * by) >= p.across * p.across * (u * by),
        );
    }
    assert(of.below =~= also.below);
    assert(of.above =~= also.above);
}

} // verus!

/// The double nearest to an angle.
#[verus_spec(r =>
    requires
        is_one(*of),
    ensures
        r matches Ok(r) ==> r == formal::rounded_once(told_of(*of)),
)]
pub(crate) fn sought(of: &Sought, budget: &Budget) -> Result<Option<u64>, Unsettled> {
    proof! {
        match of {
            Sought::Point { x, y } => lemma_angle_apart(signed_of(*x) as real, y.is() as real),
            Sought::Slope { twice, u, v } =>
                lemma_steep_apart(times_of(*twice) as real, u.is() as real, v.is() as real),
        }
    }
    let mut bits = FIRST_BITS;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            is_apart(told_of(*of)),
        decreases 2 * MOST_BITS - bits,
    ))]
    while 0 < bits && bits <= MOST_BITS {
        if let Ok(r) = tried(of, bits) {
            return Ok(r);
        }
        bits *= 2;
        closer(budget, bits)?;
    }
    Err(Unsettled)
}

/// The same with so many bits.
#[verus_spec(r =>
    requires
        bits <= MOST_BITS,
        is_apart(told_of(*of)),
    ensures
        r matches Ok(r) ==> r == formal::rounded_once(told_of(*of)),
)]
fn tried(of: &Sought, bits: u32) -> Result<Option<u64>, Unsettled> {
    match bounds(of, bits) {
        Some(by) => settled(&by),
        None => Err(Unsettled),
    }
}

/// Bounds of an angle, some `2^-bits` of it to each side; nothing when the
/// guess is not good enough.
#[verus_spec(r =>
    requires
        bits <= MOST_BITS,
    ensures
        r matches Some(by) ==> around(by, told_of(*of)),
)]
fn bounds(of: &Sought, bits: u32) -> Option<Bounds> {
    match of {
        Sought::Slope { u, .. } if matches!(u.cmp(&Big::of(0)), Ordering::Equal) => {
            return Some(about_none(of));
        }
        _ => {}
    }
    let (at, scale) = guess(of, bits)?;
    let far = at.halved(bits).0.plus(&Big::of(1));
    if !matches!(far.cmp(&at), Ordering::Less) {
        return None;
    }
    let (low, high) = (at.minus(&far), at.plus(&far));
    if !(is_before(of, &low, scale, bits + 6) && is_behind(of, &high, scale, bits + 6)) {
        return None;
    }
    let times = match of {
        Sought::Slope { twice: true, .. } => 2,
        _ => 1,
    };
    proof! {
        lemma_two_to(scale as nat, 0);
        assert(1 * two_to(scale as nat) == two_to(scale as nat));
    }
    Some(Bounds {
        low: Ratio {
            top: Signed {
                minus: false,
                size: low.times_digit(times, 0),
            },
            under: Big::of(1).doubled(scale),
        },
        high: Ratio {
            top: Signed {
                minus: false,
                size: high.times_digit(times, 0),
            },
            under: Big::of(1).doubled(scale),
        },
    })
}

/// Bounds of the angle whose sine is 0: 0 and less than any double.
#[verus_spec(r =>
    requires
        *of matches Sought::Slope { u, .. } && u.is() == 0,
    ensures
        around(r, told_of(*of)),
)]
fn about_none(of: &Sought) -> Bounds {
    let _ = of;
    let by = Bounds {
        low: Ratio {
            top: Signed {
                minus: false,
                size: Big::of(0),
            },
            under: Big::of(1),
        },
        high: Ratio {
            top: Signed {
                minus: false,
                size: Big::of(1),
            },
            under: Big::of(1).doubled(1100),
        },
    };
    proof! {
        if let Sought::Slope { twice, u, v } = of {
            lemma_two_to(1100, 0);
            assert(1 * two_to(1100) == two_to(1100));
            lemma_over(0, 1, 0, 1);
            assert(over(0, 1) == 0real);
            lemma_over(1, two_to(1100) as int, 0, 1);
            let b = over(1, two_to(1100) as int);
            let times = times_of(*twice) as real;
            lemma_everywhere(b / times, v.is() as real);
        }
    }
    by
}

verus! {

/// No square of a sine is below 0.
proof fn lemma_everywhere(x: real, v: real)
    requires
        v >= 0real,
    ensures
        at_angle(x, |p: Point| p.across <= 0real || p.up * p.up * v >= p.across * p.across * 0real),
{
    let is = |p: Point| p.across <= 0real || p.up * p.up * v >= p.across * p.across * 0real;
    let k = lemma_enough_steps(x * x);
    assert forall|p: Point| #[trigger] is(p) by {
        let (a, b) = (p.up, p.across * p.across);
        assert(a * a * v >= 0real && b * 0real == 0real) by (nonlinear_arith)
            requires
                v >= 0real,
        ;
    }
    assert(formal::all_at(x, k, is));
}

} // verus!

/// The square that the point at `n / 2^scale` lies in.
#[verus_spec(r =>
    requires
        bits <= 2 * MOST_BITS,
    ensures
        r matches Some(s) ==> spots(s, over(n.is() as int, two_to(scale as nat) as int)),
)]
fn spot_at(n: &Big, scale: u32, bits: u32) -> Option<Spot> {
    proof! {
        lemma_two_to(scale as nat, 0);
        assert(1 * two_to(scale as nat) == two_to(scale as nat));
    }
    spot(
        &Ratio {
            top: Signed {
                minus: false,
                size: n.again(),
            },
            under: Big::of(1).doubled(scale),
        },
        bits,
    )
}

/// Whether `n / 2^scale` is seen to be at most an angle.
#[verus_spec(r =>
    requires
        bits <= 2 * MOST_BITS,
    ensures
        r ==> (told_of(*of).below)(over(
            n.is() * times_of(*of matches Sought::Slope { twice: true, .. }),
            two_to(scale as nat) as int,
        )),
)]
fn is_before(of: &Sought, n: &Big, scale: u32, bits: u32) -> bool {
    let Some(s) = spot_at(n, scale, bits) else {
        return false;
    };
    let one = Big::of(1).doubled(scale);
    proof_decl! { let ghost (at, unit) = (n.is() as int, two_to(scale as nat) as int); }
    proof! {
        lemma_two_to(scale as nat, 0);
        assert(1 * unit == unit);
        lemma_turn(at, unit);
    }
    match of {
        Sought::Point { x, y } => {
            let r = !matches!(
                n.times_digit(2, 0).cmp(&one.times_digit(7, 0)),
                Ordering::Greater
            ) && !s.up.minus
                && !matches!(s.up.size.cmp(&s.off), Ordering::Less)
                && !leaning(x, y, &s, true).is_below();
            proof! {
                if r {
                    let (xr, yr) = (signed_of(*x) as real, y.is() as real);
                    let is = |p: Point| p.up >= 0real && yr * p.across >= xr * p.up;
                    assert forall|p: Point| #[trigger] lies_in(p, s) implies is(p) by {
                        lemma_leaning(p, s, signed_of(*x), y.is() as int, true);
                        lemma_side(p.up, s.scale);
                    }
                    lemma_spots(s, over(at, unit), is);
                }
            }
            r
        }
        Sought::Slope { u, v, .. } => {
            if matches!(
                n.times_digit(4, 0).cmp(&one.times_digit(7, 0)),
                Ordering::Greater
            ) || s.across.minus
                || matches!(s.across.size.cmp(&s.off), Ordering::Less)
            {
                return false;
            }
            let (up, across) = (s.up.size.plus(&s.off), s.across.size.minus(&s.off));
            let r = !matches!(
                up.times(&up).times(v).cmp(&across.times(&across).times(u)),
                Ordering::Greater
            );
            proof! {
                if r {
                    let (ur, vr) = (u.is() as real, v.is() as real);
                    let is = |p: Point| p.across >= 0real && p.up * p.up * vr <= p.across * p.across * ur;
                    assert forall|p: Point| #[trigger] lies_in(p, s) implies is(p) by {
                        lemma_side(p.across, s.scale);
                        lemma_steeper(
                            p.up, up.is() as int, v.is() as int, p.across, across.is() as int,
                            u.is() as int, s.scale,
                        );
                    }
                    lemma_spots(s, over(at, unit), is);
                }
            }
            r
        }
    }
}

/// Whether it is seen to be at least the angle.
#[verus_spec(r =>
    requires
        n.is() > 0,
        bits <= 2 * MOST_BITS,
    ensures
        r ==> (told_of(*of).above)(over(
            n.is() * times_of(*of matches Sought::Slope { twice: true, .. }),
            two_to(scale as nat) as int,
        )),
)]
fn is_behind(of: &Sought, n: &Big, scale: u32, bits: u32) -> bool {
    let Some(s) = spot_at(n, scale, bits) else {
        return false;
    };
    proof_decl! { let ghost (at, unit) = (n.is() as int, two_to(scale as nat) as int); }
    proof! {
        lemma_two_to(scale as nat, 0);
        lemma_turn(at, unit);
    }
    match of {
        Sought::Point { x, y } => {
            let lean = leaning(x, y, &s, false);
            let r = lean.is_below() || lean.is_zero();
            proof! {
                if r {
                    let (xr, yr) = (signed_of(*x) as real, y.is() as real);
                    let is = |p: Point| p.up <= 0real || yr * p.across <= xr * p.up;
                    assert forall|p: Point| #[trigger] lies_in(p, s) implies is(p) by {
                        lemma_leaning(p, s, signed_of(*x), y.is() as int, false);
                    }
                    lemma_spots(s, over(at, unit), is);
                }
            }
            r
        }
        Sought::Slope { u, v, .. } => {
            proof_decl! {
                let ghost (ur, vr) = (u.is() as real, v.is() as real);
                let ghost is = |p: Point| p.across <= 0real || p.up * p.up * vr >= p.across * p.across * ur;
            }
            if s.across.minus && !matches!(s.across.size.cmp(&s.off), Ordering::Less) {
                proof! {
                    assert forall|p: Point| #[trigger] lies_in(p, s) implies is(p) by {
                        lemma_side(p.across, s.scale);
                    }
                    lemma_spots(s, over(at, unit), is);
                }
                return true;
            }
            if s.up.minus || matches!(s.up.size.cmp(&s.off), Ordering::Less) {
                return false;
            }
            let across = s.across.plus(&Signed {
                minus: false,
                size: s.off.again(),
            });
            let up = s.up.size.minus(&s.off);
            let r = !matches!(
                up.times(&up)
                    .times(v)
                    .cmp(&across.size.times(&across.size).times(u)),
                Ordering::Less
            );
            proof! {
                if r {
                    assert forall|p: Point| #[trigger] lies_in(p, s) implies is(p) by {
                        lemma_side(p.across, s.scale);
                        if p.across > 0real {
                            lemma_steeper(
                                p.across, across.size.is() as int, u.is() as int, p.up, up.is() as int,
                                v.is() as int, s.scale,
                            );
                        }
                    }
                    lemma_spots(s, over(at, unit), is);
                }
            }
            r
        }
    }
}

/// The least or the greatest that `y across - x up` is in a square, in units.
#[verus_spec(r =>
    ensures
        ({
            let (m, n) = (signed_of(*x), y.is() as int);
            let far = (n + x.size.is()) * s.off.is();
            signed_of(r) == n * signed_of(s.across) - m * signed_of(s.up) + if least { -far } else { far }
        }),
)]
fn leaning(x: &Signed, y: &Big, s: &Spot, least: bool) -> Signed {
    proof! {
        let (n, c) = (y.is() as int, signed_of(s.across));
        assert(n * c == c * n) by (nonlinear_arith);
    }
    s.across.by(y).plus(&x.times(&s.up).turned()).plus(&Signed {
        minus: least,
        size: y.plus(&x.size).times(&s.off),
    })
}

verus! {

/// An angle counted once or twice.
proof fn lemma_turn(n: int, unit: int)
    requires
        n >= 0,
        unit > 0,
    ensures
        over(n * 1, unit) == over(n, unit),
        over(n * 1, unit) / 1real == over(n, unit),
        over(n * 2, unit) / 2real == over(n, unit),
        n > 0 ==> over(n * 1, unit) > 0real && over(n * 2, unit) > 0real,
        2 * n <= 7 * unit ==> over(n, unit) <= 3.5real,
        4 * n <= 7 * unit ==> over(n * 1, unit) <= 1.75real * 1real && over(n * 2, unit) <= 1.75real
            * 2real,
{
    let (a, b, u) = (over(n, unit), over(n * 2, unit), unit as real);
    lemma_over(n, unit, 0, 1);
    lemma_over(n * 2, unit, 0, 1);
    lemma_over(0, 1, 0, 1);
    assert(over(0, 1) == 0real);
    assert(b == 2real * a) by (nonlinear_arith)
        requires
            a * u == n as real,
            b * u == 2real * n as real,
            u > 0real,
    ;
    let m = n as real;
    if 2 * n <= 7 * unit {
        assert(a <= 3.5real) by (nonlinear_arith)
            requires
                a * u == m,
                2real * m <= 7real * u,
                u > 0real,
        ;
    }
    if 4 * n <= 7 * unit {
        assert(a <= 1.75real) by (nonlinear_arith)
            requires
                a * u == m,
                4real * m <= 7real * u,
                u > 0real,
        ;
    }
}

/// On which side of 0 a number is, from its number of units.
proof fn lemma_side(x: real, scale: u32)
    ensures
        ({
            let z = x * two_to(scale as nat) as real;
            (z >= 0real) == (x >= 0real) && (z <= 0real) == (x <= 0real)
        }),
{
    lemma_two_to(scale as nat, 0);
    let unit = two_to(scale as nat) as real;
    let z = x * unit;
    assert((z >= 0real) == (x >= 0real) && (z <= 0real) == (x <= 0real)) by (nonlinear_arith)
        requires
            z == x * unit,
            unit > 0real,
    ;
}

/// On which side of a direction each point of a square lies.
proof fn lemma_leaning(p: Point, s: Spot, x: int, y: int, least: bool)
    requires
        lies_in(p, s),
        y >= 0,
        ({
            let size = if x < 0 {
                -x
            } else {
                x
            };
            let far = (y + size) * s.off.is();
            let middle = y * signed_of(s.across) - x * signed_of(s.up);
            if least {
                middle - far >= 0
            } else {
                middle + far <= 0
            }
        }),
    ensures
        least ==> y as real * p.across >= x as real * p.up,
        !least ==> y as real * p.across <= x as real * p.up,
{
    let unit = two_to(s.scale as nat) as real;
    lemma_two_to(s.scale as nat, 0);
    let (a, b) = (p.across * unit, p.up * unit);
    let (c, u, e) = (signed_of(s.across), signed_of(s.up), s.off.is() as int);
    let size = if x < 0 {
        -x
    } else {
        x
    };
    lemma_product(y, c);
    lemma_product(x, u);
    lemma_product(y + size, e);
    let (xr, yr, zr, cr, ur, er) = (
        x as real,
        y as real,
        size as real,
        c as real,
        u as real,
        e as real,
    );
    let (ya, yc, ye) = (yr * a, yr * cr, yr * er);
    assert(yc - ye <= ya <= yc + ye) by (nonlinear_arith)
        requires
            ya == yr * a,
            yc == yr * cr,
            ye == yr * er,
            yr >= 0real,
            cr - er <= a <= cr + er,
    ;
    let (xb, xu, xe) = (xr * b, xr * ur, zr * er);
    assert(xu - xe <= xb <= xu + xe) by (nonlinear_arith)
        requires
            xb == xr * b,
            xu == xr * ur,
            xe == zr * er,
            (xr >= 0real && zr == xr) || (xr <= 0real && zr == -xr),
            ur - er <= b <= ur + er,
    ;
    assert((yr + zr) * er == ye + xe) by (nonlinear_arith)
        requires
            ye == yr * er,
            xe == zr * er,
    ;
    let (m, n) = (yr * p.across, xr * p.up);
    assert(ya == m * unit && xb == n * unit) by (nonlinear_arith)
        requires
            ya == yr * a,
            xb == xr * b,
            a == p.across * unit,
            b == p.up * unit,
            m == yr * p.across,
            n == xr * p.up,
    ;
    assert((m >= n) == (m * unit >= n * unit) && (m <= n) == (m * unit <= n * unit))
        by (nonlinear_arith)
        requires
            unit > 0real,
    ;
}

/// The square of one number of units is less than that of another, each times
/// a further factor, when it is of what the one is at most and the other at
/// least.
proof fn lemma_steeper(x: real, most: int, v: int, y: real, least: int, u: int, scale: u32)
    requires
        v >= 0,
        u >= 0,
        least >= 0,
        ({
            let unit = two_to(scale as nat) as real;
            &&& -(most as real) <= x * unit <= most as real
            &&& least as real <= y * unit
        }),
        (most * most) * v <= (least * least) * u,
    ensures
        x * x * v as real <= y * y * u as real,
{
    let unit = two_to(scale as nat) as real;
    lemma_two_to(scale as nat, 0);
    let (mm, ll) = (most * most, least * least);
    lemma_product(most, most);
    lemma_product(least, least);
    lemma_product(mm, v);
    lemma_product(ll, u);
    let (vr, ur, m, l) = (v as real, u as real, most as real, least as real);
    let (a, b) = (x * unit, y * unit);
    let (aa, bb) = (a * a, b * b);
    assert(aa <= mm as real) by (nonlinear_arith)
        requires
            aa == a * a,
            mm as real == m * m,
            -m <= a <= m,
    ;
    assert(bb >= ll as real) by (nonlinear_arith)
        requires
            bb == b * b,
            ll as real == l * l,
            0real <= l <= b,
    ;
    lemma_times(aa, mm as real, vr);
    lemma_times(ll as real, bb, ur);
    let (p, q, w) = (x * x * vr, y * y * ur, unit * unit);
    assert(aa * vr == p * w) by (nonlinear_arith)
        requires
            aa == a * a,
            a == x * unit,
            p == x * x * vr,
            w == unit * unit,
    ;
    assert(bb * ur == q * w) by (nonlinear_arith)
        requires
            bb == b * b,
            b == y * unit,
            q == y * y * ur,
            w == unit * unit,
    ;
    assert(w > 0real) by (nonlinear_arith)
        requires
            w == unit * unit,
            unit > 0real,
    ;
    assert(p <= q) by (nonlinear_arith)
        requires
            p * w <= q * w,
            w > 0real,
    ;
}

/// A factor from 0 on keeps the order.
proof fn lemma_times(a: real, b: real, by: real)
    requires
        a <= b,
        by >= 0real,
    ensures
        a * by <= b * by,
{
    assert(a * by <= b * by) by (nonlinear_arith)
        requires
            a <= b,
            by >= 0real,
    ;
}

} // verus!

/// About where the angle is, in units of a power of 2: the angle and the power.
///
/// With `(c, s)` the point in the wanted direction on the unit circle, the
/// first guess is `(1 - c) pi/2`, at most a third off. From a guess `t`, the
/// next is `t + s cos t - c sin t`, which adds the sine of what is missing and
/// so has three times as many digits right.
// unproved(no-promise): a guess, which `is_before` and `is_behind` check
#[verus_spec(
    requires
        bits <= MOST_BITS,
)]
fn guess(of: &Sought, bits: u32) -> Option<(Big, u32)> {
    let (uu, vv, left) = match of {
        Sought::Point { x, y } => (y.times(y), x.size.times(&x.size), x.minus),
        Sought::Slope { u, v, .. } => (u.again(), v.again(), false),
    };
    let all = uu.plus(&vv);
    if matches!(all.cmp(&Big::of(0)), Ordering::Equal) {
        return None;
    }
    // A small angle needs as many digits more as it has zeros in front.
    let small = if left {
        0
    } else {
        binary_digits(&all)?.saturating_sub(binary_digits(&uu)?) / 2
    };
    let scale = bits + 12 + small;
    // More digits than the result can tell only make the division slow.
    let needless = binary_digits(&all)?.saturating_sub(2 * scale);
    let (uu, vv) = (uu.halved(needless).0, vv.halved(needless).0);
    let all = uu.plus(&vv);
    if matches!(all.cmp(&Big::of(0)), Ordering::Equal) {
        return None;
    }
    let (up, _) = whole_root(&whole_part(&uu.doubled(2 * scale), &all).0)?;
    let (across, _) = whole_root(&whole_part(&vv.doubled(2 * scale), &all).0)?;
    // 201/128 is about pi/2
    let mut at = Signed {
        minus: false,
        size: Big::of(1).doubled(scale),
    }
    .plus(&Signed {
        minus: !left,
        size: across.again(),
    });
    at = Signed {
        minus: at.minus,
        size: at.size.times_digit(201, 0).halved(7).0,
    };
    let mut good: u32 = 11;
    let enough = bits + 4;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            11 <= good,
            good <= enough || good == 11,
            enough == bits + 4,
            bits <= MOST_BITS,
        decreases enough + 11 - good,
    ))]
    loop {
        if at.is_below() {
            return None;
        }
        let s = spot_at(&at.size, scale, good)?;
        let more = s.across.by(&up).plus(&s.up.times(&Signed {
            minus: !left,
            size: across.again(),
        }));
        at = at.plus(&Signed {
            minus: more.minus,
            size: more.size.halved(s.scale).0,
        });
        if good >= enough {
            break;
        }
        let next = 3 * good - 4;
        good = if next < enough { next } else { enough };
    }
    if at.is_below() {
        return None;
    }
    Some((at.size, scale))
}
