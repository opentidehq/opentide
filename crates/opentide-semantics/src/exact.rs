//! Roots, logarithms and angles (specs/mir.md, "Roots, logarithms and
//! angles").
//!
//! "What they give is the `real` nearest to the exact value, half to even, as
//! if the value were known in all its digits and rounded once."
//!
//! Most of these values are no fraction, so none is written down here. A value
//! is told by the fractions on both sides of it (`Told`): those that are at
//! most it, and those that are at least it. The double it rounds to is the one
//! that a fraction on each side rounds to (`rounds`). Two such doubles are
//! always the same (`crate::one_double`), and one is found for every value
//! that is not half way between two doubles or is itself a fraction, which
//! are all there are.
//!
//! What stands on which side is said with whole powers alone, from what
//! defines each function: a root by its square, the logarithm as what undoes
//! `exp`, and `exp`, the sine and the cosine by the limit of `(1 + x/n)^n`
//! (DLMF 4.2.19, with `ix` for the angle).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::number::nearest;
#[cfg(verus_keep_ghost)]
use crate::value::two_to;

verus! {

// --- A value and its double --------------------------------------------------
/// A value, told by the fractions at most it and by those at least it. Not
/// every such fraction has to be named, only some as close to it as one likes.
pub ghost struct Told {
    /// Whether a fraction is known to be at most the value.
    pub below: spec_fn(real) -> bool,
    /// Whether one is known to be at least the value.
    pub above: spec_fn(real) -> bool,
}

/// A fraction.
pub open spec fn over(n: int, d: int) -> real {
    n as real / d as real
}

/// The double nearest to a fraction. "A zero has no sign."
pub open spec fn near(n: int, d: int) -> Option<u64> {
    if nearest(n, d) == Some(0x8000_0000_0000_0000u64) {
        Some(0)
    } else {
        nearest(n, d)
    }
}

/// Whether `n / d` is at most a value and `m / e` at least it, and both round
/// to one double, or beyond the greatest on one side.
pub open spec fn both_round(of: Told, r: Option<u64>, n: int, d: int, m: int, e: int) -> bool {
    &&& d > 0 && e > 0
    &&& (of.below)(over(n, d)) && (of.above)(over(m, e))
    &&& near(n, d) == r && near(m, e) == r
    &&& r is None ==> n > 0 || m < 0
}

/// Whether a value rounds to a double; `None` when that is "past the greatest
/// double".
pub open spec fn rounds(of: Told, r: Option<u64>) -> bool {
    exists|n: int, d: int, m: int, e: int| #[trigger] both_round(of, r, n, d, m, e)
}

/// The double a value rounds to.
pub open spec fn rounded_once(of: Told) -> Option<u64> {
    choose|r: Option<u64>| rounds(of, r)
}

/// A double with the other sign; a zero stays as it is.
pub open spec fn opposite(r: Option<u64>) -> Option<u64> {
    match r {
        Some(bits) if bits == 0 => r,
        Some(bits) if bits >= 0x8000_0000_0000_0000 => Some((bits - 0x8000_0000_0000_0000) as u64),
        Some(bits) => Some((bits + 0x8000_0000_0000_0000) as u64),
        None => None,
    }
}

// --- Powers ------------------------------------------------------------------
/// A number to a power.
pub open spec fn raised(x: real, n: nat) -> real
    decreases n,
{
    if n == 0 {
        1real
    } else {
        x * raised(x, (n - 1) as nat)
    }
}

/// A number other than 0 to a power that may be below 0.
pub open spec fn raised_to(x: real, n: int) -> real {
    if n >= 0 {
        raised(x, n as nat)
    } else {
        1real / raised(x, (-n) as nat)
    }
}

/// The root of a number from 0 on: what has it as its square.
pub open spec fn root(x: real) -> Told {
    Told { below: |a: real| a <= 0real || a * a <= x, above: |b: real| b >= 0real && b * b >= x }
}

/// Whether a number is at most e to the power of `x`: `(1 + x/n)^n` is, for
/// each `n` that keeps `1 + x/n` above 0.
pub open spec fn below_exp(x: real, a: real) -> bool {
    exists|n: nat|
        n > 0 && n as real + x > 0real && a <= #[trigger] raised(1real + x / n as real, n)
}

/// Whether one is at least that: `1 / (1 - x/n)^n` is, in the same way.
pub open spec fn above_exp(x: real, b: real) -> bool {
    exists|n: nat|
        n > 0 && n as real - x > 0real && b * #[trigger] raised(1real - x / n as real, n) >= 1real
}

/// e to a power.
pub open spec fn exponential(x: real) -> Told {
    Told { below: |a: real| below_exp(x, a), above: |b: real| above_exp(x, b) }
}

/// The logarithm of a number above 0 to the base e: `a` is at most it when e
/// to the power of `a` is at most the number.
pub open spec fn natural(x: real) -> Told {
    Told { below: |a: real| above_exp(a, x), above: |b: real| below_exp(b, x) }
}

/// Whether `p / q` writes a number.
pub open spec fn writes(p: int, q: nat, a: real) -> bool {
    q > 0 && a == over(p, q as int)
}

/// The logarithm of a number above 0 to a base above 0 that is not 1: `p / q`
/// is at most it when the base to the power of `p` is at most the number to
/// the power of `q`, or at least it for a base below 1, whose powers fall.
pub open spec fn logarithm(x: real, base: real) -> Told {
    let falls = base < 1real;
    Told {
        below: |a: real|
            exists|p: int, q: nat| #[trigger]
                writes(p, q, a) && if falls {
                    raised_to(base, p) >= raised(x, q)
                } else {
                    raised_to(base, p) <= raised(x, q)
                },
        above: |b: real|
            exists|p: int, q: nat| #[trigger]
                writes(p, q, b) && if falls {
                    raised_to(base, p) <= raised(x, q)
                } else {
                    raised_to(base, p) >= raised(x, q)
                },
    }
}

/// A number above 0 to the power of `p / q`: the number whose `q`th power is
/// its `p`th.
pub open spec fn power_of(x: real, p: int, q: nat) -> Told {
    Told {
        below: |a: real| a <= 0real || raised(a, q) <= raised_to(x, p),
        above: |b: real| b >= 0real && raised(b, q) >= raised_to(x, p),
    }
}

// --- Angles ------------------------------------------------------------------
/// A point of the plane, or a complex number.
pub ghost struct Point {
    /// Where it stands from left to right: the real part.
    pub across: real,
    /// Where it stands from below to above: the imaginary part.
    pub up: real,
}

/// The product of two complex numbers, which adds their angles.
pub open spec fn product(p: Point, q: Point) -> Point {
    Point { across: p.across * q.across - p.up * q.up, up: p.across * q.up + p.up * q.across }
}

/// A complex number to a power.
pub open spec fn repeated(p: Point, n: nat) -> Point
    decreases n,
{
    if n == 0 {
        Point { across: 1real, up: 0real }
    } else {
        product(p, repeated(p, (n - 1) as nat))
    }
}

/// `(1 + ix/n)^n` for `n = 2^k`, which nears the point of the unit circle at
/// the angle `x`, `(cos x, sin x)`, as `k` grows.
pub open spec fn turned(x: real, k: nat) -> Point {
    repeated(Point { across: 1real, up: x / two_to(k) as real }, two_to(k))
}

/// How far from it that point is at most, once `n` is at least `x^2`: the
/// length of `(1 + ix/n)^n` is over 1 by at most `2/3 x^2/n`, and its angle
/// short of `x` by at most `1/3 x^2/n`.
pub open spec fn off(x: real, k: nat) -> real {
    x * x / two_to(k) as real
}

/// Whether a point may be the one at the angle `x`, as far as `k` tells.
pub open spec fn may_be_at(x: real, k: nat, p: Point) -> bool {
    let (q, e) = (turned(x, k), off(x, k));
    q.across - e <= p.across <= q.across + e && q.up - e <= p.up <= q.up + e
}

/// Whether the point at the angle `x` is known to be such a one: some `k`
/// leaves no other.
pub open spec fn at_angle(x: real, is: spec_fn(Point) -> bool) -> bool {
    exists|k: nat| #[trigger] all_at(x, k, is)
}

/// Whether all points are that `k` leaves.
pub open spec fn all_at(x: real, k: nat, is: spec_fn(Point) -> bool) -> bool {
    x * x <= two_to(k) as real && forall|p: Point| #[trigger] may_be_at(x, k, p) ==> is(p)
}

/// The sine of an angle.
pub open spec fn sine(x: real) -> Told {
    Told {
        below: |a: real| at_angle(x, |p: Point| a <= p.up),
        above: |b: real| at_angle(x, |p: Point| p.up <= b),
    }
}

/// The cosine.
pub open spec fn cosine(x: real) -> Told {
    Told {
        below: |a: real| at_angle(x, |p: Point| a <= p.across),
        above: |b: real| at_angle(x, |p: Point| p.across <= b),
    }
}

/// The tangent: no fraction is an angle whose cosine is 0.
pub open spec fn tangent(x: real) -> Told {
    Told {
        below: |a: real| at_angle(x, |p: Point| p.across != 0real && a <= p.up / p.across),
        above: |b: real| at_angle(x, |p: Point| p.across != 0real && p.up / p.across <= b),
    }
}

/// The angle of the point `(x, y)`, from 0 to pi, for `y` above 0, or 0 with
/// `x` below 0. Up to 4, which is between pi and 2 pi, `a` is at most the angle
/// when the point at `a` is not below the axis and `(x, y)` lies on its left
/// side or behind it.
pub open spec fn angle_of(x: real, y: real) -> Told {
    Told {
        below: |a: real|
            a <= 0real || (a <= 3.5real && at_angle(
                a,
                |p: Point| p.up >= 0real && y * p.across >= x * p.up,
            )),
        above: |b: real|
            b >= 3.5real || (b > 0real && at_angle(
                b,
                |p: Point| p.up <= 0real || y * p.across <= x * p.up,
            )),
    }
}

/// `by` times the angle from 0 to pi/2 whose tangent has the square `u / v`,
/// for `u` and `v` from 0 on that are not both 0; `by` is above 0. Up to 7/4,
/// which is between pi/2 and pi, `a` is at most the angle when its cosine is
/// not below 0 and the square of its tangent at most `u / v`.
pub open spec fn steep(by: real, u: real, v: real) -> Told {
    Told {
        below: |a: real|
            a <= 0real || (a <= 1.75real * by && at_angle(
                a / by,
                |p: Point|
                    p.across >= 0real && p.up * p.up * v <= p.across * p.across * u,
            )),
        above: |b: real|
            b >= 1.75real * by || (b > 0real && at_angle(
                b / by,
                |p: Point|
                    p.across <= 0real || p.up * p.up * v >= p.across * p.across * u,
            )),
    }
}

// --- The functions -----------------------------------------------------------
/// The functions of numbers whose values often no fraction writes.
pub ghost enum RealFunction {
    /// The square root.
    Sqrt,
    /// The logarithm to the base e.
    Ln,
    /// To another base.
    Log,
    /// The power.
    Pow,
    /// e to its power.
    Exp,
    /// The sine.
    Sin,
    /// The cosine.
    Cos,
    /// The tangent.
    Tan,
    /// The arcsine.
    Asin,
    /// The arccosine.
    Acos,
    /// The arctangent.
    Atan,
    /// The angle of a point.
    Atan2,
}

/// Their values at one or two fractions; `None` where one is undefined or past
/// the greatest double. "An argument counts with its exact value."
pub open spec fn real_function(f: RealFunction, x: (int, int), y: (int, int)) -> Option<u64> {
    let (a, b) = (over(x.0, x.1), over(y.0, y.1));
    match f {
        // "`missing` for a number below 0."
        RealFunction::Sqrt => if a < 0real {
            None
        } else {
            rounded_once(root(a))
        },
        // "`missing` for a number that is not above 0."
        RealFunction::Ln => if a <= 0real {
            None
        } else {
            rounded_once(natural(a))
        },
        RealFunction::Log => if a <= 0real {
            None
        } else {
            rounded_once(logarithm(a, b))
        },
        RealFunction::Pow => power(a, y.0, y.1),
        RealFunction::Exp => rounded_once(exponential(a)),
        RealFunction::Sin => rounded_once(sine(a)),
        RealFunction::Cos => rounded_once(cosine(a)),
        RealFunction::Tan => rounded_once(tangent(a)),
        // "`missing` for a number below -1 or above 1." The sine of an angle
        // has the square `a^2`, its cosine `1 - a^2`.
        RealFunction::Asin => if a < -1real || a > 1real {
            None
        } else if a < 0real {
            opposite(rounded_once(steep(1real, a * a, 1real - a * a)))
        } else {
            rounded_once(steep(1real, a * a, 1real - a * a))
        },
        // The tangent of half an angle has the square `(1 - cos) / (1 + cos)`.
        RealFunction::Acos => if a < -1real || a > 1real {
            None
        } else {
            rounded_once(steep(2real, 1real - a, 1real + a))
        },
        RealFunction::Atan => angle(1real, a),
        // `atan2` is given y first.
        RealFunction::Atan2 => angle(b, a),
    }
}

/// `x` to the power of `p / q`. "`missing` for a base of 0 with an exponent
/// below 0; a base below 0 with an exponent that is not whole." "Any base to
/// the power of 0 is 1, also 0."
pub open spec fn power(x: real, p: int, q: int) -> Option<u64> {
    if x == 0real {
        if p == 0 {
            near(1, 1)
        } else if p < 0 {
            None
        } else {
            Some(0)
        }
    } else if x > 0real {
        rounded_once(power_of(x, p, q as nat))
    } else if p % q != 0 {
        None
    } else if p / q % 2 == 0 {
        rounded_once(power_of(-x, p, q as nat))
    } else {
        opposite(rounded_once(power_of(-x, p, q as nat)))
    }
}

/// "The angle of the point (x, y), 0 at x = y = 0. The exact angle is above
/// -pi and at most pi."
pub open spec fn angle(x: real, y: real) -> Option<u64> {
    if y == 0real && x >= 0real {
        Some(0)
    } else if y < 0real {
        opposite(rounded_once(angle_of(x, -y)))
    } else {
        rounded_once(angle_of(x, y))
    }
}

} // verus!
