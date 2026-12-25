//! Numbers as exact fractions (specs/mir.md, "Functions"): what an operation
//! gives is computed exactly, and rounded once.

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::number as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{scaled, two_to};
use opentide_semantics::words::Half;

use crate::big::Big;
use crate::double::taken_apart;
#[cfg(verus_keep_ghost)]
use crate::double::times;
use crate::nearest::{divided, nearest};
#[cfg(verus_keep_ghost)]
use crate::rules::{lemma_cuts, lemma_grows, lemma_two_to};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::value_of;

/// A whole number of any size, with a sign.
#[verus_verify]
pub(crate) struct Signed {
    /// Whether it is below 0; a 0 may say either.
    pub minus: bool,
    /// Its size.
    pub size: Big,
}

/// A fraction, its divisor above 0.
#[verus_verify]
pub(crate) struct Ratio {
    /// What is divided.
    pub top: Signed,
    /// By what.
    pub under: Big,
}

verus! {

/// The number it is.
pub open(crate) spec fn signed_of(of: Signed) -> int {
    if of.minus {
        -(of.size.is() as int)
    } else {
        of.size.is() as int
    }
}

/// The two numbers of a fraction.
pub open(crate) spec fn ratio_of(of: Ratio) -> (int, int) {
    (signed_of(of.top), of.under.is() as int)
}

} // verus!

/// A whole number of 64 bits with its sign.
#[verus_spec(r =>
    ensures
        signed_of(r) == n,
)]
pub(crate) fn signed(n: i64) -> Signed {
    wide(i128::from(n))
}

/// A whole number of 128 bits with its sign.
#[verus_spec(r =>
    requires
        n > i128::MIN,
    ensures
        signed_of(r) == n,
)]
pub(crate) fn wide(n: i128) -> Signed {
    #[expect(clippy::cast_sign_loss, reason = "it is not below 0")]
    let size = (if n < 0 { -n } else { n }) as u128;
    Signed {
        minus: n < 0,
        size: Big::of(size),
    }
}

#[verus_verify]
impl Signed {
    /// The sum.
    #[verus_spec(r =>
        ensures
            signed_of(r) == signed_of(*self) + signed_of(*other),
    )]
    pub(crate) fn plus(&self, other: &Signed) -> Signed {
        if self.minus == other.minus {
            return Signed {
                minus: self.minus,
                size: self.size.plus(&other.size),
            };
        }
        if matches!(self.size.cmp(&other.size), Ordering::Less) {
            Signed {
                minus: other.minus,
                size: other.size.minus(&self.size),
            }
        } else {
            Signed {
                minus: self.minus,
                size: self.size.minus(&other.size),
            }
        }
    }

    /// The number with the other sign.
    #[verus_spec(r =>
        ensures
            signed_of(r) == -signed_of(self),
    )]
    pub(crate) fn turned(self) -> Signed {
        Signed {
            minus: !self.minus,
            size: self.size,
        }
    }

    /// The product.
    #[verus_spec(r =>
        ensures
            signed_of(r) == signed_of(*self) * signed_of(*other),
    )]
    pub(crate) fn times(&self, other: &Signed) -> Signed {
        proof! {
            let (a, b) = (self.size.is() as int, other.size.is() as int);
            assert((-a) * b == -(a * b) && a * (-b) == -(a * b) && (-a) * (-b) == a * b)
                by (nonlinear_arith);
        }
        Signed {
            minus: self.minus != other.minus,
            size: self.size.times(&other.size),
        }
    }

    /// The product with a number from 0 on.
    #[verus_spec(r =>
        ensures
            signed_of(r) == signed_of(*self) * other.is(),
    )]
    pub(crate) fn by(&self, other: &Big) -> Signed {
        proof! {
            let (a, b) = (self.size.is() as int, other.is() as int);
            assert((-a) * b == -(a * b)) by (nonlinear_arith);
        }
        Signed {
            minus: self.minus,
            size: self.size.times(other),
        }
    }

    /// Whether it is 0.
    #[verus_spec(r =>
        ensures
            r == (signed_of(*self) == 0),
    )]
    pub(crate) fn is_zero(&self) -> bool {
        matches!(self.size.cmp(&Big::of(0)), Ordering::Equal)
    }

    /// Whether it is below 0.
    #[verus_spec(r =>
        ensures
            r == (signed_of(*self) < 0),
    )]
    pub(crate) fn is_below(&self) -> bool {
        self.minus && !self.is_zero()
    }
}

/// A number, or a time or duration in nanoseconds, as an exact fraction.
#[verus_spec(r =>
    ensures
        ratio_of(r) == formal::fraction(value_of(*of)),
        r.under.is() > 0,
)]
pub(crate) fn fraction(of: &Value) -> Ratio {
    match of {
        Value::Int(n) | Value::Time(n) | Value::Duration(n) => Ratio {
            top: signed(*n),
            under: Big::of(1),
        },
        Value::Real(bits) => {
            let (minus, digits, power) = taken_apart(*bits);
            proof! {
                lemma_grows(0, 1074);
                assert(1 * two_to(1074) == two_to(1074)) by (nonlinear_arith);
            }
            Ratio {
                top: Signed {
                    minus,
                    size: Big::of(u128::from(digits)).doubled(power),
                },
                under: Big::of(1).doubled(1074),
            }
        }
        _ => Ratio {
            top: signed(0),
            under: Big::of(1),
        },
    }
}

/// The `real` nearest to a fraction.
#[verus_spec(r =>
    requires
        under.is() > 0,
    ensures
        value_of(r) == formal::real_value(signed_of(*top), under.is() as int),
)]
pub(crate) fn real_value(top: &Signed, under: &Big) -> Value {
    match nearest(top.minus, &top.size, under) {
        Some(bits) => Value::Real(bits),
        None => Value::Missing,
    }
}

verus! {

/// A quotient rounded down and what is left, from those of its size.
proof fn lemma_down(n: int, d: int, q: int, rest: int)
    requires
        0 <= rest < d,
        n == q * d + rest,
    ensures
        formal::down(n, d) == q,
        n - q * d == rest,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(n, d, q, rest);
}

/// Far too much for an `int`, whichever way it is rounded.
proof fn lemma_far(n: int, d: int, size: int)
    requires
        d > 0,
        size >= d * 0x1_0000_0000_0000_0000,
        n == size || n == -size,
    ensures
        formal::down(n, d) >= 0x1_0000_0000_0000_0000 || formal::down(n, d)
            <= -0x1_0000_0000_0000_0000,
{
    let most = 0x1_0000_0000_0000_0000int;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, d);
    vstd::arithmetic::div_mod::lemma_mod_bound(n, d);
    let q = n / d;
    if n == size {
        assert(q >= most) by (nonlinear_arith)
            requires
                d * q + n % d == n,
                n % d < d,
                n >= d * most,
                d > 0,
        ;
    } else {
        assert(q <= -most) by (nonlinear_arith)
            requires
                d * q + n % d == n,
                n % d >= 0,
                -n >= d * most,
                d > 0,
        ;
    }
}

} // verus!

/// A quotient rounded down, and what is left; `None` when it is far too much
/// for an `int`, whichever way it is rounded.
#[verus_spec(r =>
    requires
        under.is() > 0,
    ensures
        match r {
            Some((low, rest)) => low == formal::down(signed_of(*top), under.is() as int)
                && rest.is() == signed_of(*top) - low * under.is()
                && rest.is() < under.is()
                && -0x1_0000_0000_0000_0000 <= low < 0x1_0000_0000_0000_0000,
            None => formal::down(signed_of(*top), under.is() as int) >= 0x1_0000_0000_0000_0000
                || formal::down(signed_of(*top), under.is() as int) <= -0x1_0000_0000_0000_0000,
        },
)]
pub(crate) fn lowered(top: &Signed, under: &Big) -> Option<(i128, Big)> {
    proof_decl! { let ghost (n, d, size) = (signed_of(*top), under.is() as int, top.size.is() as int); }
    proof! {
        lemma_cuts();
        lemma_two_to(63, 1);
        assert(two_to(1) == 2) by { assert(two_to(0) == 1); }
    }
    if !matches!(top.size.cmp(&under.doubled(64)), Ordering::Less) {
        proof! { lemma_far(n, d, size); }
        return None;
    }
    let (whole, rest) = divided(&top.size, under, 64);
    let whole = i128::from(whole);
    if !top.minus {
        proof! { lemma_down(n, d, whole as int, rest.is() as int); }
        return Some((whole, rest));
    }
    proof! { assert((-(whole as int)) * d == -(whole * d)) by (nonlinear_arith); }
    if matches!(rest.cmp(&Big::of(0)), Ordering::Equal) {
        proof! { lemma_down(n, d, -(whole as int), 0); }
        return Some((-whole, rest));
    }
    proof! {
        assert((-(whole as int) - 1) * d == -(whole * d) - d) by (nonlinear_arith);
        lemma_down(n, d, -(whole as int) - 1, d - rest.is());
    }
    Some((-whole - 1, under.minus(&rest)))
}

/// A whole number that fits an `int`.
#[verus_spec(r =>
    ensures
        match r {
            Some(m) => m == n,
            None => !fits(n as int),
        },
)]
pub(crate) fn fitting(n: i128) -> Option<i64> {
    i64::try_from(n).ok()
}

/// The whole number at most a fraction, when it fits an `int`.
#[verus_spec(r =>
    requires
        under.is() > 0,
    ensures
        match r {
            Some(m) => m == formal::down(signed_of(*top), under.is() as int),
            None => !fits(formal::down(signed_of(*top), under.is() as int)),
        },
)]
pub(crate) fn down(top: &Signed, under: &Big) -> Option<i64> {
    let (low, _) = lowered(top, under)?;
    fitting(low)
}

/// The one towards zero.
#[verus_spec(r =>
    requires
        under.is() > 0,
    ensures
        match r {
            Some(m) => m == formal::towards_zero(signed_of(*top), under.is() as int),
            None => !fits(formal::towards_zero(signed_of(*top), under.is() as int)),
        },
)]
pub(crate) fn towards_zero(top: &Signed, under: &Big) -> Option<i64> {
    let size = Signed {
        minus: false,
        size: top.size.again(),
    };
    let (low, _) = lowered(&size, under)?;
    fitting(if top.is_below() { -low } else { low })
}

/// The nearest one, and which when two are.
#[verus_spec(r =>
    requires
        under.is() > 0,
    ensures
        match r {
            Some(m) => m == formal::rounded(signed_of(*top), under.is() as int, half),
            None => !fits(formal::rounded(signed_of(*top), under.is() as int, half)),
        },
)]
pub(crate) fn rounded(top: &Signed, under: &Big, half: Half) -> Option<i64> {
    let (low, rest) = lowered(top, under)?;
    proof! {
        assert(two_to(1) == 2) by { assert(two_to(0) == 1); }
        assert(rest.is() * two_to(1) == 2 * rest.is()) by (nonlinear_arith)
            requires two_to(1) == 2;
    }
    let up = match rest.doubled(1).cmp(under) {
        Ordering::Less => false,
        Ordering::Greater => true,
        Ordering::Equal => match half {
            Half::Up => true,
            Half::Away => !top.minus && !top.is_zero(),
            Half::Even => low % 2 != 0,
        },
    };
    fitting(if up { low + 1 } else { low })
}

/// A whole number of any size as an `int`, when it fits.
#[verus_spec(r =>
    ensures
        match r {
            Some(m) => m == signed_of(*of),
            None => !fits(signed_of(*of)),
        },
)]
pub(crate) fn as_int(of: &Signed) -> Option<i64> {
    down(of, &Big::of(1))
}
