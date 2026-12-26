//! The functions whose value often no fraction writes, of values (specs/mir.md,
//! "Roots, logarithms and angles"): their arguments as exact fractions, and
//! what `root`, `exponents` and `angles` compute of them.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::exact::RealFunction;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number as formal;

use crate::angles::{angle, arccosine, arcsine, arctangent, cosine, sine, tangent};
use crate::exponents::{exponential, logarithm, natural, raised};
use crate::numeral::number;
use crate::ratio::fraction;
use crate::root::root;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::value_of;

/// One of these functions.
#[derive(Clone, Copy)]
#[verus_verify]
pub(crate) enum Real {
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

verus! {

/// The function it is.
pub open(crate) spec fn function_of(of: Real) -> RealFunction {
    match of {
        Real::Sqrt => RealFunction::Sqrt,
        Real::Ln => RealFunction::Ln,
        Real::Log => RealFunction::Log,
        Real::Pow => RealFunction::Pow,
        Real::Exp => RealFunction::Exp,
        Real::Sin => RealFunction::Sin,
        Real::Cos => RealFunction::Cos,
        Real::Tan => RealFunction::Tan,
        Real::Asin => RealFunction::Asin,
        Real::Acos => RealFunction::Acos,
        Real::Atan => RealFunction::Atan,
        Real::Atan2 => RealFunction::Atan2,
    }
}

} // verus!

/// What one of these functions gives for one or two values, the first twice for
/// a function of one; nothing when `MOST_BITS` do not settle it.
#[verus_spec(r =>
    ensures
        r matches Some(r) ==> value_of(r) == formal::real_call(function_of(f), value_of(*x), value_of(*y)),
)]
pub(crate) fn real_call(f: Real, x: &Value, y: &Value) -> Option<Value> {
    let (Some(x), Some(y)) = (number(x), number(y)) else {
        return Some(Value::Missing);
    };
    let (a, b) = (fraction(&x), fraction(&y));
    let r = match f {
        Real::Sqrt => root(&a)?,
        Real::Ln => natural(&a)?,
        Real::Log => logarithm(&a, &b)?,
        Real::Pow => raised(&a, &b)?,
        Real::Exp => exponential(&a)?,
        Real::Sin => sine(&a)?,
        Real::Cos => cosine(&a)?,
        Real::Tan => tangent(&a)?,
        Real::Asin => arcsine(&a)?,
        Real::Acos => arccosine(&a)?,
        Real::Atan => arctangent(&a)?,
        Real::Atan2 => angle(&a, &b)?,
    };
    Some(match r {
        Some(bits) => Value::Real(bits),
        None => Value::Missing,
    })
}
