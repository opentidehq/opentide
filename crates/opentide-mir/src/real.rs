//! The functions whose value often no fraction writes, of values (specs/mir.md,
//! "Roots, logarithms and angles"): their arguments as exact fractions, and
//! what `root`, `exponents` and `angles` compute of them.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::exact::RealFunction;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number as formal;

use crate::angles::{angle, arccosine, arcsine, arctangent, cosine, sine, tangent};
use crate::bounds::Unsettled;
use crate::budget::Budget;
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
/// a function of one; `Unsettled` when `MOST_BITS` do not settle it.
#[verus_spec(r =>
    ensures
        r matches Ok(r) ==> value_of(r) == formal::real_call(function_of(f), value_of(*x), value_of(*y)),
)]
pub(crate) fn real_call(
    f: Real,
    x: &Value,
    y: &Value,
    budget: &Budget,
) -> Result<Value, Unsettled> {
    let (Some(first), Some(second)) = (number(x), number(y)) else {
        return Ok(Value::Missing);
    };
    let (first, second) = (fraction(&first), fraction(&second));
    let r = match f {
        Real::Sqrt => root(&first)?,
        Real::Ln => natural(&first, budget)?,
        Real::Log => logarithm(&first, &second, budget)?,
        Real::Pow => raised(&first, &second, budget)?,
        Real::Exp => exponential(&first, budget)?,
        Real::Sin => sine(&first, budget)?,
        Real::Cos => cosine(&first, budget)?,
        Real::Tan => tangent(&first, budget)?,
        Real::Asin => arcsine(&first, budget)?,
        Real::Acos => arccosine(&first, budget)?,
        Real::Atan => arctangent(&first, budget)?,
        Real::Atan2 => angle(&first, &second, budget)?,
    };
    Ok(match r {
        Some(bits) => Value::Real(bits),
        None => Value::Missing,
    })
}
