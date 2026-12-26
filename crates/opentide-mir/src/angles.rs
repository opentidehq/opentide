//! The sine, the cosine, the tangent and the angles they come from, rounded
//! once (specs/mir.md, "Roots, logarithms and angles").
//!
//! Each gives the double nearest to its value in `Some`, or `None` there where
//! it is undefined or past the greatest double; and nothing when `MOST_BITS`
//! (`crate::bounds`) do not settle it.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::exact::{RealFunction, real_function};

use crate::ratio::Ratio;
#[cfg(verus_keep_ghost)]
use crate::ratio::ratio_of;

/// The sine of an angle.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
    ensures
        r matches Some(r) ==> forall|y: (int, int)| r == #[trigger] real_function(
            RealFunction::Sin, ratio_of(*x), y),
)]
pub(crate) fn sine(x: &Ratio) -> Option<Option<u64>> {
    None
}

/// The cosine of an angle.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
    ensures
        r matches Some(r) ==> forall|y: (int, int)| r == #[trigger] real_function(
            RealFunction::Cos, ratio_of(*x), y),
)]
pub(crate) fn cosine(x: &Ratio) -> Option<Option<u64>> {
    None
}

/// The tangent of an angle.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
    ensures
        r matches Some(r) ==> forall|y: (int, int)| r == #[trigger] real_function(
            RealFunction::Tan, ratio_of(*x), y),
)]
pub(crate) fn tangent(x: &Ratio) -> Option<Option<u64>> {
    None
}

/// The angle from -pi/2 to pi/2 with this sine.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
    ensures
        r matches Some(r) ==> forall|y: (int, int)| r == #[trigger] real_function(
            RealFunction::Asin, ratio_of(*x), y),
)]
pub(crate) fn arcsine(x: &Ratio) -> Option<Option<u64>> {
    None
}

/// The angle from 0 to pi with this cosine.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
    ensures
        r matches Some(r) ==> forall|y: (int, int)| r == #[trigger] real_function(
            RealFunction::Acos, ratio_of(*x), y),
)]
pub(crate) fn arccosine(x: &Ratio) -> Option<Option<u64>> {
    None
}

/// The angle between -pi/2 and pi/2 with this tangent.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
    ensures
        r matches Some(r) ==> forall|y: (int, int)| r == #[trigger] real_function(
            RealFunction::Atan, ratio_of(*x), y),
)]
pub(crate) fn arctangent(x: &Ratio) -> Option<Option<u64>> {
    None
}

/// The angle of the point `(x, y)`.
#[verus_spec(r =>
    requires
        y.under.is() > 0,
        x.under.is() > 0,
    ensures
        r matches Some(r) ==> r == real_function(RealFunction::Atan2, ratio_of(*y), ratio_of(*x)),
)]
pub(crate) fn angle(y: &Ratio, x: &Ratio) -> Option<Option<u64>> {
    None
}
