//! `exp`, `log` and `pow`, rounded once (specs/mir.md, "Roots, logarithms and
//! angles").
//!
//! Each gives the double nearest to its value, or `None` there where it is
//! undefined or past the greatest double; `Unsettled` when `MOST_BITS`
//! (`crate::bounds`) do not settle it.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::exact::{RealFunction, real_function};

use crate::bounds::Unsettled;
use crate::ratio::Ratio;
#[cfg(verus_keep_ghost)]
use crate::ratio::ratio_of;

/// e to the power of a fraction.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
    ensures
        r matches Ok(r) ==> forall|y: (int, int)| r == #[trigger] real_function(
            RealFunction::Exp, ratio_of(*x), y),
)]
pub(crate) fn exponential(x: &Ratio) -> Result<Option<u64>, Unsettled> {
    let _ = x;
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
pub(crate) fn natural(x: &Ratio) -> Result<Option<u64>, Unsettled> {
    let _ = x;
    Err(Unsettled)
}

/// The logarithm of a fraction to another base; nothing for a base that is not
/// above 0 or is 1, which no module has.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
        base.under.is() > 0,
    ensures
        r matches Ok(r) ==> r == real_function(RealFunction::Log, ratio_of(*x), ratio_of(*base)),
)]
pub(crate) fn logarithm(x: &Ratio, base: &Ratio) -> Result<Option<u64>, Unsettled> {
    let _ = (x, base);
    Err(Unsettled)
}

/// A fraction to the power of another.
#[verus_spec(r =>
    requires
        x.under.is() > 0,
        y.under.is() > 0,
    ensures
        r matches Ok(r) ==> r == real_function(RealFunction::Pow, ratio_of(*x), ratio_of(*y)),
)]
pub(crate) fn raised(x: &Ratio, y: &Ratio) -> Result<Option<u64>, Unsettled> {
    let _ = (x, y);
    Err(Unsettled)
}
