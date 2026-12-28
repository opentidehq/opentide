//! A value between two fractions, and the double that both round to
//! (specs/mir.md, "Roots, logarithms and angles").
//!
//! A root, a logarithm or an angle is computed as two fractions, one at most it
//! and one at least it. When both round to one double, that is its double: the
//! theorem is `opentide_semantics::one_double`. When they don't, they are
//! computed again, closer. No value is half way between two doubles without
//! being a fraction, so that ends, but why is a theorem on transcendental
//! numbers that is not proved here. So each function has a last number of
//! digits, and says so when that is not enough.

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::exact::{self as formal, Told, over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::one_double::{is_apart, lemma_rounds_once};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::two_to;

use crate::big::Big;
use crate::budget::Budget;
use crate::nearest::{divided, nearest};
use crate::ratio::Ratio;
#[cfg(verus_keep_ghost)]
use crate::ratio::{ratio_of, signed_of};
#[cfg(verus_keep_ghost)]
use crate::rules::lemma_cuts;

/// The bits a value is first computed to: more than the 53 of a double, so
/// that most are settled at once.
#[verus_verify]
pub(crate) const FIRST_BITS: u32 = 72;

/// The bits after which a function gives up. The most that a test needs is some
/// 2,150: `atan2` of the least doubles, half way between two of them but for
/// the cube of the angle.
#[verus_verify]
pub(crate) const MOST_BITS: u32 = 72 * 64;

/// That `MOST_BITS` do not tell which double is the nearest to a value.
#[verus_verify]
pub(crate) struct Unsettled;

/// Pays for computing a value again to so many bits. The first time is paid for
/// before the call (`price`). Most values are settled then; one that lies next
/// to the middle of two doubles can take thousands of bits, and seconds.
// unproved(no-promise): what a try costs, which no answer depends on
#[verus_spec]
pub(crate) fn closer(budget: &Budget, bits: u32) -> Result<(), Unsettled> {
    match budget.spend(u64::from(bits).saturating_mul(u64::from(bits))) {
        Ok(()) => Ok(()),
        Err(_) => Err(Unsettled),
    }
}

/// Two fractions, one at most a value and one at least it.
#[verus_verify]
pub(crate) struct Bounds {
    /// The one at most it.
    pub low: Ratio,
    /// The one at least it.
    pub high: Ratio,
}

verus! {

/// The number a fraction is.
pub open(crate) spec fn real_of(of: Ratio) -> real {
    over(ratio_of(of).0, ratio_of(of).1)
}

/// Whether two fractions lie around a value.
pub open(crate) spec fn around(by: Bounds, of: Told) -> bool {
    &&& by.low.under.is() > 0 && by.high.under.is() > 0
    &&& (of.below)(real_of(by.low))
    &&& (of.above)(real_of(by.high))
}

} // verus!

/// The double nearest to a fraction, where a zero has no sign.
#[verus_spec(r =>
    requires
        of.under.is() > 0,
    ensures
        r == formal::near(ratio_of(*of).0, ratio_of(*of).1),
)]
pub(crate) fn near(of: &Ratio) -> Option<u64> {
    match nearest(of.top.minus, &of.top.size, &of.under) {
        Some(0x8000_0000_0000_0000) => Some(0),
        r => r,
    }
}

/// The double that a value between two fractions rounds to, `None` past the
/// greatest; `Unsettled` when they are not close enough to tell.
#[verus_spec(r =>
    requires
        by.low.under.is() > 0,
        by.high.under.is() > 0,
    ensures
        r matches Ok(r) ==> forall|of: Told| is_apart(of) && around(*by, of)
            ==> #[trigger] formal::rounded_once(of) == r,
)]
pub(crate) fn settled(by: &Bounds) -> Result<Option<u64>, Unsettled> {
    let (low, high) = (near(&by.low), near(&by.high));
    let alike = match (low, high) {
        (Some(a), Some(b)) => a == b,
        (None, None) => (!by.low.top.minus && !by.low.top.is_zero()) || by.high.top.is_below(),
        _ => false,
    };
    if !alike {
        return Err(Unsettled);
    }
    proof! {
        let ((n, d), (m, e)) = (ratio_of(by.low), ratio_of(by.high));
        assert forall|of: Told| is_apart(of) && around(*by, of)
            implies #[trigger] formal::rounded_once(of) == low by {
            assert(formal::both_round(of, low, n, d, m, e));
            lemma_rounds_once(of, low);
        }
    }
    Ok(low)
}

/// The whole part of a quotient, and whether anything is left.
#[verus_spec(r =>
    requires
        d.is() > 0,
    ensures
        r.0.is() * d.is() <= n.is() < (r.0.is() + 1) * d.is(),
        r.1 == (n.is() != r.0.is() * d.is()),
)]
pub(crate) fn whole_part(n: &Big, d: &Big) -> (Big, bool) {
    if let Some(power) = d.as_power() {
        return n.halved(power);
    }
    // As on paper: digit by digit of 32 bits, the highest first.
    let mut whole = Big::of(0);
    let mut rest = Big::of(0);
    let mut i = n.many();
    proof_decl! { let ghost by = d.is(); }
    proof! {
        assert(0 * by == 0);
        lemma_cuts();
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            by == d.is() > 0,
            two_to(32) == 0x1_0000_0000,
            n.from(0) == n.is(),
            n.from(i as int) == whole.is() * by + rest.is(),
            rest.is() < by,
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        let next = rest.doubled(32).plus(&Big::of(u128::from(n.digit(i))));
        proof! {
            assert(next.is() < by * two_to(32)) by (nonlinear_arith)
                requires
                    next.is() < rest.is() * two_to(32) + two_to(32),
                    rest.is() + 1 <= by,
                    two_to(32) == 0x1_0000_0000;
        }
        let (digit, left) = divided(&next, d, 32);
        proof! {
            let (w, r, z) = (whole.is(), rest.is(), two_to(32));
            assert(z * (w * by + r) == (w * z) * by + r * z) by (nonlinear_arith);
            assert((w * z + digit) * by == (w * z) * by + digit * by) by (nonlinear_arith);
        }
        whole = whole.doubled(32).plus(&Big::of(u128::from(digit)));
        rest = left;
    }
    let more = !matches!(rest.cmp(&Big::of(0)), Ordering::Equal);
    proof! {
        assert((whole.is() + 1) * by == whole.is() * by + by) by (nonlinear_arith);
    }
    (whole, more)
}
