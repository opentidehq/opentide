//! What the processor and the standard library do with doubles, taken as given
//! by the proofs of the detection MIR.
//!
//! `opentide-semantics` names these functions and does not define them:
//! "the arithmetic of `real` is IEEE 754's". Each function here calls the
//! standard library once and states, unproved, that the call is the named one.
//! Nothing else belongs in this crate (specs/mir.md, "What is trusted").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::read_real;

verus! {

/// The bits of the double nearest to the number a text writes, as JSON writes
/// one. A text that writes none gives a value nothing is said of.
#[verifier::external_body]
pub fn read(text: &str) -> (bits: u64)
    ensures
        bits == read_real(text@),
{
    text.parse::<f64>().unwrap_or(f64::NAN).to_bits()
}

/// The bits of the double nearest to a whole number.
#[verifier::external_body]
#[allow(clippy::cast_precision_loss, reason = "the nearest double is what is asked for")]
pub fn nearest(n: i64) -> (bits: u64)
    ensures
        number::nearest(n as int, 1) == Some(bits),
{
    (n as f64).to_bits()
}

} // verus!
