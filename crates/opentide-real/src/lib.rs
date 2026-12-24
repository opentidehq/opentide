//! What the processor and the standard library do with doubles, taken as given
//! by the proofs of the detection MIR.
//!
//! `opentide-semantics` names these functions and does not define them:
//! "the arithmetic of `real` is IEEE 754's". Each function here calls the
//! standard library once and states, unproved, that the call is the named one.
//! Nothing else belongs in this crate (specs/mir.md, "What is trusted").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{reads_back, shortest_digits, shortest_point};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{self, is_finite};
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

/// The digits of the shortest decimal number that reads back as a double,
/// without its sign, and where its point stands. For an infinity or none at
/// all they are digits the definition says nothing of, and always the same.
#[verifier::external_body]
pub fn shortest(bits: u64) -> (r: (String, i32))
    ensures
        r.0@ == shortest_digits(bits),
        r.1 == shortest_point(bits),
        0 < r.0@.len() <= 800,
        -800 <= r.1 <= 800,
{
    let text = format!("{:e}", f64::from_bits(bits).abs());
    let (digits, power) = text.split_once('e').unwrap_or(("0", "0"));
    (digits.replace('.', ""), power.parse::<i32>().unwrap_or(0) + 1)
}

/// Those digits read back as the double they are of.
#[verifier::external_body]
pub proof fn axiom_reads_back(bits: u64)
    requires
        is_finite(bits),
    ensures
        reads_back(bits),
{
}

} // verus!
