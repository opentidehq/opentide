//! Ghost specifications this crate's Verus proofs share (#2587,
//! `.agents/skills/verus/SKILL.md`): ASCII digits and the number they write.
//! Erased from a normal build.

use vstd::prelude::*;

verus! {

/// Whether `b` is an ASCII digit.
pub open spec fn is_digit(b: u8) -> bool {
    0x30 <= b <= 0x39
}

/// The number ASCII digits write, most significant first: a left fold.
pub open spec fn decimal(digits: Seq<u8>) -> nat
    decreases digits.len(),
{
    if digits.len() == 0 {
        0
    } else {
        decimal(digits.drop_last()) * 10 + (digits.last() - 0x30) as nat
    }
}

} // verus!
