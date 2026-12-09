//! What the proofs over text take from the standard library beyond `vstd`'s
//! own specifications (#2658; `.agents/skills/verus/SKILL.md`): a writer
//! reserves its output's room up front, as the code did before it was
//! proved, and the proofs need only know that the string starts empty. Listed
//! in `docs/internal/proofs.md`'s trusted base.

use vstd::prelude::*;

verus! {

/// An empty string with room for `capacity` bytes: `String::with_capacity`,
/// which gives an empty string (the capacity is room reserved, not text).
/// The workspace forbids `unsafe`, which an `assume_specification`
/// expands to, so the proofs call this wrapper instead.
#[verifier::external_body]
#[inline]
#[must_use]
pub fn string_with_capacity(capacity: usize) -> (r: String)
    ensures
        r@ == Seq::<char>::empty(),
{
    String::with_capacity(capacity)
}

/// A Unicode scalar value: not a surrogate, at most `10FFFF`.
pub open spec fn is_char_value(v: nat) -> bool {
    v < 0xD800 || (0xE000 <= v <= 0x10FFFF)
}

/// The character whose Unicode scalar value is `v`. Trusted
/// (docs/internal/proofs.md): vstd has no specification of
/// `char::from_u32`; this adapter states only that, for a value the range
/// check accepts, it returns the character of that value. The one trusted
/// item of every decoder that reads a `\u` escape (opentide-eql's `\u{h}`,
/// opentide-kuery's `\uXXXX`).
#[verifier::external_body]
#[inline]
#[must_use]
pub fn char_of(v: u32) -> (c: char)
    requires
        is_char_value(v as nat),
    ensures
        c as u32 == v,
{
    char::from_u32(v).unwrap_or(char::REPLACEMENT_CHARACTER)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{char_of, string_with_capacity};

    /// `char_of` is the character of a scalar value, at the ends of both
    /// ranges it accepts.
    #[test]
    fn a_scalar_value_is_its_character() {
        for v in [0, 0x41, 0xD7FF, 0xE000, 0xFFFF, 0x1_F600, 0x10_FFFF] {
            assert_eq!(char_of(v) as u32, v);
        }
    }

    #[test]
    fn a_string_with_room_is_empty() {
        for capacity in [0, 1, 64, 4096] {
            let text = string_with_capacity(capacity);
            assert!(text.is_empty());
            assert!(text.capacity() >= capacity);
        }
    }
}
