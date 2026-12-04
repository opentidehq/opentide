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

} // verus!

#[cfg(test)]
mod tests {
    use super::string_with_capacity;

    #[test]
    fn a_string_with_room_is_empty() {
        for capacity in [0, 1, 64, 4096] {
            let text = string_with_capacity(capacity);
            assert!(text.is_empty());
            assert!(text.capacity() >= capacity);
        }
    }
}
