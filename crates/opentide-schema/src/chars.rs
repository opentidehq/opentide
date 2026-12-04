//! Text as a list of characters and back (#2655, #2656, #2658;
//! `.agents/skills/verus/SKILL.md`): the edge the proofs over text start
//! from. A proof reasons about `text@`, a `Seq<char>`; a loop over a `Vec<char>`
//! indexes it, which a loop over `str::chars` cannot say as exactly. Both
//! functions are proved to copy: [`chars_of`] gives the characters of the text,
//! [`string_of`] the text of the characters.

use vstd::prelude::*;

verus! {

/// The characters of `text`, in order.
pub fn chars_of(text: &str) -> (r: Vec<char>)
    ensures
        r@ == text@,
{
    let mut out: Vec<char> = Vec::new();
    for c in iter: text.chars()
        invariant
            out@ == iter.history(),
    {
        out.push(c);
    }
    out
}

/// The text of `chars`.
pub fn string_of(chars: &[char]) -> (r: String)
    ensures
        r@ == chars@,
{
    let mut out = String::new();
    let mut i = 0;
    while i < chars.len()
        invariant
            0 <= i <= chars@.len(),
            out@ == chars@.take(i as int),
        decreases chars.len() - i,
    {
        out.push(chars[i]);
        proof {
            assert(chars@.take(i as int + 1) =~= chars@.take(i as int).push(chars@[i as int]));
        }
        i += 1;
    }
    proof {
        assert(chars@.take(chars@.len() as int) =~= chars@);
    }
    out
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn text_and_characters_round_trip() {
        for text in ["", "T1059.001", "é😀 x", "\u{0}\n"] {
            let chars = chars_of(text);
            assert_eq!(chars, text.chars().collect::<Vec<_>>());
            assert_eq!(string_of(&chars), text);
        }
    }
}
