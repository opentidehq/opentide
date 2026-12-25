//! Verus: proved in #5173
//!
//! What the readers of [`crate::path`] and [`crate::regex`] share: the class of a text, and
//! the tokens that cover it. Tokens are byte ranges; they follow one another from the
//! first byte to the last, and none but the first starts inside a UTF-8 character.

use vstd::prelude::*;

/// The class of a raw record path or a regular expression.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    /// No finding.
    Plain,
    /// No dialect takes it (an error).
    Broken {
        /// The byte offset of the first broken place.
        at: usize,
    },
    /// Wiz may not take it (a warning).
    Unusual {
        /// The byte offset of the first unusual place.
        at: usize,
    },
}

/// A piece of a text: the bytes `start..end`.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Token<K> {
    /// What it is.
    pub kind: K,
    /// The first byte.
    pub start: usize,
    /// One past the last byte.
    pub end: usize,
}

/// The number of characters before the byte offset `at`: the offset a finding names.
#[must_use]
#[verus_spec(r =>
    ensures
        at <= s@.len() ==> r == chars(s@, at as int),
        r <= s@.len(),
)]
pub fn char_offset(s: &[u8], at: usize) -> usize {
    let end = if at < s.len() { at } else { s.len() };
    let mut i = 0;
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= i <= end <= s@.len(),
            n == chars(s@, i as int),
        decreases end - i,
    ))]
    while i < end {
        if !continues(s[i]) {
            n += 1;
        }
        i += 1;
    }
    n
}

/// Whether `b` is inside a UTF-8 character, after its first byte.
#[verus_spec(r => ensures r == is_continuation(b))]
#[expect(
    clippy::manual_range_contains,
    reason = "Verus has no specification of `Range::contains`"
)]
fn continues(b: u8) -> bool {
    0x80 <= b && b < 0xC0
}

/// Appends the token from `start` to at least `end`, taking the rest of a character it
/// would split, and returns where it ends.
#[verus_spec(r =>
    requires
        start < end <= s@.len(),
        tiled(old(tokens)@, s@, start as int),
    ensures
        end <= r <= s@.len(),
        tiled(final(tokens)@, s@, r as int),
)]
pub(crate) fn push<K>(
    tokens: &mut Vec<Token<K>>,
    s: &[u8],
    kind: K,
    start: usize,
    end: usize,
) -> usize {
    let mut j = end;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            end <= j <= s@.len(),
        decreases s@.len() - j,
    ))]
    while j < s.len() && continues(s[j]) {
        j += 1;
    }
    tokens.push(Token {
        kind,
        start,
        end: j,
    });
    j
}

/// Gives the token holding the byte `at` the kind `error`.
#[verus_spec(
    requires tiled(old(tokens)@, s@, s@.len() as int),
    ensures tiled(final(tokens)@, s@, s@.len() as int),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the proof reads the text")
)]
pub(crate) fn mark<K: Copy>(tokens: &mut Vec<Token<K>>, s: &[u8], at: usize, error: K) {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= tokens@.len(),
            tiled(tokens@, s@, s@.len() as int),
        decreases tokens@.len() - k,
    ))]
    while k < tokens.len() {
        let token = tokens[k];
        if token.start <= at && at < token.end {
            proof_decl! { let ghost before = tokens@; }
            tokens.set(
                k,
                Token {
                    kind: error,
                    start: token.start,
                    end: token.end,
                },
            );
            proof! {
                assert forall|i: int| 0 <= i < tokens@.len() implies
                    (#[trigger] tokens@[i]).start == before[i].start && tokens@[i].end == before[i].end by {}
                lemma_same_ranges(before, tokens@, s@, s@.len() as int);
            }
        }
        k += 1;
    }
}

verus! {

/// A byte of the form `10xxxxxx`.
pub open spec fn is_continuation(b: u8) -> bool {
    0x80 <= b < 0xC0
}

/// The characters that start before the byte offset `at`.
pub open spec fn chars(s: Seq<u8>, at: int) -> nat
    decreases at,
{
    if at <= 0 {
        0
    } else {
        chars(s, at - 1) + if is_continuation(s[at - 1]) {
            0nat
        } else {
            1nat
        }
    }
}

/// The tokens cover `s[..upto]` in order, with no gap, overlap or empty token, and none
/// after the first starts inside a character.
pub open spec fn tiled<K>(t: Seq<Token<K>>, s: Seq<u8>, upto: int) -> bool {
    &&& t.len() == 0 ==> upto == 0
    &&& t.len() > 0 ==> t[0].start == 0 && t[t.len() - 1].end == upto
    &&& forall|k: int| 0 <= k < t.len() ==> (#[trigger] t[k]).start < t[k].end <= s.len()
    &&& forall|k: int|
        0 < k < t.len() ==> (#[trigger] t[k]).start == t[k - 1].end && !is_continuation(
            s[t[k].start as int],
        )
    &&& upto < s.len() && upto > 0 ==> !is_continuation(s[upto])
}

proof fn lemma_same_ranges<K>(a: Seq<Token<K>>, b: Seq<Token<K>>, s: Seq<u8>, upto: int)
    requires
        tiled(a, s, upto),
        a.len() == b.len(),
        forall|i: int|
            0 <= i < b.len() ==> (#[trigger] b[i]).start == a[i].start && b[i].end == a[i].end,
    ensures
        tiled(b, s, upto),
{
    assert forall|k: int| 0 <= k < b.len() implies (#[trigger] b[k]).start < b[k].end
        <= s.len() by {
        assert(a[k].start < a[k].end);
    }
    assert forall|k: int| 0 < k < b.len() implies (#[trigger] b[k]).start == b[k - 1].end
        && !is_continuation(s[b[k].start as int]) by {
        assert(a[k].start == a[k - 1].end);
        assert(b[k - 1].end == a[k - 1].end);
    }
}

} // verus!
