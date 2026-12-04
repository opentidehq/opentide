//! [`TokenSet`]: a set of token kinds, as a fixed bitset.
//!
//! Proved with Verus (#2588, `.agents/skills/verus/SKILL.md`): the set's
//! view is the kinds below [`TokenSet::CAPACITY`] whose bit is set, and
//! [`TokenSet::with`], [`TokenSet::union`], [`TokenSet::contains`] and
//! [`TokenSet::is_empty`] are insert, union, membership and emptiness of that
//! view, for every set and every kind (`cargo xtask verify`). A normal build
//! erases the specs and proofs.

use rowan::SyntaxKind;
use std::fmt;
use vstd::prelude::*;

verus! {

// rowan's `SyntaxKind(pub u16)`: a plain number, read through its field.
// Trusted: docs/internal/proofs.md.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSyntaxKind(SyntaxKind);

/// 64-bit words in a [`TokenSet`].
const WORDS: usize = 8;

/// Whether bit `i` of `w` is set.
pub open spec fn bit(w: u64, i: u64) -> bool {
    (w >> i) & 1u64 == 1u64
}

/// Setting bit `k` of `w` sets it and leaves every other bit as it was.
proof fn lemma_set_bit(w: u64, k: u64, i: u64)
    requires
        k < 64,
        i < 64,
    ensures
        bit(w | (1u64 << k), i) == (bit(w, i) || i == k),
{
    assert(((w | (1u64 << k)) >> i) & 1u64 == 1u64 <==> (((w >> i) & 1u64 == 1u64) || i == k))
        by (bit_vector)
        requires
            k < 64,
            i < 64,
    ;
}

/// Bit `i` of `a | b` is bit `i` of `a` or of `b`.
proof fn lemma_or_bit(a: u64, b: u64, i: u64)
    requires
        i < 64,
    ensures
        bit(a | b, i) == (bit(a, i) || bit(b, i)),
{
    assert(((a | b) >> i) & 1u64 == 1u64 <==> (((a >> i) & 1u64 == 1u64) || ((b >> i) & 1u64
        == 1u64))) by (bit_vector)
        requires
            i < 64,
    ;
}

/// `w & (1 << k) != 0` tests bit `k` of `w`.
proof fn lemma_test_bit(w: u64, k: u64)
    requires
        k < 64,
    ensures
        (w & (1u64 << k) != 0) == bit(w, k),
{
    assert((w & (1u64 << k) != 0) <==> ((w >> k) & 1u64 == 1u64)) by (bit_vector)
        requires
            k < 64,
    ;
}

/// A word with a bit set at `n` or above has a set bit `i` in `n..64`.
proof fn lemma_some_bit_from(w: u64, n: u64)
    requires
        n < 64,
        w >> n != 0,
    ensures
        exists|i: u64| n <= i < 64 && #[trigger] bit(w, i),
    decreases 64 - n,
{
    if !bit(w, n) {
        assert(n < 63 && (w >> (n + 1)) != 0) by (bit_vector)
            requires
                n < 64,
                w >> n != 0,
                (w >> n) & 1u64 != 1u64,
        ;
        lemma_some_bit_from(w, (n + 1) as u64);
    }
}

/// A word is zero exactly when none of its 64 bits is set.
proof fn lemma_zero_iff_no_bit(w: u64)
    ensures
        (w == 0) == (forall|i: u64| i < 64 ==> !#[trigger] bit(w, i)),
{
    if w == 0 {
        assert forall|i: u64| i < 64 implies !#[trigger] bit(w, i) by {
            assert((0u64 >> i) & 1u64 == 0u64) by (bit_vector);
        }
    } else {
        assert(w >> 0u64 != 0) by (bit_vector)
            requires
                w != 0,
        ;
        lemma_some_bit_from(w, 0);
    }
}

/// A set of token kinds: what the parser looked for at a failure, and the
/// recovery sets a grammar stops at. It holds kinds below
/// [`TokenSet::CAPACITY`]; a language numbers its token kinds first, so its
/// node kinds may go past it.
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct TokenSet([u64; WORDS]);

impl TokenSet {
    /// The number of kinds a set can hold: kinds `0..CAPACITY`.
    pub const CAPACITY: u16 = 512;

    /// The kinds the set holds: kind `k` is bit `k % 64` of word `k / 64`,
    /// for `k` below [`TokenSet::CAPACITY`].
    pub closed spec fn view(self) -> ISet<u16> {
        ISet::new(|k: u16| k < 512 && bit(self.0[(k / 64) as int], (k % 64) as u64))
    }

    /// This set and `kind`, a kind the set can hold: [`TokenSet::with`]
    /// checks that it does.
    pub(crate) const fn insert(self, kind: SyntaxKind) -> (r: Self)
        requires
            kind.0 < 512,
        ensures
            r@ == self@.insert(kind.0),
    {
        let mut words = self.0;
        let w = (kind.0 / 64) as usize;
        let k = (kind.0 % 64) as u64;
        words[w] = words[w] | (1u64 << k);
        let r = Self(words);
        proof {
            assert forall|j: u16| #[trigger] r@.contains(j) == self@.insert(kind.0).contains(j) by {
                if j < 512 && j / 64 == kind.0 / 64 {
                    lemma_set_bit(self.0[w as int], k, (j % 64) as u64);
                }
            }
            assert(r@ =~= self@.insert(kind.0));
        }
        r
    }

    /// Both sets.
    #[must_use]
    pub const fn union(self, other: Self) -> (r: Self)
        ensures
            r@ == self@.union(other@),
    {
        let mut words = self.0;
        let mut i = 0;
        while i < WORDS
            invariant
                0 <= i <= WORDS,
                forall|n: int| 0 <= n < i ==> #[trigger] words[n] == self.0[n] | other.0[n],
                forall|n: int| i <= n < WORDS ==> #[trigger] words[n] == self.0[n],
            decreases WORDS - i,
        {
            words[i] |= other.0[i];
            i += 1;
        }
        let r = Self(words);
        proof {
            assert forall|j: u16| #[trigger] r@.contains(j) == self@.union(other@).contains(j) by {
                if j < 512 {
                    lemma_or_bit(self.0[(j / 64) as int], other.0[(j / 64) as int], (j % 64) as u64);
                }
            }
            assert(r@ =~= self@.union(other@));
        }
        r
    }

    /// Whether `kind` is in the set; never for a kind the set cannot hold.
    pub const fn contains(self, kind: SyntaxKind) -> (r: bool)
        ensures
            r == self@.contains(kind.0),
    {
        if kind.0 < Self::CAPACITY {
            let k = (kind.0 % 64) as u64;
            proof {
                lemma_test_bit(self.0[(kind.0 / 64) as int], k);
            }
            self.0[(kind.0 / 64) as usize] & (1u64 << k) != 0
        } else {
            false
        }
    }

    /// Whether the set is empty.
    pub const fn is_empty(self) -> (r: bool)
        ensures
            r == (self@ == ISet::<u16>::empty()),
    {
        let mut i = 0;
        while i < WORDS
            invariant
                0 <= i <= WORDS,
                forall|n: int| 0 <= n < i ==> #[trigger] self.0[n] == 0,
            decreases WORDS - i,
        {
            if self.0[i] != 0 {
                proof {
                    lemma_zero_iff_no_bit(self.0[i as int]);
                    let b = choose|b: u64| b < 64 && #[trigger] bit(self.0[i as int], b);
                    let k = (i * 64 + b) as u16;
                    assert(k / 64 == i && k % 64 == b);
                    assert(self@.contains(k));
                }
                return false;
            }
            i += 1;
        }
        proof {
            assert forall|k: u16| !#[trigger] self@.contains(k) by {
                if k < 512 {
                    lemma_zero_iff_no_bit(self.0[(k / 64) as int]);
                }
            }
            assert(self@ =~= ISet::<u16>::empty());
        }
        true
    }
}

} // verus!

// The proofs read the capacity as 512: eight words of 64 bits.
const _: () = assert!(TokenSet::CAPACITY as usize == WORDS * 64);

impl TokenSet {
    /// No kind.
    pub const EMPTY: Self = Self([0; WORDS]);

    /// The set of `kinds`.
    ///
    /// # Panics
    ///
    /// When a kind is [`TokenSet::CAPACITY`] or more: a set never drops a kind
    /// silently. In a `const` item that is a compile error; at run time it
    /// fails the first test that reaches the kind.
    pub const fn new(kinds: &[SyntaxKind]) -> Self {
        let mut set = Self::EMPTY;
        let mut i = 0;
        while i < kinds.len() {
            set = set.with(kinds[i]);
            i += 1;
        }
        set
    }

    /// This set and `kind` ([`TokenSet::insert`], proved, once the kind is
    /// checked to fit).
    ///
    /// # Panics
    ///
    /// As [`TokenSet::new`], when `kind` does not fit.
    #[must_use]
    pub const fn with(self, kind: SyntaxKind) -> Self {
        assert!(
            kind.0 < Self::CAPACITY,
            "a token kind does not fit a TokenSet: number token kinds below TokenSet::CAPACITY"
        );
        self.insert(kind)
    }

    /// The number of kinds in the set.
    pub fn len(self) -> usize {
        self.0.iter().map(|w| w.count_ones() as usize).sum()
    }

    /// The kinds in the set, smallest first.
    pub fn iter(self) -> impl Iterator<Item = SyntaxKind> {
        self.0.into_iter().zip(0u16..).flat_map(|(word, n)| {
            let mut rest = word;
            std::iter::from_fn(move || {
                if rest == 0 {
                    return None;
                }
                #[expect(
                    clippy::cast_possible_truncation,
                    reason = "trailing_zeros of a non-zero u64 is below 64"
                )]
                let bit = rest.trailing_zeros() as u16;
                rest &= rest - 1;
                Some(SyntaxKind(n * 64 + bit))
            })
        })
    }
}

impl fmt::Debug for TokenSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.iter().map(|k| k.0)).finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_word_boundary_is_held() {
        let edges = [0, 1, 63, 64, 65, 127, 128, 255, 256, 511].map(SyntaxKind);
        let set = TokenSet::new(&edges);
        assert_eq!(set.iter().collect::<Vec<_>>(), edges);
        assert_eq!(set.len(), edges.len());
        for kind in edges {
            assert!(set.contains(kind), "{kind:?}");
        }
        for kind in [2, 62, 66, 129, 254, 257, 510].map(SyntaxKind) {
            assert!(!set.contains(kind), "{kind:?}");
        }
    }

    #[test]
    fn a_kind_past_the_capacity_is_never_contained() {
        assert_eq!(TokenSet::CAPACITY, 512);
        let full = (0..TokenSet::CAPACITY).fold(TokenSet::EMPTY, |s, k| s.with(SyntaxKind(k)));
        assert_eq!(full.len(), 512);
        assert!(!full.contains(SyntaxKind(512)));
        assert!(!full.contains(SyntaxKind(u16::MAX)));
    }

    #[test]
    #[should_panic(expected = "does not fit a TokenSet")]
    fn a_kind_past_the_capacity_is_refused_not_dropped() {
        let _ = TokenSet::new(&[SyntaxKind(1), SyntaxKind(512)]);
    }

    #[test]
    fn union_and_emptiness() {
        let a = TokenSet::new(&[SyntaxKind(3), SyntaxKind(300)]);
        let b = TokenSet::new(&[SyntaxKind(3), SyntaxKind(70)]);
        assert_eq!(
            a.union(b).iter().collect::<Vec<_>>(),
            [3, 70, 300].map(SyntaxKind)
        );
        assert!(TokenSet::EMPTY.is_empty());
        assert!(!a.is_empty());
        assert_eq!(format!("{a:?}"), "{3, 300}");
    }
}
