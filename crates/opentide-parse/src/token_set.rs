//! [`TokenSet`]: a set of token kinds, as a fixed bitset, and [`TokenKind`],
//! a kind a set can hold.
//!
//! Proved with Verus (#2588, `.agents/skills/verus/SKILL.md`): a
//! [`TokenKind`] is always below [`TokenSet::CAPACITY`] (a type invariant:
//! [`TokenKind::new`] says no to any other kind), the set's view is the kinds
//! whose bit is set, and [`TokenSet::of`], [`TokenSet::with`],
//! [`TokenSet::union`], [`TokenSet::contains`] and [`TokenSet::is_empty`] are
//! the set of a list (when every kind fits), insert, union, membership and emptiness of that view,
//! for every set and every kind (`cargo xtask verify`). None of them can
//! panic. A normal build erases the specs and proofs.

use rowan::SyntaxKind;
use std::fmt;
use vstd::prelude::*;

/// 64-bit words in a [`TokenSet`].
#[verus_verify]
const WORDS: usize = 8;

/// A kind a [`TokenSet`] can hold: one below [`TokenSet::CAPACITY`]. A
/// language numbers its token kinds first, so every token kind is one; its
/// node kinds may go past the capacity. Only [`TokenKind::new`] makes one, so
/// a set never meets a kind it cannot hold.
#[verus_verify]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct TokenKind(u16);

#[verus_verify]
impl TokenKind {
    /// `kind`, when a set can hold it: `None` for a kind at or past
    /// [`TokenSet::CAPACITY`].
    #[must_use]
    #[verus_spec(r => ensures (kind.0 < 512) == (r is Some), r is Some ==> r->Some_0@ == kind.0)]
    pub const fn new(kind: SyntaxKind) -> Option<Self> {
        if kind.0 < TokenSet::CAPACITY {
            Some(Self(kind.0))
        } else {
            None
        }
    }

    /// The kind as rowan numbers it.
    #[must_use]
    #[verus_spec(r => ensures r.0 == self@)]
    pub const fn kind(self) -> SyntaxKind {
        SyntaxKind(self.0)
    }
}

/// A set of token kinds: what the parser looked for at a failure, and the
/// recovery sets a grammar stops at. It holds [`TokenKind`]s: kinds below
/// [`TokenSet::CAPACITY`].
#[verus_verify]
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct TokenSet([u64; WORDS]);

#[verus_verify]
impl TokenSet {
    /// The number of kinds a set can hold: kinds `0..CAPACITY`.
    pub const CAPACITY: u16 = 512;

    /// No kind.
    #[verus_spec(r => ensures r@ == ISet::<u16>::empty())]
    pub(crate) const fn empty() -> Self {
        let r = Self([0, 0, 0, 0, 0, 0, 0, 0]);
        proof! {
            lemma_zero_iff_no_bit(0);
            assert(r@ =~= ISet::<u16>::empty());
        }
        r
    }

    /// The set of `kinds`, when a set can hold every one of them: `None`
    /// when one is at or past [`TokenSet::CAPACITY`]. For a set written in
    /// the source, [`token_set!`](crate::token_set) checks that at build time.
    #[must_use]
    #[verus_spec(r =>
        ensures
            (forall|i: int| 0 <= i < kinds@.len() ==> #[trigger] kinds@[i].0 < 512) == (r is Some),
            r is Some ==> forall|k: u16| #[trigger]
                r->Some_0@.contains(k) <==> exists|i: int|
                    0 <= i < kinds@.len() && #[trigger] kinds@[i].0 == k,
    )]
    pub const fn of(kinds: &[SyntaxKind]) -> Option<Self> {
        let mut set = Self::empty();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= i <= kinds@.len(),
                forall|j: int| 0 <= j < i ==> #[trigger] kinds@[j].0 < 512,
                forall|k: u16| #[trigger]
                    set@.contains(k) <==> exists|j: int| 0 <= j < i && #[trigger] kinds@[j].0 == k,
            decreases kinds@.len() - i,
        ))]
        while i < kinds.len() {
            let Some(kind) = TokenKind::new(kinds[i]) else {
                return None;
            };
            proof_decl! { let ghost before = set; }
            set = set.with(kind);
            proof! {
                assert forall|k: u16| #[trigger]
                    set@.contains(k) <==> exists|j: int|
                        0 <= j < i + 1 && #[trigger] kinds@[j].0 == k by {
                    if before@.contains(k) {
                        let j = choose|j: int| 0 <= j < i && #[trigger] kinds@[j].0 == k;
                        assert(0 <= j < i + 1 && kinds@[j].0 == k);
                    }
                    if k == kinds@[i as int].0 {
                        assert(0 <= i < i + 1 && kinds@[i as int].0 == k);
                    }
                }
            }
            i += 1;
        }
        Some(set)
    }

    /// This set and `kind`.
    #[must_use]
    #[verus_spec(r => ensures r@ == self@.insert(kind@))]
    pub const fn with(self, kind: TokenKind) -> Self {
        proof! {
            use_type_invariant(kind);
        }
        let mut words = self.0;
        let w = (kind.0 / 64) as usize;
        let k = (kind.0 % 64) as u64;
        words[w] = words[w] | (1u64 << k);
        let r = Self(words);
        proof! {
            assert forall|j: u16| #[trigger] r@.contains(j) == self@.insert(kind@).contains(j) by {
                if j < 512 && j / 64 == kind.0 / 64 {
                    lemma_set_bit(self.0[w as int], k, (j % 64) as u64);
                }
            }
            assert(r@ =~= self@.insert(kind@));
        }
        r
    }

    /// Both sets.
    #[must_use]
    #[verus_spec(r => ensures r@ == self@.union(other@))]
    pub const fn union(self, other: Self) -> Self {
        let mut words = self.0;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= i <= WORDS,
                forall|n: int| 0 <= n < i ==> #[trigger] words[n] == self.0[n] | other.0[n],
                forall|n: int| i <= n < WORDS ==> #[trigger] words[n] == self.0[n],
            decreases WORDS - i,
        ))]
        while i < WORDS {
            words[i] |= other.0[i];
            i += 1;
        }
        let r = Self(words);
        proof! {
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
    #[verus_spec(r => ensures r == self@.contains(kind.0))]
    pub const fn contains(self, kind: SyntaxKind) -> bool {
        if kind.0 < Self::CAPACITY {
            let k = (kind.0 % 64) as u64;
            proof! {
                lemma_test_bit(self.0[(kind.0 / 64) as int], k);
            }
            self.0[(kind.0 / 64) as usize] & (1u64 << k) != 0
        } else {
            false
        }
    }

    /// Whether the set is empty.
    #[verus_spec(r => ensures r == (self@ == ISet::<u16>::empty()))]
    pub const fn is_empty(self) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= i <= WORDS,
                forall|n: int| 0 <= n < i ==> #[trigger] self.0[n] == 0,
            decreases WORDS - i,
        ))]
        while i < WORDS {
            if self.0[i] != 0 {
                proof! {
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
        proof! {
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

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

// rowan's `SyntaxKind(pub u16)`: a plain number, read through its field.
// Trusted: docs/internal/proofs.md.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSyntaxKind(SyntaxKind);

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

impl TokenKind {
    /// The kind's number.
    pub closed spec fn view(self) -> u16 {
        self.0
    }

    /// Every `TokenKind` fits a set.
    #[verifier::type_invariant]
    spec fn fits(self) -> bool {
        self.0 < 512
    }
}

impl TokenSet {
    /// The kinds the set holds: kind `k` is bit `k % 64` of word `k / 64`,
    /// for `k` below [`TokenSet::CAPACITY`].
    pub closed spec fn view(self) -> ISet<u16> {
        ISet::new(|k: u16| k < 512 && bit(self.0[(k / 64) as int], (k % 64) as u64))
    }
}

} // verus!

// The proofs read the capacity as 512: eight words of 64 bits.
const _: () = assert!(TokenSet::CAPACITY as usize == WORDS * 64);

impl TokenSet {
    /// No kind.
    pub const EMPTY: Self = Self::empty();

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

/// The [`TokenSet`] of token kinds known at build time, evaluated in a
/// `const` block: a kind at or past [`TokenSet::CAPACITY`] (a node kind) fails
/// the build, so it never panics a run. Kinds only known at run time go
/// through [`TokenKind::new`].
///
/// ```
/// use opentide_parse::token_set;
/// use rowan::SyntaxKind;
///
/// const PIPE: SyntaxKind = SyntaxKind(7);
/// let stop = token_set![PIPE, SyntaxKind(9)];
/// assert!(stop.contains(PIPE));
/// ```
///
/// ```compile_fail
/// use opentide_parse::token_set;
/// let _ = token_set![rowan::SyntaxKind(512)];
/// ```
#[macro_export]
macro_rules! token_set {
    ($($kind:expr),* $(,)?) => {
        const {
            match $crate::TokenSet::of(&[$($kind),*]) {
                ::core::option::Option::Some(set) => set,
                ::core::option::Option::None => ::core::panic!(
                    "a kind at or past TokenSet::CAPACITY in token_set!: a set holds token kinds"
                ),
            }
        }
    };
}

impl fmt::Debug for TokenKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("TokenKind").field(&self.0).finish()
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

    fn token(kind: u16) -> TokenKind {
        TokenKind::new(SyntaxKind(kind)).unwrap()
    }

    fn set(kinds: &[u16]) -> TokenSet {
        TokenSet::of(&kinds.iter().map(|&k| SyntaxKind(k)).collect::<Vec<_>>()).unwrap()
    }

    #[test]
    fn every_word_boundary_is_held() {
        let edges = [0, 1, 63, 64, 65, 127, 128, 255, 256, 511];
        let set = set(&edges);
        assert_eq!(set.iter().collect::<Vec<_>>(), edges.map(SyntaxKind));
        assert_eq!(set.len(), edges.len());
        for kind in edges.map(SyntaxKind) {
            assert!(set.contains(kind), "{kind:?}");
        }
        for kind in [2, 62, 66, 129, 254, 257, 510].map(SyntaxKind) {
            assert!(!set.contains(kind), "{kind:?}");
        }
    }

    #[test]
    fn a_kind_past_the_capacity_is_no_token_kind_and_never_contained() {
        assert_eq!(TokenSet::CAPACITY, 512);
        assert_eq!(token(511).kind(), SyntaxKind(511));
        assert_eq!(TokenKind::new(SyntaxKind(512)), None);
        assert_eq!(TokenKind::new(SyntaxKind(u16::MAX)), None);
        let full = (0..TokenSet::CAPACITY).fold(TokenSet::EMPTY, |s, k| s.with(token(k)));
        assert_eq!(full.len(), 512);
        assert!(!full.contains(SyntaxKind(512)));
        assert!(!full.contains(SyntaxKind(u16::MAX)));
        assert_eq!(TokenSet::of(&[SyntaxKind(1), SyntaxKind(512)]), None);
        assert_eq!(token_set![SyntaxKind(1), SyntaxKind(511)], set(&[1, 511]));
    }

    #[test]
    fn union_and_emptiness() {
        let a = set(&[3, 300]);
        let b = set(&[3, 70]);
        assert_eq!(
            a.union(b).iter().collect::<Vec<_>>(),
            [3, 70, 300].map(SyntaxKind)
        );
        assert!(TokenSet::EMPTY.is_empty());
        assert!(set(&[]).is_empty());
        assert!(!a.is_empty());
        assert_eq!(format!("{a:?}"), "{3, 300}");
        assert_eq!(format!("{:?}", token(7)), "TokenKind(7)");
    }
}
