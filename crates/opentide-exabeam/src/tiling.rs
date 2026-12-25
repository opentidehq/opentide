//! The lexemes the grammar records, built so that they tile the source
//! (#2943). The grammar ([`crate::parser`]) reads each token where it
//! expects one and records it here; [`Tiling`] owns the lexemes and how far
//! they cover the text, and keeps them a tiling up to there whatever it is
//! given: blanks before a token become a trivia lexeme, and a token that
//! starts before the covered end becomes an error lexeme from there, never an
//! overlap, and is never recorded as itself. The `Tiling` holds the text it
//! tiles, and that its lexemes tile it is its type invariant, so no caller
//! has a precondition to keep. [`input`] gives `Input::new` the lexemes at a
//! verified call, so its `tiled` precondition is proved, not trusted.

use opentide_parse::{Grammar, Input, Lexeme, push_lexeme};
#[cfg(verus_keep_ghost)]
use opentide_parse::{lemma_tiles_push, lexeme_span, tiled, tiles};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_start_end_of_seq};

/// What [`Tiling::token`] recorded.
#[verus_verify]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Recorded {
    /// The token, as given.
    Token,
    /// An error lexeme from the covered end to the token's end (on the next
    /// char boundary, inside the text): the token started before the covered
    /// end, or ended off a char boundary or past the text, or started past
    /// the covered end at an offset `gap` cannot record (inside a character),
    /// so the blanks before it are in the error lexeme too. Only a grammar
    /// bug reaches it.
    Error,
    /// Nothing: the token is empty, ends at or before the covered end, or
    /// starts at or past the end of the text.
    Nothing,
}

/// The lexemes recorded so far, and the end of the last (`covered`): they
/// tile a text up to `covered` (`wf`). [`Tiling`] pairs them with the text.
#[verus_verify]
struct Tiles {
    lexemes: Vec<Lexeme>,
    covered: usize,
    blank: rowan::SyntaxKind,
    error: rowan::SyntaxKind,
    #[cfg(verus_keep_ghost_body)]
    spans: Ghost<Seq<(int, int)>>,
}

/// The length of `s` in bytes.
#[expect(
    clippy::needless_as_bytes,
    reason = "Verus bounds a slice's length, not a str's"
)]
#[verus_spec(r => ensures r == s.spec_bytes().len())]
fn text_len(s: &str) -> usize {
    s.as_bytes().len()
}

/// The first char boundary at or after `at`, within `s`.
#[verus_spec(r =>
    requires
        at <= s.spec_bytes().len(),
    ensures
        at <= r <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), r as int),
)]
fn boundary_from(s: &str, at: usize) -> usize {
    let n = text_len(s);
    proof! {
        encode_utf8_valid_utf8(s@);
        is_char_boundary_start_end_of_seq(s.spec_bytes());
    }
    let mut r = at;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == s.spec_bytes().len(),
            at <= r <= n,
            is_char_boundary(s.spec_bytes(), n as int),
        decreases n - r,
    ))]
    while r < n && !s.is_char_boundary(r) {
        r += 1;
    }
    r
}

#[verus_verify]
impl Tiles {
    /// No lexeme yet; trivia is of kind `blank`, an error lexeme of `error`.
    #[verus_spec(r => ensures forall|b: Seq<u8>| r.wf(b), r.end() == 0)]
    fn new(blank: rowan::SyntaxKind, error: rowan::SyntaxKind) -> Self {
        proof_with! { spans: Ghost(Seq::empty()) }
        Tiles {
            lexemes: Vec::new(),
            covered: 0,
            blank,
            error,
        }
    }

    /// The end of the last lexeme recorded.
    #[verus_spec(r => ensures r == self.end())]
    fn covered(&self) -> usize {
        self.covered
    }

    /// Records a lexeme of `kind` from the covered end to `end`, a char
    /// boundary past it.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            unused_variables,
            reason = "ghost: the proof reads `text`, a build erases it"
        )
    )]
    #[verus_spec(
        requires
            old(self).wf(text.spec_bytes()),
            old(self).covered < end <= text.spec_bytes().len(),
            is_char_boundary(text.spec_bytes(), end as int),
        ensures
            final(self).wf(text.spec_bytes()),
            final(self).end() == end,
            final(self).last_span() == (old(self).end(), end as int),
            final(self).blank == old(self).blank,
            final(self).error == old(self).error,
    )]
    fn record(&mut self, text: &str, kind: rowan::SyntaxKind, end: usize) {
        proof_decl! { let ghost b = text.spec_bytes(); }
        proof_decl! { let ghost before = self.lexemes@; }
        push_lexeme(&mut self.lexemes, kind, self.covered, end);
        proof! {
            lemma_tiles_push(self.spans@, b, self.covered as int, end as int);
            let spans = self.spans@.push((self.covered as int, end as int));
            assert forall|k: int| 0 <= k < spans.len() implies lexeme_span(
                #[trigger] self.lexemes@[k],
            ) == spans[k] by {
                if k < before.len() {
                    assert(self.lexemes@[k] == before[k]);
                }
            }
            self.spans = Ghost(spans);
        }
        self.covered = end;
    }

    /// The text from the covered end to `to` as one trivia lexeme (the
    /// blanks between tokens). Nothing when `to` is not past the covered end,
    /// or is past the text or not on a char boundary.
    #[verus_spec(
        requires
            old(self).wf(text.spec_bytes()),
        ensures
            final(self).wf(text.spec_bytes()),
            old(self).end() <= final(self).end(),
            final(self).end() == if old(self).end() < to <= text.spec_bytes().len()
                && is_char_boundary(text.spec_bytes(), to as int) {
                to as int
            } else {
                old(self).end()
            },
    )]
    fn gap(&mut self, text: &str, to: usize) {
        if to > self.covered && to <= text_len(text) && text.is_char_boundary(to) {
            let blank = self.blank;
            self.record(text, blank, to);
        }
    }

    /// A token of `kind` over `start..end`, after the blanks before it.
    /// Starting at the covered end (or after blanks), on char boundaries
    /// inside the text, it is recorded as given. Starting before the covered
    /// end, or off a char boundary, the text from the covered end to its end
    /// (on the next char boundary, inside the text) is one error lexeme:
    /// never an overlap. Empty, ending at or before the covered end, or
    /// starting at or past the end of the text, nothing, and the covered end
    /// stays.
    #[verus_spec(r =>
        requires
            old(self).wf(text.spec_bytes()),
        ensures
            final(self).wf(text.spec_bytes()),
            old(self).end() <= final(self).end(),
            // Every span the text and the covered end allow is recorded as given.
            r == Recorded::Token <==> old(self).end() <= start < end <= text.spec_bytes().len()
                && is_char_boundary(text.spec_bytes(), start as int)
                && is_char_boundary(text.spec_bytes(), end as int),
            // Text past the covered end is never dropped.
            start < end && start < text.spec_bytes().len() && old(self).end() < end
                && old(self).end() < text.spec_bytes().len() ==> r != Recorded::Nothing,
            r == Recorded::Token ==> final(self).end() == end,
            start < old(self).end() ==> r != Recorded::Token,
            r == Recorded::Token ==> old(self).end() <= start && final(self).last_span() == (
                start as int,
                end as int,
            ),
            r == Recorded::Nothing ==> final(self).end() == old(self).end(),
    )]
    fn token(&mut self, text: &str, kind: rowan::SyntaxKind, start: usize, end: usize) -> Recorded {
        let len = text_len(text);
        proof! {
            // The covered end is a char boundary: the start, or the last lexeme's end.
            encode_utf8_valid_utf8(text@);
            is_char_boundary_start_end_of_seq(text.spec_bytes());
            assert(is_char_boundary(text.spec_bytes(), self.covered as int)) by {
                if self.spans@.len() > 0 {
                    let last = self.spans@.len() - 1;
                    assert(self.spans@[last].0 < self.spans@[last].1);
                    assert(self.spans@[last].1 == self.covered);
                }
            }
        }
        // The grammar's own tokens: from the covered end or past it, ending on a char boundary
        // inside the text. Their end is its own boundary, so no scan for one (#3225's cost).
        if self.covered <= start && start < end && end <= len && text.is_char_boundary(end) {
            self.gap(text, start);
            if start == self.covered {
                self.record(text, kind, end);
                return Recorded::Token;
            }
            // `start` is inside a character: `gap` left the covered end, before `start`.
            let error = self.error;
            self.record(text, error, end);
            return Recorded::Error;
        }
        let stop = boundary_from(text, if end < len { end } else { len });
        // Nothing to record: the covered end stays (no blanks before it either; the caller's
        // `gap` records those).
        if end <= start || stop <= self.covered || stop <= start {
            return Recorded::Nothing;
        }
        self.gap(text, start);
        if start == self.covered && start < end && end <= len && text.is_char_boundary(end) {
            self.record(text, kind, end);
            return Recorded::Token;
        }
        // `gap` moved the covered end to `start` or left it, and `start < stop`.
        let error = self.error;
        self.record(text, error, stop);
        Recorded::Error
    }

    /// The lexemes, the rest of the text a trivia lexeme: they tile it.
    #[verus_spec(r => requires self.wf(text.spec_bytes()), ensures tiled(r@, text.spec_bytes()))]
    fn finish(self, text: &str) -> Vec<Lexeme> {
        let mut t = self;
        let len = text_len(text);
        proof! {
            encode_utf8_valid_utf8(text@);
            is_char_boundary_start_end_of_seq(text.spec_bytes());
        }
        if t.covered < len {
            let blank = t.blank;
            t.record(text, blank, len);
        }
        proof! {
            assert(t.lexemes@.map_values(|l: Lexeme| lexeme_span(l)) =~= t.spans@);
        }
        t.lexemes
    }
}

/// The lexemes recorded over a text, with the text: they tile it up to the
/// covered end, the type invariant, so every method keeps it and none has a
/// precondition.
#[verus_verify]
pub(crate) struct Tiling<'a> {
    text: &'a str,
    tiles: Tiles,
}

#[verus_verify]
impl<'a> Tiling<'a> {
    /// No lexeme of `text` yet; trivia is of kind `blank`, an error lexeme of
    /// `error`.
    #[verus_spec(r => ensures r.end() == 0)]
    pub(crate) fn new(text: &'a str, blank: rowan::SyntaxKind, error: rowan::SyntaxKind) -> Self {
        Tiling {
            text,
            tiles: Tiles::new(blank, error),
        }
    }

    /// The end of the last lexeme recorded.
    #[verus_spec(r => ensures r == self.end())]
    pub(crate) fn covered(&self) -> usize {
        self.tiles.covered()
    }

    /// The text and the tiles, `self` left an empty tiling of the text: a
    /// method changes the tiles of its own and puts the tiling back whole,
    /// so the type invariant is checked there (Verus takes no `&mut` of a
    /// field of a type with an invariant from a function that may unwind,
    /// and pushing to a `Vec` may).
    #[inline]
    #[verus_spec(r =>
        ensures
            r.1.wf(r.0.spec_bytes()),
            r.0.spec_bytes() == old(self).bytes(),
            r.1.end() == old(self).end(),
    )]
    fn take(&mut self) -> (&'a str, Tiles) {
        let mut t = Tiling {
            text: self.text,
            tiles: Tiles::new(self.tiles.blank, self.tiles.error),
        };
        core::mem::swap(self, &mut t);
        proof! {
            use_type_invariant(&t);
        }
        (t.text, t.tiles)
    }

    /// The text from the covered end to `to` as one trivia lexeme (the
    /// blanks between tokens). Nothing when `to` is not past the covered end,
    /// or is past the text or not on a char boundary.
    #[inline]
    #[verus_spec(
        ensures
            old(self).end() <= final(self).end(),
            final(self).bytes() == old(self).bytes(),
            final(self).end() == if old(self).end() < to <= old(self).bytes().len()
                && is_char_boundary(old(self).bytes(), to as int) {
                to as int
            } else {
                old(self).end()
            },
    )]
    pub(crate) fn gap(&mut self, to: usize) {
        let (text, mut tiles) = self.take();
        tiles.gap(text, to);
        *self = Tiling { text, tiles };
    }

    /// A token of `kind` over `start..end`, after the blanks before it
    /// (`Tiles::token`): recorded as given only from the covered end or past
    /// it; one that starts before it is never recorded as itself.
    #[inline]
    #[verus_spec(r =>
        ensures
            final(self).bytes() == old(self).bytes(),
            old(self).end() <= final(self).end(),
            r == Recorded::Token <==> old(self).end() <= start < end <= old(self).bytes().len()
                && is_char_boundary(old(self).bytes(), start as int) && is_char_boundary(
                old(self).bytes(),
                end as int,
            ),
            start < end && start < old(self).bytes().len() && old(self).end() < end
                && old(self).end() < old(self).bytes().len() ==> r != Recorded::Nothing,
            r == Recorded::Token ==> final(self).end() == end,
            start < old(self).end() ==> r != Recorded::Token,
            r == Recorded::Token ==> old(self).end() <= start && final(self).last_span() == (
                start as int,
                end as int,
            ),
            r == Recorded::Nothing ==> final(self).end() == old(self).end(),
    )]
    pub(crate) fn token(&mut self, kind: rowan::SyntaxKind, start: usize, end: usize) -> Recorded {
        let (text, mut tiles) = self.take();
        let r = tiles.token(text, kind, start, end);
        *self = Tiling { text, tiles };
        r
    }

    /// The lexemes, the rest of the text a trivia lexeme: they tile it.
    #[verus_spec(r => ensures tiled(r@, self.bytes()))]
    pub(crate) fn finish(self) -> Vec<Lexeme> {
        proof! {
            use_type_invariant(&self);
        }
        self.tiles.finish(self.text)
    }
}

/// The parser's input: the text and the lexemes `tiling` recorded over it,
/// the rest of the text a trivia lexeme. `Input::new`'s `tiled` is proved
/// here, from the tiling's type invariant alone.
#[verus_verify]
pub(crate) fn input(tiling: Tiling<'_>, grammar: Grammar) -> Input<'_> {
    let text = tiling.text;
    let lexemes = tiling.finish();
    Input::new(text, lexemes, grammar)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

impl Tiles {
    /// The lexemes tile `b` up to `covered`, which is inside it.
    closed spec fn wf(self, b: Seq<u8>) -> bool {
        &&& self.covered <= b.len()
        &&& self.lexemes@.len() == self.spans@.len()
        &&& forall|k: int|
            0 <= k < self.spans@.len() ==> lexeme_span(#[trigger] self.lexemes@[k])
                == self.spans@[k]
        &&& tiles(self.spans@, b, self.covered as int)
    }

    /// How far the lexemes cover the text.
    closed spec fn end(self) -> int {
        self.covered as int
    }

    /// The span of the last lexeme recorded.
    closed spec fn last_span(self) -> (int, int) {
        self.spans@.last()
    }
}

#[expect(
    clippy::elidable_lifetime_names,
    reason = "the type invariant of Verus matches the impl's generics"
)]
impl<'a> Tiling<'a> {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        self.tiles.wf(self.text.spec_bytes())
    }

    /// How far the lexemes cover the text.
    pub(crate) closed spec fn end(self) -> int {
        self.tiles.end()
    }

    /// The span of the last lexeme recorded.
    pub(crate) closed spec fn last_span(self) -> (int, int) {
        self.tiles.last_span()
    }

    /// The bytes of the text.
    pub(crate) closed spec fn bytes(self) -> Seq<u8> {
        self.text.spec_bytes()
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{Recorded, Tiling, input};
    use crate::parser::GRAMMAR;
    use crate::syntax::SyntaxKind as K;

    /// The spans `text`'s tiling ends with, and their kinds.
    fn finished(tiling: Tiling<'_>) -> Vec<(K, usize, usize)> {
        tiling
            .finish()
            .iter()
            .map(|l| {
                (
                    K::from_raw(l.kind),
                    usize::from(l.range.start()),
                    usize::from(l.range.end()),
                )
            })
            .collect()
    }

    fn tiling(text: &str) -> Tiling<'_> {
        Tiling::new(text, K::Whitespace.raw(), K::Error.raw())
    }

    #[test]
    fn tokens_and_the_blanks_between_them_tile_the_text() {
        let text = "a  bc d";
        let mut t = tiling(text);
        assert_eq!(t.token(K::Word.raw(), 0, 1), Recorded::Token);
        assert_eq!(t.token(K::Word.raw(), 3, 5), Recorded::Token);
        assert_eq!(t.covered(), 5);
        assert_eq!(
            finished(t),
            vec![
                (K::Word, 0, 1),
                (K::Whitespace, 1, 3),
                (K::Word, 3, 5),
                (K::Whitespace, 5, 7),
            ]
        );
    }

    /// A token that starts before the covered end is an error lexeme from
    /// there, not an overlap; one inside what is covered is nothing (#2943).
    #[test]
    fn a_token_before_the_covered_end_is_no_overlap() {
        let text = "abcdef";
        let mut t = tiling(text);
        assert_eq!(t.token(K::Word.raw(), 0, 3), Recorded::Token);
        assert_eq!(t.token(K::Word.raw(), 1, 5), Recorded::Error);
        assert_eq!(t.token(K::Word.raw(), 2, 4), Recorded::Nothing);
        assert_eq!(t.token(K::Word.raw(), 5, 9), Recorded::Error);
        assert_eq!(
            finished(t),
            vec![(K::Word, 0, 3), (K::Error, 3, 5), (K::Error, 5, 6)]
        );
    }

    /// An end inside a character is moved to the character's end; a start
    /// inside one is no gap.
    #[test]
    fn ends_stay_on_char_boundaries() {
        let text = "é ü";
        let mut t = tiling(text);
        assert_eq!(t.token(K::Word.raw(), 0, 1), Recorded::Error);
        assert_eq!(t.covered(), 2);
        assert_eq!(t.token(K::Word.raw(), 4, 5), Recorded::Error);
        assert_eq!(finished(t), vec![(K::Error, 0, 2), (K::Error, 2, 5)]);
    }

    /// Nothing is recorded, and the covered end stays, for an empty token
    /// and one that starts at or past the end of the text: the blanks before
    /// it are the caller's `gap` (review of #3225).
    #[test]
    fn nothing_leaves_the_covered_end() {
        let text = "ab  ";
        let mut t = tiling(text);
        assert_eq!(t.token(K::Word.raw(), 0, 2), Recorded::Token);
        assert_eq!(t.token(K::Word.raw(), 3, 3), Recorded::Nothing);
        assert_eq!(t.token(K::Word.raw(), 4, 6), Recorded::Nothing);
        assert_eq!(t.covered(), 2);
        assert_eq!(finished(t), vec![(K::Word, 0, 2), (K::Whitespace, 2, 4)]);
    }

    #[test]
    fn an_empty_text_has_no_lexeme() {
        assert!(finished(tiling("")).is_empty());
        let _ = input(tiling(""), GRAMMAR);
    }
}
