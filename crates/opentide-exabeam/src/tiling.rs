//! The lexemes the grammar records, built so that they tile the source
//! (#2943). The grammar ([`crate::parser`]) reads each token where it
//! expects one and records it here; [`Tiling`] owns the lexemes and how far
//! they cover the text, and keeps them a tiling up to there whatever it is
//! given: blanks before a token become a trivia lexeme, and a token that
//! starts before the covered end becomes an error lexeme from there, never an
//! overlap. [`input`] gives `Input::new` the lexemes at a verified call, so
//! its `tiled` precondition is proved, not trusted.

use opentide_parse::{Grammar, Input, Lexeme, push_lexeme};
#[cfg(verus_keep_ghost)]
use opentide_parse::{lemma_tiles_push, lexeme_span, tiled, tiles};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_start_end_of_seq};

verus! {

/// What [`Tiling::token`] recorded.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Recorded {
    /// The token, as given.
    Token,
    /// An error lexeme from the covered end to the token's end: the token
    /// started before it, or not on a char boundary.
    Error,
    /// Nothing: the token ends at or before the covered end.
    Nothing,
}

/// The lexemes recorded so far, and the end of the last (`covered`): they
/// tile the text up to `covered` (`wf`).
pub(crate) struct Tiling {
    lexemes: Vec<Lexeme>,
    covered: usize,
    blank: rowan::SyntaxKind,
    error: rowan::SyntaxKind,
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(dead_code, reason = "ghost: only the proofs read the spans")
    )]
    spans: Ghost<Seq<(int, int)>>,
}

/// The length of `s` in bytes.
#[expect(clippy::needless_as_bytes, reason = "Verus bounds a slice's length, not a str's")]
fn text_len(s: &str) -> (r: usize)
    ensures
        r == s.spec_bytes().len(),
{
    s.as_bytes().len()
}

/// The first char boundary at or after `at`, within `s`.
fn boundary_from(s: &str, at: usize) -> (r: usize)
    requires
        at <= s.spec_bytes().len(),
    ensures
        at <= r <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), r as int),
{
    let n = text_len(s);
    proof {
        encode_utf8_valid_utf8(s@);
        is_char_boundary_start_end_of_seq(s.spec_bytes());
    }
    let mut r = at;
    while r < n && !s.is_char_boundary(r)
        invariant
            n == s.spec_bytes().len(),
            at <= r <= n,
            is_char_boundary(s.spec_bytes(), n as int),
        decreases n - r,
    {
        r += 1;
    }
    r
}

impl Tiling {
    /// The lexemes tile `b` up to `covered`, which is inside it.
    pub(crate) closed spec fn wf(self, b: Seq<u8>) -> bool {
        &&& self.covered <= b.len()
        &&& self.lexemes@.len() == self.spans@.len()
        &&& forall|k: int|
            0 <= k < self.spans@.len() ==> lexeme_span(#[trigger] self.lexemes@[k])
                == self.spans@[k]
        &&& tiles(self.spans@, b, self.covered as int)
    }

    /// How far the lexemes cover the text.
    pub(crate) closed spec fn end(self) -> int {
        self.covered as int
    }

    /// No lexeme yet; trivia is of kind `blank`, an error lexeme of `error`.
    pub(crate) fn new(blank: rowan::SyntaxKind, error: rowan::SyntaxKind) -> (r: Self)
        ensures
            forall|b: Seq<u8>| r.wf(b),
            r.end() == 0,
    {
        Tiling { lexemes: Vec::new(), covered: 0, blank, error, spans: Ghost(Seq::empty()) }
    }

    /// The end of the last lexeme recorded.
    pub(crate) fn covered(&self) -> (r: usize)
        ensures
            r == self.end(),
    {
        self.covered
    }

    /// Records a lexeme of `kind` from the covered end to `end`, a char
    /// boundary past it.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "ghost: the proof reads `text`, a build erases it")
    )]
    fn record(&mut self, text: &str, kind: rowan::SyntaxKind, end: usize)
        requires
            old(self).wf(text.spec_bytes()),
            old(self).covered < end <= text.spec_bytes().len(),
            is_char_boundary(text.spec_bytes(), end as int),
        ensures
            final(self).wf(text.spec_bytes()),
            final(self).end() == end,
            final(self).blank == old(self).blank,
            final(self).error == old(self).error,
    {
        let ghost b = text.spec_bytes();
        let ghost before = self.lexemes@;
        push_lexeme(&mut self.lexemes, kind, self.covered, end);
        proof {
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
    pub(crate) fn gap(&mut self, text: &str, to: usize)
        requires
            old(self).wf(text.spec_bytes()),
        ensures
            final(self).wf(text.spec_bytes()),
            old(self).end() <= final(self).end(),
            final(self).end() == to || final(self).end() == old(self).end(),
    {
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
    /// never an overlap. Ending at or before the covered end, nothing.
    pub(crate) fn token(&mut self, text: &str, kind: rowan::SyntaxKind, start: usize, end: usize) -> (r: Recorded)
        requires
            old(self).wf(text.spec_bytes()),
        ensures
            final(self).wf(text.spec_bytes()),
            old(self).end() <= final(self).end(),
            r == Recorded::Token ==> final(self).end() == end,
    {
        let len = text_len(text);
        self.gap(text, start);
        if start == self.covered && start < end && end <= len && text.is_char_boundary(end) {
            self.record(text, kind, end);
            return Recorded::Token;
        }
        let stop = boundary_from(text, if end < len { end } else { len });
        if stop <= self.covered {
            return Recorded::Nothing;
        }
        let error = self.error;
        self.record(text, error, stop);
        Recorded::Error
    }

    /// The lexemes, the rest of the text a trivia lexeme: they tile it.
    pub(crate) fn finish(self, text: &str) -> (r: Vec<Lexeme>)
        requires
            self.wf(text.spec_bytes()),
        ensures
            tiled(r@, text.spec_bytes()),
    {
        let mut t = self;
        let len = text_len(text);
        proof {
            encode_utf8_valid_utf8(text@);
            is_char_boundary_start_end_of_seq(text.spec_bytes());
        }
        if t.covered < len {
            let blank = t.blank;
            t.record(text, blank, len);
        }
        proof {
            assert(t.lexemes@.map_values(|l: Lexeme| lexeme_span(l)) =~= t.spans@);
        }
        t.lexemes
    }
}

/// The parser's input: `text` and the lexemes `tiling` recorded, the rest of
/// the text a trivia lexeme. `Input::new`'s `tiled` is proved here.
pub(crate) fn input(text: &str, tiling: Tiling, grammar: Grammar) -> Input<'_>
    requires
        tiling.wf(text.spec_bytes()),
{
    let lexemes = tiling.finish(text);
    Input::new(text, lexemes, grammar)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{Recorded, Tiling, input};
    use crate::parser::GRAMMAR;
    use crate::syntax::SyntaxKind as K;

    /// The spans `text`'s tiling ends with, and their kinds.
    fn finished(text: &str, tiling: Tiling) -> Vec<(K, usize, usize)> {
        tiling
            .finish(text)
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

    fn tiling() -> Tiling {
        Tiling::new(K::Whitespace.raw(), K::Error.raw())
    }

    #[test]
    fn tokens_and_the_blanks_between_them_tile_the_text() {
        let text = "a  bc d";
        let mut t = tiling();
        assert_eq!(t.token(text, K::Word.raw(), 0, 1), Recorded::Token);
        assert_eq!(t.token(text, K::Word.raw(), 3, 5), Recorded::Token);
        assert_eq!(t.covered(), 5);
        assert_eq!(
            finished(text, t),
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
        let mut t = tiling();
        assert_eq!(t.token(text, K::Word.raw(), 0, 3), Recorded::Token);
        assert_eq!(t.token(text, K::Word.raw(), 1, 5), Recorded::Error);
        assert_eq!(t.token(text, K::Word.raw(), 2, 4), Recorded::Nothing);
        assert_eq!(t.token(text, K::Word.raw(), 5, 9), Recorded::Error);
        assert_eq!(
            finished(text, t),
            vec![(K::Word, 0, 3), (K::Error, 3, 5), (K::Error, 5, 6)]
        );
    }

    /// An end inside a character is moved to the character's end; a start
    /// inside one is no gap.
    #[test]
    fn ends_stay_on_char_boundaries() {
        let text = "é ü";
        let mut t = tiling();
        assert_eq!(t.token(text, K::Word.raw(), 0, 1), Recorded::Error);
        assert_eq!(t.covered(), 2);
        assert_eq!(t.token(text, K::Word.raw(), 4, 5), Recorded::Error);
        assert_eq!(finished(text, t), vec![(K::Error, 0, 2), (K::Error, 2, 5)]);
    }

    #[test]
    fn an_empty_text_has_no_lexeme() {
        assert!(finished("", tiling()).is_empty());
        let _ = input("", tiling(), GRAMMAR);
    }
}
