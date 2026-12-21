//! A hand-written lexer's lexemes, made to tile their source (#4120).
//!
//! A logos lexer gets its tiling from [`lex_tokens`](crate::lex_tokens): every byte ends up in
//! one lexeme whatever the lexer returns. A lexer that is cut by hand (YAML's, whose tokens
//! depend on where they stand) pushes its lexemes itself, so nothing but its own scans says they
//! tile. [`tile`] is the proved gate between such a lexer and [`Input::new`](crate::Input::new):
//! it checks the lexemes against `tiled` and, if they tile, returns them untouched; if they do
//! not (a lexer bug), it returns the source as one error lexeme, so the tree is still lossless
//! and the parser still sees every byte. Proved, for every source and every lexemes:
//!
//! - the result tiles the source (`tiled`);
//! - the lexemes that tile come back unchanged (`tiled(raw) ==> r == raw`), so the gate
//!   rejects nothing a lexer got right;
//! - and the lexemes that do not tile are replaced by at most one lexeme.
//!
//! The scans behind the lexemes stay what they were: held by the corpus and the tests, which
//! run the lexer with and without the gate (`tile`'s result is the lexer's own).

use crate::input::{Lexeme, lexeme_bounds, push_lexeme};
#[cfg(verus_keep_ghost)]
use crate::input::{lemma_tiles_ordered, lemma_tiles_push, lexeme_span, tiled, tiles};
use rowan::SyntaxKind;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_start_end_of_seq};

verus! {

/// The spans of `lexemes`, in order.
pub open spec fn spans_of(lexemes: Seq<Lexeme>) -> Seq<(int, int)> {
    lexemes.map_values(|l: Lexeme| lexeme_span(l))
}

/// A lexeme from `pos` that `tiles` would refuse after the lexemes before it, which tile up to
/// `pos`, leaves no tiling of the whole.
proof fn lemma_refused(spans: Seq<(int, int)>, b: Seq<u8>, k: int, pos: int)
    requires
        0 <= k < spans.len(),
        tiles(spans.take(k), b, pos),
        !(spans[k].0 == pos && spans[k].0 < spans[k].1 && spans[k].1 <= b.len() && is_char_boundary(
            b,
            spans[k].1,
        )),
    ensures
        !tiles(spans, b, b.len() as int),
{
    if tiles(spans, b, b.len() as int) {
        lemma_tiles_ordered(spans, b, b.len() as int);
        if k > 0 {
            assert(spans.take(k).last() == spans[k - 1]);
            assert(spans[k - 1].1 == spans[k].0);
        }
        if k < spans.len() - 1 {
            assert(spans[k].1 <= spans[spans.len() - 1].0);
            assert(spans[spans.len() - 1].0 < spans[spans.len() - 1].1);
        }
    }
}

} // verus!

/// `source` as one lexeme of the kind `error`: the tiling that needs nothing of a lexer.
#[expect(
    clippy::needless_as_bytes,
    reason = "Verus bounds a slice's length, not a str's"
)]
#[verus_spec(r =>
    ensures
        tiled(r@, source.spec_bytes()),
        r@.len() <= 1,
)]
fn whole(source: &str, error: SyntaxKind) -> Vec<Lexeme> {
    let n = source.as_bytes().len();
    let mut out = Vec::new();
    proof! {
        encode_utf8_valid_utf8(source@);
        is_char_boundary_start_end_of_seq(source.spec_bytes());
        assert(spans_of(Seq::<Lexeme>::empty()) =~= Seq::empty());
    }
    if n > 0 {
        push_lexeme(&mut out, error, 0, n);
        proof! {
            lemma_tiles_push(Seq::empty(), source.spec_bytes(), 0, n as int);
            assert(spans_of(out@) =~= Seq::empty().push((0int, n as int)));
        }
    }
    out
}

/// `raw` if its lexemes tile `source`, else `source` as one lexeme of the kind `error`: the
/// lexemes of a hand-written lexer, as [`Input::new`](crate::Input::new) takes them.
#[must_use]
#[expect(
    clippy::needless_as_bytes,
    reason = "Verus bounds a slice's length, not a str's"
)]
#[verus_spec(r =>
    ensures
        tiled(r@, source.spec_bytes()),
        tiled(raw@, source.spec_bytes()) ==> r@ == raw@,
        !tiled(raw@, source.spec_bytes()) ==> r@.len() <= 1,
)]
pub fn tile(source: &str, raw: Vec<Lexeme>, error: SyntaxKind) -> Vec<Lexeme> {
    let n = source.as_bytes().len();
    let mut pos = 0usize;
    let mut i = 0usize;
    proof_decl! {
        let ghost b = source.spec_bytes();
        let ghost spans = spans_of(raw@);
    }
    proof! {
        encode_utf8_valid_utf8(source@);
        is_char_boundary_start_end_of_seq(b);
        assert(spans =~= raw@.map_values(|l: Lexeme| lexeme_span(l)));
        assert(spans.len() == raw@.len());
        assert(spans.take(0) =~= Seq::<(int, int)>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b == source.spec_bytes(),
            n == b.len(),
            0 <= i <= raw@.len(),
            spans == spans_of(raw@),
            spans.len() == raw@.len(),
            pos <= n,
            tiles(spans.take(i as int), b, pos as int),
        decreases raw@.len() - i,
    ))]
    while i < raw.len() {
        let (start, end) = lexeme_bounds(&raw[i]);
        let boundary = source.is_char_boundary(end);
        proof! {
            encode_utf8_valid_utf8(source@);
            assert(spans[i as int] == lexeme_span(raw@[i as int]));
            assert(start as int == spans[i as int].0);
            assert(end as int == spans[i as int].1);
            assert(b == source.spec_bytes());
            assert(boundary == is_char_boundary(source.spec_bytes(), end as int));
            assert(boundary == is_char_boundary(b, end as int));
        }
        if start != pos || end <= start || end > n || !boundary {
            proof! {
                lemma_refused(spans, b, i as int, pos as int);
                assert(tiled(raw@, b) == tiles(spans, b, b.len() as int));
            }
            return whole(source, error);
        }
        proof! {
            assert(spans.take(i as int + 1) =~= spans.take(i as int).push(spans[i as int]));
            lemma_tiles_push(spans.take(i as int), b, pos as int, end as int);
        }
        pos = end;
        i += 1;
    }
    proof! { assert(spans.take(i as int) =~= spans); }
    if pos == n {
        raw
    } else {
        proof! {
            // The lexemes tile up to `pos`, short of the source: no tiling reaches its end.
            assert(!tiles(spans, b, b.len() as int));
            assert(tiled(raw@, b) == tiles(spans, b, b.len() as int));
        }
        whole(source, error)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rowan::{TextRange, TextSize};

    const WORD: SyntaxKind = SyntaxKind(1);
    const ERROR: SyntaxKind = SyntaxKind(9);

    fn at(kind: SyntaxKind, start: u32, end: u32) -> Lexeme {
        Lexeme {
            kind,
            range: TextRange::new(TextSize::from(start), TextSize::from(end)),
        }
    }

    fn spans(lexemes: &[Lexeme]) -> Vec<(u32, u32)> {
        lexemes
            .iter()
            .map(|l| (l.range.start().into(), l.range.end().into()))
            .collect()
    }

    #[test]
    fn lexemes_that_tile_come_back_unchanged() {
        let source = "aé b";
        let raw = vec![at(WORD, 0, 3), at(SyntaxKind(2), 3, 4), at(WORD, 4, 5)];
        assert_eq!(tile(source, raw.clone(), ERROR), raw);
        assert_eq!(tile("", Vec::new(), ERROR), Vec::new());
    }

    #[test]
    fn lexemes_that_do_not_tile_become_the_source_as_one_error() {
        let source = "aé b";
        let whole = vec![at(ERROR, 0, 5)];
        let bad: [Vec<Lexeme>; 7] = [
            // A gap at the start, in the middle, and at the end.
            vec![at(WORD, 1, 5)],
            vec![at(WORD, 0, 2), at(WORD, 3, 5)],
            vec![at(WORD, 0, 3)],
            // An overlap, an empty lexeme, and none at all.
            vec![at(WORD, 0, 3), at(WORD, 2, 5)],
            vec![at(WORD, 0, 0), at(WORD, 0, 5)],
            Vec::new(),
            // One that ends inside `é`, and one past the end.
            vec![at(WORD, 0, 2), at(WORD, 2, 5)],
        ];
        for raw in bad {
            assert_eq!(tile(source, raw.clone(), ERROR), whole, "{:?}", spans(&raw));
        }
        assert_eq!(tile(source, vec![at(WORD, 0, 6)], ERROR), whole);
    }
}
