//! The parsing toolkit of opentide's pure-Rust parsers (ADR 0012), on the
//! rust-analyzer pattern: a [logos] lexer feeds a token [`Input`] (trivia
//! kept for the tree, skipped for lookahead); hand-written grammar functions
//! drive a [`Parser`] that records [`Event`]s through [`Marker`]s; [`build`]
//! turns the events into a lossless [`rowan`] green tree and a list of
//! [`SyntaxError`]s, each with the set of kinds the parser expected there.
//!
//! The toolkit knows no language: kinds are [`rowan::SyntaxKind`] (a `u16`),
//! and a language names the few it needs in a [`Grammar`]. Four guards keep
//! every input finite: the nesting limit ([`Parser::enter`]), the fuel that
//! stops a loop that never consumes ([`ErrorKind::Stalled`]), a replay that
//! never recurses ([`build`]), and the tree depth limit
//! ([`MAX_TREE_DEPTH`]) that keeps dropping a tree off the end of the stack.
//!
//! ```
//! use opentide_parse::{Grammar, Input, Lexeme, Parser, build, token_set};
//! use rowan::{SyntaxKind, TextRange, TextSize};
//!
//! // A toy language: `WORD (PLUS WORD)*`.
//! const WS: SyntaxKind = SyntaxKind(0);
//! const WORD: SyntaxKind = SyntaxKind(1);
//! const PLUS: SyntaxKind = SyntaxKind(2);
//! const EOF: SyntaxKind = SyntaxKind(3);
//! const ERROR: SyntaxKind = SyntaxKind(4);
//! const ROOT: SyntaxKind = SyntaxKind(5);
//! const SUM: SyntaxKind = SyntaxKind(6);
//! let grammar = Grammar { eof: EOF, error: ERROR, trivia: token_set![WS], max_depth: 64 };
//!
//! let source = "a + b";
//! let at = |s: u32, e: u32| TextRange::new(TextSize::from(s), TextSize::from(e));
//! let lexemes = vec![
//!     Lexeme { kind: WORD, range: at(0, 1) },
//!     Lexeme { kind: WS, range: at(1, 2) },
//!     Lexeme { kind: PLUS, range: at(2, 3) },
//!     Lexeme { kind: WS, range: at(3, 4) },
//!     Lexeme { kind: WORD, range: at(4, 5) },
//! ];
//! let input = Input::new(source, lexemes, grammar);
//! let mut p = Parser::new(&input);
//! let root = p.start();
//! let lhs = p.start();
//! p.expect(WORD, "missing a word");
//! let sum = lhs.complete(&mut p, SUM).precede(&mut p);
//! while p.eat(PLUS) {
//!     p.expect(WORD, "missing a word");
//! }
//! sum.complete(&mut p, SUM);
//! root.complete(&mut p, ROOT);
//! let parse = build(&input, p.finish());
//! assert!(parse.errors.is_empty());
//! assert_eq!(parse.green.to_string(), source);
//! ```

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

pub mod ast;
pub mod conformance;

mod comment;
mod debug;
mod fuel;
mod green;
mod input;
mod kinds;
mod memo;
mod parser;
mod quote;
mod record;
mod tile;
mod token_set;
#[cfg(verus_keep_ghost)]
mod toy;
mod tree;
pub mod walk;

pub use comment::{Closes, nested_comment_end};
#[cfg(verus_keep_ghost)]
pub use comment::{end_of, slash_star, star_slash, stars_left};
pub use debug::{debug_error_kinds, debug_errors, debug_kinds, debug_tree, describe_expected};
pub use input::{
    Grammar, Input, Lexeme, StrToken, TokenStream, lex, lex_bom, lex_tokens, lexeme_bounds,
    lexeme_copy, push_lexeme, set_kind,
};
#[cfg(verus_keep_ghost)]
pub use input::{
    Tok, eof_of, kind_in, lemma_tiled_rekinded, lemma_tiles_push, lemma_tokens_in, lexeme_kind,
    lexeme_span, max_depth_of, meets, range_in, stream_at, stream_text, text_in, tiled, tiles,
    token_in, tokens_in, tokens_of, touching, unread,
};
pub use memo::{LastParse, MEMO_MAX};
pub use parser::{CompletedMarker, ErrorKind, Event, Marker, Parser, TREE_BUDGET};
#[cfg(verus_keep_ghost)]
pub use parser::{
    Cursor, group_follows, lemma_at, lemma_follows_trans, lemma_limited_follows,
    lemma_limited_push, limited,
};
pub use quote::{ByteSet, Escape, QuoteRule, Skip, quote_end, quoted_body};
// The verified twin `#[verus_spec]` writes for a function with ghost parameters: a caller in
// another crate names it through `proof_with!` in a proof run alone.
#[cfg(verus_keep_ghost)]
pub use quote::_VERUS_VERIFIED_quoted_body;
#[cfg(verus_keep_ghost)]
pub use quote::{
    bit, closed, closes_at, end_or, fails, lemma_closes_from, lemma_fails_from, lemma_quoted, opt,
    quoted_ref, reach, res, resume_at, scan_end,
};
#[cfg(verus_keep_ghost)]
pub use record::{error_of, errors_in, replayable};
pub use tile::tile;
pub use token_set::{TokenKind, TokenSet};
pub use tree::{MAX_TREE_DEPTH, Parse, SyntaxError, build, repairs};
#[cfg(verus_keep_ghost)]
pub use tree::{error_kind, kinds_of, source_text};
pub use walk::{Ancestors, walk_once};

pub use logos;
pub use rowan;
/// For the macros of `kinds`: the attributes their proofs carry.
#[doc(hidden)]
pub use vstd;

#[cfg(test)]
pub(crate) mod tests {
    /// A rowan language whose kinds are the raw kinds, for unit tests.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub(crate) enum Raw {}

    impl rowan::Language for Raw {
        type Kind = rowan::SyntaxKind;
        fn kind_from_raw(raw: rowan::SyntaxKind) -> rowan::SyntaxKind {
            raw
        }
        fn kind_to_raw(kind: rowan::SyntaxKind) -> rowan::SyntaxKind {
            kind
        }
    }
}
