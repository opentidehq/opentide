//! The parser's input (leql-1.0, L1): the lexer's lexemes pass through
//! `opentide_parse::tile`, so `Input::new`'s precondition, that they tile the source, is
//! proved here. A lexer that did not tile would give the source back as one error token, and
//! the tests hold it to the first.

use opentide_parse::{Grammar, Input, Lexeme, tile};
use vstd::prelude::*;

/// The input of `source`, cut into `lexemes`.
#[verus_verify]
pub(crate) fn input(
    source: &str,
    lexemes: Vec<Lexeme>,
    error: rowan::SyntaxKind,
    grammar: Grammar,
) -> Input<'_> {
    Input::new(source, tile(source, lexemes, error), grammar)
}
