//! The lexer over every YARA-L file of the corpora: it tiles them, and a valid
//! one has no error token. The `KEYWORDS` table against the lexer is
//! `keywords.rs`'s.

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]

#[path = "../../testdata/corpus_files.rs"]
mod corpus_files;

use opentide_yaral::{lexer, syntax};
use std::path::PathBuf;
use syntax::SyntaxKind as K;

/// Every `.yaral` file under `crates/testdata`.
fn corpus() -> Vec<PathBuf> {
    corpus_files::corpus("yaral", 200)
}

fn text<'s>(source: &'s str, l: &opentide_parse::Lexeme) -> &'s str {
    &source[std::ops::Range::<usize>::from(l.range)]
}

#[test]
fn lexemes_tile_every_corpus_file_and_valid_ones_have_no_error_token() {
    let files = corpus();
    assert!(files.len() > 200, "found {} corpus files", files.len());
    for path in files {
        let source = std::fs::read_to_string(&path).unwrap_or_default();
        let lexemes = lexer::lex(&source);
        let joined: String = lexemes.iter().map(|l| text(&source, l)).collect();
        assert_eq!(joined, source, "{} is not tiled", path.display());
        let name = path.to_string_lossy();
        let broken = name.contains("__invalid") || name.contains(".broken.");
        let errors = lexemes
            .iter()
            .filter(|l| l.kind == K::ERROR_TOKEN.raw())
            .count();
        assert!(broken || errors == 0, "{name}: {errors} error tokens");
    }
}
