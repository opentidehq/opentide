//! YARA-X's tokens against the `KEYWORDS` table (`opentide_highlight::keywords`), the input of
//! the generated TextMate grammar. YARA's lexer is `yara-x-parser`'s (ADR 0012 §7.3): each
//! token of the table is one token of YARA-X's tree and the highlight colours it with the
//! table's capture, and every keyword, operator or punctuation the highlight colours is a token
//! of the table or one the table leaves out by design (`keywords/yara.rs`: the words only a
//! position makes a keyword, and the division operator `\`).The literals and constants
//! (`true`, `filesize`) are coloured as such, not as keywords.

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_core::LanguageId;
use opentide_highlight::keywords;
use std::path::Path;
use yara_x_parser::cst::{CST, Event, SyntaxKind};

/// The fixed tokens YARA-X colours as keywords or operators that the table leaves out, as `highlights.scm` did: the
/// generated grammar is byte for byte what it was (`keywords/yara.rs`).
const LEFT_OUT: &[&str] = &[
    "all", "any", "ascii", "fullword", "global", "none", "nocase", "private", "them", "wide",
    "with", "\\",
];

/// `(text, capture)` of each highlight token of `source`.
fn captures(source: &str) -> Vec<(String, String)> {
    opentide_yara::highlight(source)
        .into_iter()
        .map(|t| (source[t.span.start..t.span.end].to_owned(), t.capture))
        .collect()
}

/// The kind and text of each token of YARA-X's tree of `source`, trivia left out.
fn tokens(source: &str) -> Vec<(SyntaxKind, String)> {
    CST::from(source)
        .iter()
        .filter_map(|event| match event {
            Event::Token { kind, span } => Some((kind, source[span.range()].to_owned())),
            _ => None,
        })
        .filter(|(kind, _)| {
            !matches!(
                kind,
                SyntaxKind::WHITESPACE | SyntaxKind::NEWLINE | SyntaxKind::COMMENT
            )
        })
        .collect()
}

/// The valid files of the small corpus (`crates/testdata/corpus/yara`), each with its text.
fn valid_corpus() -> Vec<(String, String)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/corpus/yara");
    let mut out: Vec<(String, String)> = std::fs::read_dir(&dir)
        .expect("the YARA corpus")
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| path.to_string_lossy().ends_with("__valid.yar"))
        .map(|path| {
            let source = std::fs::read_to_string(&path).expect("a corpus file");
            (path.display().to_string(), source)
        })
        .collect();
    out.sort();
    out
}

/// Each token of the table is one token of YARA-X's tree, and the highlight colours it with
/// the table's capture. `..` is two dots in the tree, coloured as one operator.
#[test]
fn every_table_token_is_a_yara_x_token_with_its_capture() {
    let table = keywords(LanguageId::Yara).expect("yara has a KEYWORDS table");
    assert!(table.len() > 40, "{} entries", table.len());
    for (token, capture) in table {
        let source = if *token == ".." { "(1..2)" } else { token };
        if *token != ".." {
            let found = tokens(source);
            assert!(
                matches!(found.as_slice(), [(_, text)] if text == token),
                "`{token}` is not one token: {found:?}"
            );
        }
        let found = captures(source);
        assert!(
            found
                .iter()
                .any(|(text, c)| text == token && c == capture.name()),
            "`{token}` in `{source}` is not a `{}` token: {found:?}",
            capture.name()
        );
    }
}

/// Over the valid corpus, every keyword, operator or punctuation the highlight colours is in
/// the table with that capture, or one [`LEFT_OUT`] names: the TextMate grammar and the tree's
/// highlight disagree nowhere else.
#[test]
fn only_table_tokens_are_keywords_operators_or_punctuation() {
    let table = keywords(LanguageId::Yara).expect("yara has a KEYWORDS table");
    let corpus = valid_corpus();
    assert!(corpus.len() > 40, "{} valid files", corpus.len());
    let mut left_out_seen: Vec<String> = Vec::new();
    for (name, source) in &corpus {
        for (text, capture) in captures(source) {
            let fixed = ["keyword", "operator"].contains(&capture.as_str())
                || capture.starts_with("punctuation");
            if !fixed {
                continue;
            }
            // A negated hex byte's `~` is the table's; YARA-X cuts `~00` as one token.
            let in_table = table.iter().any(|(t, c)| *t == text && c.name() == capture);
            if !in_table {
                assert!(
                    LEFT_OUT.contains(&text.as_str()),
                    "{name}: `{text}` ({capture}) is neither in the table nor left out"
                );
                left_out_seen.push(text);
            }
        }
    }
    // The list stays a list of what YARA-X colours: a word it no longer cuts leaves it.
    assert!(!left_out_seen.is_empty());
}

/// Each token [`LEFT_OUT`] names is one the highlight colours as a keyword or an operator,
/// and the table does not hold it.
#[test]
fn the_left_out_tokens_are_yara_x_tokens_the_table_lacks() {
    let table = keywords(LanguageId::Yara).expect("yara has a KEYWORDS table");
    for token in LEFT_OUT {
        assert!(
            !table.iter().any(|(t, _)| t == token),
            "`{token}` is in the table"
        );
        let source = match *token {
            "\\" => "rule r { condition: 4 \\ 2 == 2 }",
            word => word,
        };
        let found = captures(source);
        assert!(
            found
                .iter()
                .any(|(text, c)| text == token && (c == "keyword" || c == "operator")),
            "`{token}` in `{source}`: {found:?}"
        );
    }
}
