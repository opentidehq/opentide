//! The lexer against the `KEYWORDS` table (`opentide_highlight::keywords`), the input of the
//! generated TextMate grammars: the table names every reserved word, each token of the table is
//! a token of the lexer, the lexer cuts no other fixed token (an operator, a bracket, a
//! delimiter) the table lacks, and the tree's highlight colours each table token with the
//! table's capture where the corpus writes it.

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
use opentide_yaral::{lexer, syntax};
use std::path::Path;
use syntax::SyntaxKind as K;

/// The kind and text of every lexeme of `source`.
fn lexemes(source: &str) -> Vec<(K, &str)> {
    lexer::lex(source)
        .iter()
        .map(|l| {
            let range = std::ops::Range::<usize>::from(l.range);
            (K::from_raw(l.kind), &source[range])
        })
        .collect()
}

/// The valid files of the small corpus (`crates/testdata/corpus/yaral`), each with its text.
fn valid_corpus() -> Vec<(String, String)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/corpus/yaral");
    let mut out: Vec<(String, String)> = std::fs::read_dir(&dir)
        .expect("the YARA-L corpus")
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| path.to_string_lossy().ends_with("__valid.yaral"))
        .map(|path| {
            let source = std::fs::read_to_string(&path).expect("a corpus file");
            (path.display().to_string(), source)
        })
        .collect();
    out.sort();
    out
}

/// Valid rules with the table tokens the small corpus does not write.
const SAMPLES: &[&str] = &[
    "rule r {\n  events:\n    $e.a < 1\n    $e.b <= 2\n    $e.c = 3 - 1 % 2\n    $e.d = $h\n  match:\n    $h over 5m before $e\n  condition:\n    $e\n}\n",
    "rule r {\n  events:\n    $e.d = $h\n  match:\n    $h by every 1h\n  condition:\n    $e\n}\n",
    "rule r {\n  events:\n    $e.d = $h\n  match:\n    $h by first 1h\n  condition:\n    $e\n}\n",
];

/// The table of `opentide-highlight` names every token the lexer reads as a
/// keyword or punctuation, so the generated grammars colour what the parser
/// will.
#[test]
fn the_keywords_table_names_every_reserved_word() {
    let table = opentide_highlight::keywords(opentide_core::LanguageId::Yaral).unwrap();
    let tokens: Vec<&str> = table.iter().map(|(token, _)| *token).collect();
    for (word, kind) in syntax::KEYWORDS.iter().chain(syntax::CONTEXTUAL) {
        // `true`, `false` and the window bounds are literals and constants, not keywords.
        let literal = matches!(
            kind,
            K::TRUE_KW | K::FALSE_KW | K::WINDOW_START_KW | K::WINDOW_END_KW
        );
        assert_eq!(tokens.contains(word), !literal, "{word}");
    }
}

#[test]
fn every_table_token_is_a_token_of_the_lexer() {
    let table = keywords(LanguageId::Yaral).expect("yaral has a KEYWORDS table");
    for (token, _) in table {
        let source = format!("x {token} y");
        assert!(
            lexemes(&source).iter().any(|(_, text)| text == token),
            "`{token}` is not a lexeme of `{source}`: {:?}",
            lexemes(&source)
        );
    }
}

#[test]
fn the_lexer_cuts_no_fixed_token_the_table_lacks() {
    let table = keywords(LanguageId::Yaral).expect("yaral has a KEYWORDS table");
    // Every fixed token of the lexer, the path's dot and index bracket included.
    let source = "a = != < <= > >= + - * / % ! ( ) [ ] { } , : . $e.f[0] %t.c";
    for (kind, text) in lexemes(source) {
        // The classes of tokens and the trivia; a reserved word is the test above's.
        let class = matches!(
            kind,
            K::WHITESPACE
                | K::COMMENT
                | K::IDENT
                | K::FIELD_NAME
                | K::VAR_TOKEN
                | K::COUNT_TOKEN
                | K::REF_LIST_TOKEN
                | K::INTEGER
                | K::ERROR_TOKEN
        );
        assert!(
            class || kind.is_keyword() || table.iter().any(|(token, _)| *token == text),
            "`{text}` ({kind:?}) is not in the table"
        );
        assert_ne!(kind, K::ERROR_TOKEN, "`{text}` in `{source}`");
    }
}

/// The tree's highlight and the TextMate grammars the table generates agree: each table
/// token is coloured with the table's capture somewhere in the valid corpus, and each keyword,
/// operator or punctuation the highlight colours there is a table token with that capture.
#[test]
fn the_highlight_colours_table_tokens_with_the_table_capture() {
    let table = keywords(LanguageId::Yaral).expect("yaral has a KEYWORDS table");
    let mut corpus = valid_corpus();
    assert!(corpus.len() > 30, "{} valid files", corpus.len());
    for (i, sample) in SAMPLES.iter().enumerate() {
        assert!(
            !opentide_yaral::debug_parse(sample).contains("errors:"),
            "{sample}"
        );
        corpus.push((format!("SAMPLES[{i}]"), (*sample).to_owned()));
    }
    let mut seen: Vec<(String, String)> = Vec::new();
    for (name, source) in &corpus {
        let names: Vec<usize> = lexer::lex(source)
            .iter()
            .filter(|l| K::from_raw(l.kind) == K::IDENT)
            .map(|l| usize::from(l.range.start()))
            .collect();
        for token in opentide_yaral::highlight(source) {
            let text = source[token.span.start..token.span.end].to_ascii_lowercase();
            let fixed = ["keyword", "operator"].contains(&token.capture.as_str())
                || token.capture.starts_with("punctuation");
            // A name the tree colours as a keyword by its place (the unit of `by day`) is no
            // fixed token: the TextMate grammar cannot know it.
            let a_name = names.contains(&token.span.start);
            if fixed && !a_name {
                assert!(
                    table
                        .iter()
                        .any(|(t, c)| *t == text && c.name() == token.capture),
                    "{name}: `{text}` ({}) is not in the table",
                    token.capture
                );
            }
            seen.push((text, token.capture));
        }
    }
    let missing: Vec<String> = table
        .iter()
        .filter(|(token, capture)| {
            !seen
                .iter()
                .any(|(text, c)| text == token && c == capture.name())
        })
        .map(|(token, capture)| format!("`{token}` ({})", capture.name()))
        .collect();
    assert!(
        missing.is_empty(),
        "coloured nowhere in the valid corpus and the samples: {missing:?}"
    );
}
