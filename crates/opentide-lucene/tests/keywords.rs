//! The lexer and the analysis against the `KEYWORDS` table (`opentide_highlight::keywords`):
//! each token of the table is a fixed token of the lexer and is highlighted with its capture
//! where the grammar reads it, and the lexer cuts no other fixed token, and the analysis
//! highlights no other keyword, operator or bracket, but the ones a position decides.
//!
//! `AND`, `OR` and `NOT` are the TextMate grammar's `tm_extras:logical` rule, as Datadog's are.
//! `&&`, `||`, `!`, `+` and `-` are operators only by position (after a clause, before a
//! clause and glued to it) and terms elsewhere, and `*` is an operator only alone: the analysis
//! colours them from the tree, and the table does not list them.

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]

use opentide_core::LanguageId;
use opentide_highlight::keywords;
use opentide_lucene::debug_lex;

/// The lexeme kinds whose text is the user's (a term, a value, a pattern), not a fixed token.
const OPEN: [&str; 10] = [
    "Whitespace",
    "Term",
    "WildcardTerm",
    "Phrase",
    "Regexp",
    "RangeTerm",
    "Boost",
    "Fuzzy",
    "BareOperator",
    "ErrorToken",
];

/// The fixed tokens the table leaves out, with the capture the analysis gives them where the
/// tree makes them operators: by the logical rule (`AND`, `OR`, `NOT`) or by position.
const BY_POSITION: [(&str, &str); 9] = [
    ("AND", "keyword"),
    ("OR", "keyword"),
    ("NOT", "keyword"),
    ("&&", "keyword"),
    ("||", "keyword"),
    ("!", "keyword"),
    ("+", "operator"),
    ("-", "operator"),
    ("*", "operator"),
];

/// Queries that hold every fixed token of the lexer where the grammar reads it.
const SAMPLES: [&str; 5] = [
    "a:[1 TO 5] AND b:{x TO *}",
    "(a OR b) && NOT c || !d",
    "+a:(x y) -b:\"p q\"~2 c:/r[eg]x/ d:e*^2 f:g~1",
    "*:* AND a:* AND NOT b:[* TO 10}",
    "process.name:(\"cmd.exe\" OR power*) AND source.port:[1024 TO *]",
];

/// A query in which `token` stands where the grammar reads it.
fn sample(token: &str) -> &'static str {
    match token {
        "TO" | "[" | "]" | "{" | "}" | ":" => "a:[1 TO 5] b:{1 TO 5}",
        "(" | ")" => "(a OR b)",
        other => panic!("no sample for the table token `{other}`"),
    }
}

/// `(text, capture)` of each highlight token of `source`.
fn captures(source: &str) -> Vec<(String, String)> {
    opentide_lucene::analyze(source)
        .tokens
        .into_iter()
        .map(|t| (source[t.span.start..t.span.end].to_owned(), t.capture))
        .collect()
}

#[test]
fn every_table_token_is_a_fixed_token_of_the_lexer() {
    let table = keywords(LanguageId::Lucene).expect("lucene has a KEYWORDS table");
    for (token, _) in table {
        let source = sample(token);
        let lexemes = debug_lex(source);
        assert!(
            lexemes
                .iter()
                .any(|(kind, range)| &source[range.clone()] == *token
                    && !OPEN.contains(&kind.as_str())),
            "`{token}` is not a fixed token of `{source}`: {lexemes:?}"
        );
    }
}

#[test]
fn every_table_token_is_highlighted_with_its_capture() {
    let table = keywords(LanguageId::Lucene).expect("lucene has a KEYWORDS table");
    for (token, capture) in table {
        let source = sample(token);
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

#[test]
fn the_lexer_cuts_no_fixed_token_the_table_lacks() {
    let table = keywords(LanguageId::Lucene).expect("lucene has a KEYWORDS table");
    let mut by_position = std::collections::BTreeSet::new();
    for source in SAMPLES {
        for (kind, range) in debug_lex(source) {
            let text = &source[range];
            if OPEN.contains(&kind.as_str()) {
                continue;
            }
            assert_ne!(kind, "ErrorToken", "`{text}` in `{source}`");
            let listed = table.iter().any(|(token, _)| *token == text);
            let positional = BY_POSITION.iter().any(|(token, _)| *token == text);
            assert!(
                listed || positional,
                "`{text}` ({kind}) in `{source}` is not in the table"
            );
            assert!(
                !(listed && positional),
                "`{text}` is in the table and decided by position"
            );
            if positional {
                by_position.insert(text.to_owned());
            }
        }
    }
    // Every positional token is one the lexer cuts: the list holds nothing stale.
    assert_eq!(by_position.len(), BY_POSITION.len(), "{by_position:?}");
}

#[test]
fn only_table_tokens_and_positional_ones_are_keywords_operators_or_brackets() {
    let table = keywords(LanguageId::Lucene).expect("lucene has a KEYWORDS table");
    let mut seen = 0;
    for source in SAMPLES {
        for (text, capture) in captures(source) {
            if !(capture == "keyword"
                || capture == "operator"
                || capture.starts_with("punctuation"))
            {
                continue;
            }
            seen += 1;
            let listed = table.iter().any(|(k, c)| *k == text && c.name() == capture);
            let positional = BY_POSITION.iter().any(|(k, c)| *k == text && *c == capture);
            assert!(
                listed || positional,
                "`{text}` ({capture}) in `{source}` is neither in the table nor positional"
            );
        }
    }
    assert!(seen > 30, "{seen} fixed tokens highlighted");
}
