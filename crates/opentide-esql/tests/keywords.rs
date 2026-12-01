//! The lexer and the analysis against the `KEYWORDS` table (`opentide_highlight::keywords`): each
//! word of the table is a keyword kind of the grammar and each symbol a token of the lexer, the
//! lexer cuts no fixed token the table lacks, and every keyword, operator and bracket the
//! analysis highlights is a row of the table with that capture. The generated TextMate grammar
//! and the engine's highlight then colour the same tokens.
//!
//! ES|QL's keywords are contextual: the lexer reads every word as `WORD` and the parser re-kinds
//! the ones its grammar expects (`SyntaxKind::from_keyword`), so a word of the table is held to
//! the keyword kinds, not to a lexeme kind.

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]

use opentide_esql::{lexer, syntax};

use opentide_core::LanguageId;
use opentide_highlight::keywords;
use rowan::Language as _;
use syntax::{Lang, SyntaxKind as K};

/// The keyword kinds the table leaves out: literals, highlighted by the node they make
/// (`null`, `boolean`) rather than by the table.
const LITERALS: [&str; 3] = ["null", "true", "false"];

/// Queries that hold every symbol of the table where the grammar reads it.
const SAMPLES: [&str; 6] = [
    "row a = 1 | eval b = a == 1, c = a != 2, d = a < 3, e = a <= 4, f = a > 5, g = a >= 6",
    "row a = 1 | eval b = (a + 1) - 2 * 3 / 4 % 5, c = a::long, d = [1, 2], e = x.y",
    "from logs-* | where match(message, \"q\", {\"fuzziness\": 1}) and title : \"x\"",
    "set a = 1; from logs-* metadata _id | stats c = count(*) by host.name | sort c desc",
    "from i | keep a, b* | drop c | rename d as e | limit 10",
    "from i | where a not in (1, 2) and b is not null or c like \"x*\" | eval d = true",
];

/// The kind and text of every lexeme of `source`.
fn lexemes(source: &str) -> Vec<(K, &str)> {
    lexer::lex(source)
        .iter()
        .map(|l| {
            let range = std::ops::Range::<usize>::from(l.range);
            (Lang::kind_from_raw(l.kind), &source[range])
        })
        .collect()
}

/// Whether `token` is a word (a keyword the parser re-kinds), not a symbol.
fn is_word(token: &str) -> bool {
    token.chars().all(|c| c.is_ascii_alphabetic() || c == '_')
}

/// Every keyword kind of the grammar, with its text. The keywords are the first kinds.
fn keyword_kinds() -> Vec<(K, &'static str)> {
    (0u16..)
        .map(|raw| Lang::kind_from_raw(rowan::SyntaxKind(raw)))
        .map_while(|kind| kind.keyword_text().map(|text| (kind, text)))
        .collect()
}

#[test]
fn every_word_of_the_table_is_a_keyword_of_the_grammar() {
    let table = keywords(LanguageId::Esql).expect("esql has a KEYWORDS table");
    let words: Vec<&str> = table
        .iter()
        .map(|(token, _)| *token)
        .filter(|t| is_word(t))
        .collect();
    assert!(words.len() > 60, "{} words", words.len());
    for word in words {
        let kind = K::from_keyword(word);
        assert!(kind.is_some(), "`{word}` is not a keyword of the grammar");
        assert_eq!(kind.and_then(K::keyword_text), Some(word));
        // Any case: ES|QL's keywords are case-insensitive.
        assert_eq!(K::from_keyword(&word.to_ascii_uppercase()), kind);
    }
}

#[test]
fn every_keyword_of_the_grammar_is_in_the_table_or_a_literal() {
    let table = keywords(LanguageId::Esql).expect("esql has a KEYWORDS table");
    let kinds = keyword_kinds();
    assert!(kinds.len() > 60, "{} keyword kinds", kinds.len());
    for (kind, text) in kinds {
        let listed = table.iter().any(|(token, _)| *token == text);
        assert!(
            listed || LITERALS.contains(&text),
            "the keyword `{text}` ({kind:?}) is not in the table"
        );
        assert!(
            !(listed && LITERALS.contains(&text)),
            "the literal `{text}` is in the table: its node gives its capture"
        );
    }
}

#[test]
fn every_symbol_of_the_table_is_a_token_of_the_lexer() {
    let table = keywords(LanguageId::Esql).expect("esql has a KEYWORDS table");
    for (token, _) in table.iter().filter(|(t, _)| !is_word(t)) {
        assert!(
            SAMPLES
                .iter()
                .any(|source| lexemes(source).iter().any(|(_, text)| text == token)),
            "`{token}` is not a lexeme of any sample"
        );
    }
}

#[test]
fn the_lexer_cuts_no_fixed_token_the_table_lacks() {
    let table = keywords(LanguageId::Esql).expect("esql has a KEYWORDS table");
    for source in SAMPLES {
        for (kind, text) in lexemes(source) {
            let open = matches!(
                kind,
                K::WHITESPACE
                    | K::COMMENT
                    | K::WORD
                    | K::SOURCE_TEXT
                    | K::POLICY_PART
                    | K::PROMQL_WORD
                    | K::UNKNOWN_WORD
                    | K::COMMAND_WORD
                    | K::IDENT
                    | K::ID_PATTERN_TEXT
                    | K::QUOTED_IDENT
                    | K::PARAM
                    | K::NUMBER_LIT
                    | K::STRING_LIT
            );
            assert_ne!(kind, K::ERROR_TOKEN, "`{text}` in `{source}` is an error");
            assert!(
                open || table.iter().any(|(token, _)| *token == text),
                "`{text}` ({kind:?}) in `{source}` is not in the table"
            );
        }
    }
}

/// The analysis highlights a keyword, an operator, a bracket or a delimiter only where the
/// table lists it with that capture, in any case. (An option's name, `append_separator`, is
/// a keyword by its node and not a row: the samples hold none.)
#[test]
fn every_keyword_and_symbol_highlighted_is_a_row_of_the_table() {
    let table = keywords(LanguageId::Esql).expect("esql has a KEYWORDS table");
    let mut seen = 0;
    for source in SAMPLES {
        for token in opentide_esql::analyze(source).tokens {
            let text = source[token.span.start..token.span.end].to_ascii_lowercase();
            let capture = token.capture.as_str();
            let fixed =
                capture == "keyword" || capture == "operator" || capture.starts_with("punctuation");
            if !fixed {
                continue;
            }
            seen += 1;
            assert!(
                table.iter().any(|(t, c)| *t == text && c.name() == capture),
                "`{text}` ({capture}) in `{source}` is not a row of the table"
            );
        }
    }
    assert!(seen > 60, "{seen} fixed tokens highlighted");
}
