//! The engine's highlight captures against the `KEYWORDS` table
//! (`opentide_highlight::keywords`): each token of the table is highlighted with its capture
//! where the grammar reads it, and no keyword, operator, bracket or delimiter is highlighted
//! that the table (the TextMate grammar's input) does not list. The functions of the catalogue
//! are `function.builtin` too, and the TextMate grammar takes those names from
//! `function_names.rs`, so they are the one capture the table does not hold.

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_core::LanguageId;
use opentide_highlight::{HighlightSpec, keywords};
use opentide_s1ql::catalog::Catalog;

/// `(text, capture)` of each highlight token of `source`.
fn captures(source: &str) -> Vec<(String, String)> {
    let spec = HighlightSpec::shared().expect("the spec");
    opentide_s1ql::highlight(spec, source)
        .into_iter()
        .map(|t| (source[t.span.start..t.span.end].to_owned(), t.capture))
        .collect()
}

/// A query in which `token` stands where the grammar reads it.
fn sample(token: &str) -> &'static str {
    match token {
        "and" | "or" | "not" | "&&" | "||" => "a = 1 and b = 2 or c = 3 && d = 4 || not e = 5",
        "in" => "a in (1, 2)",
        "contains" | "matches" | "starts_with" | "ends_with" => {
            "a contains 'x' b matches 'y' c starts_with 'z' d ends_with 'w'"
        }
        "any" | "all" => "any(a, b) = 1 all(a, b) = 2",
        "=" | "==" | "!=" | "<" | "<=" | ">" | ">=" => {
            "a = 1 b == 2 c != 3 d < 4 e <= 5 f > 6 g >= 7"
        }
        "+" | "-" | "*" | "/" | "%" => "a + b - c * d / e % f > 1",
        "!" => "!(a = 1)",
        "?" | ":" => "a ? b : c",
        "(" | ")" | "," => "f(a, b) = 1",
        "[" | "]" => "a[*].b = 1",
        other => panic!("no sample for the table token `{other}`"),
    }
}

#[test]
fn every_table_token_is_highlighted_with_its_capture() {
    let table = keywords(LanguageId::S1ql).expect("s1ql has a KEYWORDS table");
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
fn only_table_tokens_are_keywords_operators_or_punctuation() {
    let table = keywords(LanguageId::S1ql).expect("s1ql has a KEYWORDS table");
    let catalog = Catalog::cached();
    for source in [
        "a = 1 and b != 2 or c >= 3 && d <= 4 || not e < 5 f > 6",
        "a contains:matchcase ('x', 'y') b matches 'z' c starts_with 'w' d ends_with 'v'",
        "a in:anycase ('x') b IN ('y') c Contains 'z'",
        "any(a, b) = 1 all(a, b) contains 'x' lower(a) = 'b' round(c) > 1 net_ipsubnet(d, 'e')",
        "a + b - c * d / e % f > 1 ? g : h",
        "!(a = 1) resources[*].name = 'x' * contains 'y' a = *",
        "a ContainsCIS 'x' b In ('y') c =:anycase 'z' d matches:anycase 'w'",
    ] {
        for (text, capture) in captures(source) {
            let listed = ["keyword", "operator", "function.builtin"].contains(&capture.as_str())
                || capture.starts_with("punctuation");
            if !listed {
                continue;
            }
            let in_table = table
                .iter()
                .any(|(k, c)| k.eq_ignore_ascii_case(&text) && c.name() == capture);
            // A call of the catalogue: its name is `function_names.rs`'s.
            let catalogued = capture == "function.builtin" && catalog.function(&text).is_some();
            // The 1.0 operators and the forms the checks refuse are keywords the lexer reads and
            // the TextMate grammar does not scope: they are errors in a rule body.
            let legacy = capture == "keyword"
                && (text.contains(':')
                    || text.eq_ignore_ascii_case("ContainsCIS")
                    || text == "In"
                    || text.eq_ignore_ascii_case("Contains")
                    || text.eq_ignore_ascii_case("matches"));
            let eq_anycase = capture == "operator" && text.ends_with(":anycase");
            assert!(
                in_table || catalogued || legacy || eq_anycase,
                "`{text}` ({capture}) in `{source}` is not in the table"
            );
        }
    }
}
