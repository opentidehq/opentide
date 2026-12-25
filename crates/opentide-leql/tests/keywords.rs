//! The engine's highlight captures against the `KEYWORDS` table
//! (`opentide_highlight::keywords`): each token of the table is highlighted with its capture
//! where the grammar reads it, and no keyword, operator or punctuation is highlighted that the
//! table (the TextMate grammar's input) does not list.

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

/// Queries that hold every token of the table.
const SAMPLES: [&str; 6] = [
    "from(event_type = x) where(a = 1 AND b != 2 OR NOT c > 3, loose)",
    "select(a as b) where(k/ AND x == y AND x !== y AND a < 1 AND a <= 1 AND a >= 1 AND a !< 1 \
     AND a !<= 1 AND a !> 1 AND a !>= 1 AND a ! CONTAINS b)",
    "where(a IN [1, 2] AND a IIN [1] AND a CONTAINS b AND a ICONTAINS b AND a STARTS-WITH b \
     AND a ISTARTS-WITH b AND a CONTAINS-ANY [b] AND a ICONTAINS-ANY [b])",
    "where(a CONTAINS-ALL [b] AND a ICONTAINS-ALL [b] AND a STARTS-WITH-ANY [b] AND \
     a ISTARTS-WITH-ANY [b] AND ALL(a, b) = IP(1.2.3.4/8) AND c = NOCASE(d))",
    "groupby(a) calculate(count) having(count > 1) sort(asc) limit(1) timeslice(1)",
    "calculate(bytes) calculate(sum:a) calculate(average:a) calculate(unique:a) \
     calculate(min:a) calculate(max:a) calculate(percentile(9):a) calculate(pctl(9):a) \
     calculate(sd:a) calculate(standarddeviation:a) sort(desc)",
];

const LOGICAL: [&str; 3] = ["AND", "OR", "NOT"];

/// `(text, capture)` of each highlight token of `source`.
fn captures(source: &str) -> Vec<(String, String)> {
    let spec = HighlightSpec::shared().expect("the spec");
    opentide_leql::highlight(spec, source)
        .into_iter()
        .map(|t| (source[t.span.start..t.span.end].to_owned(), t.capture))
        .collect()
}

#[test]
fn every_table_token_is_highlighted_with_its_capture() {
    let table = keywords(LanguageId::Leql).expect("leql has a KEYWORDS table");
    let found: Vec<(String, String)> = SAMPLES.iter().flat_map(|s| captures(s)).collect();
    for (token, capture) in table {
        assert!(
            found
                .iter()
                .any(|(text, c)| text == token && c == capture.name()),
            "`{token}` is never a `{}` token",
            capture.name()
        );
    }
}

#[test]
fn only_table_tokens_are_keywords_operators_or_punctuation() {
    let table = keywords(LanguageId::Leql).expect("leql has a KEYWORDS table");
    for source in SAMPLES {
        for (text, capture) in captures(source) {
            let listed = ["keyword", "operator", "function.builtin"].contains(&capture.as_str())
                || capture.starts_with("punctuation");
            let logical = capture == "keyword" && LOGICAL.contains(&text.as_str());
            assert!(
                !listed || logical || table.iter().any(|(k, c)| *k == text && c.name() == capture),
                "`{text}` ({capture}) in `{source}` is not in the table"
            );
        }
    }
}
