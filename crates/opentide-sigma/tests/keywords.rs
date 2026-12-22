//! The parser's highlight captures against the `KEYWORDS` table
//! (`opentide_highlight::keywords`): each token of the table is highlighted
//! with its capture, and no keyword, operator, bracket or delimiter is
//! highlighted that the table (the TextMate grammar's input) does not list.

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]

use opentide_core::LanguageId;
use opentide_highlight::keywords;
use opentide_sigma::highlight_captures;

/// Files in which every token of the table stands where the grammar reads it.
const SAMPLES: &[&str] = &[
    "\
title: Every keyword
logsource: {product: windows, category: process_creation}
detection:
    selection:
        Image|endswith: ['a*', 'b?', c]
        Flags: [true, false, yes, no, on, off, null, ~]
        Pair: {a: b}
    other:
        - Image: x
    condition: (selection and not other) or 1 of s* or all of them or any of o*
",
    "title: t\ndetection:\n  condition: a | count() < 5\n",
    "title: t\ndetection:\n  condition: a | count() <= 5\n",
    "title: t\ndetection:\n  condition: a AND b OR c\n",
    "title: t\ndetection:\n  condition: a | count() > 5\n",
    "title: t\ndetection:\n  condition: a | count() >= 5\n",
];

/// The exemptions: tokens the engine colours that the TextMate grammar cannot tell from plain
/// text, as `keywords/sigma.rs` explains: the `1` of `1 of`, a block sequence's dash, the
/// document markers.
fn exempt(text: &str) -> bool {
    matches!(text, "1" | "-" | "---" | "...")
}

#[test]
fn every_table_token_is_highlighted_with_its_capture() {
    let table = keywords(LanguageId::Sigma).expect("sigma has a KEYWORDS table");
    for (token, capture) in table {
        let found = SAMPLES.iter().any(|source| {
            highlight_captures(source)
                .iter()
                .any(|(span, c)| &source[span.start..span.end] == *token && *c == capture.name())
        });
        assert!(
            found,
            "`{token}` is not a `{}` span in any sample",
            capture.name()
        );
    }
}

#[test]
fn only_table_tokens_are_keywords_operators_or_punctuation() {
    let table = keywords(LanguageId::Sigma).expect("sigma has a KEYWORDS table");
    for source in SAMPLES {
        for (span, capture) in highlight_captures(source) {
            let text = &source[span.start..span.end];
            let listed = ["keyword", "operator", "operator.pipe", "boolean"].contains(&capture)
                || capture.starts_with("punctuation");
            if listed && !exempt(text) {
                assert!(
                    table
                        .iter()
                        .any(|(k, c)| k.eq_ignore_ascii_case(text) && c.name() == capture),
                    "`{text}` ({capture}) in `{source}` is not in the table"
                );
            }
        }
    }
}
