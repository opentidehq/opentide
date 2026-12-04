//! `kql_string` against the KQL lexer (#2658): what the writer emits lexes as
//! exactly one string token whose value is the text written. The proof
//! holds the writer to `kql_read`, a specification of KQL's reading of the
//! escapes; this test holds that specification to the lexer the analysis
//! uses (`docs/internal/proofs.md`, the trusted base).

use opentide_compile::kql::kql_string;
use opentide_kql::inspect::string_value;

/// Every character below U+3000, one at a time and between others.
#[test]
fn every_character_reads_back_through_the_lexer() {
    for code in 0..0x3000_u32 {
        let Some(c) = char::from_u32(code) else {
            continue;
        };
        for text in [c.to_string(), format!("a{c}b"), format!("{c}{c}")] {
            let literal = kql_string(&text);
            assert_eq!(
                string_value(&literal).as_deref(),
                Some(text.as_str()),
                "U+{code:04X} as {literal:?}"
            );
        }
    }
}

/// Texts of several characters, the escaped ones next to each other and to
/// the quotes.
#[test]
fn texts_read_back_through_the_lexer() {
    for text in [
        "",
        "plain",
        "\"",
        "\\",
        "\\\"",
        "\"\\",
        "\\\\\"\"",
        "end with a backslash \\",
        "line\nbreak\r\n\ttab",
        "'single' and \"double\"",
        "@\"verbatim\"",
        "h\"hidden\"",
        "```fence```",
        "// not a comment",
        "é — 😀 \u{2028}\u{feff}",
        "\u{0}\u{1}\u{7f}",
    ] {
        let literal = kql_string(text);
        assert_eq!(string_value(&literal).as_deref(), Some(text), "{literal:?}");
    }
}
