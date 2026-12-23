//! The capture of a token (sigma-1.0, "Highlighting"), from its kind and the kinds of the nodes
//! that hold it: [`crate::check`]'s walk hands each token here, so the checks and the highlight
//! stay one walk (ADR 0014 §5a, ADR 0017 §3.3).
//!
//! The language adds no capture to the HighlightSpec. A capture is the same under both dialects.
//!
//! Verus: out of scope (rule 2): a token's colour

use crate::syntax::{SyntaxKind as K, SyntaxToken};
use opentide_highlight::Capture;

/// The capture of a token whose ancestors, root first, are `above` (the last is its parent).
///
/// `None` for trivia and for a token the spec gives no colour.
pub(crate) fn capture(token: &SyntaxToken, above: &[K]) -> Option<Capture> {
    let parent = above.last().copied().unwrap_or(K::SOURCE_FILE);
    if above.contains(&K::ERROR) {
        return match token.kind() {
            K::WHITESPACE | K::NEWLINE => None,
            _ => Some(Capture::ERROR),
        };
    }
    Some(match token.kind() {
        K::COMMENT => Capture::COMMENT,
        // A key: a search identifier where `detection` or a filter defines it, any other key a
        // property.
        K::PLAIN | K::SQUOTED | K::DQUOTED | K::UNCLOSED_QUOTED if parent == K::KEY => {
            if defines_identifier(token, above) {
                Capture::CONSTANT
            } else {
                Capture::PROPERTY
            }
        }
        K::ALIAS | K::ANCHOR | K::TAG => Capture::TYPE,
        K::FIELD_NAME => Capture::VARIABLE,
        K::MODIFIER => Capture::FUNCTION,
        K::PIPE => Capture::PIPE,
        // The key whole: a double-quoted one with an escape YAML refuses, which is not cut.
        K::QUOTE | K::DQUOTED if parent == K::FIELD_KEY => Capture::VARIABLE,
        K::QUOTE => Capture::STRING,
        K::NAME => Capture::CONSTANT,
        K::AND_KW
        | K::OR_KW
        | K::NOT_KW
        | K::OF_KW
        | K::THEM_KW
        | K::ALL_KW
        | K::ANY_KW
        | K::BY_KW
        | K::NEAR_KW => Capture::KEYWORD,
        // The `1` of `1 of`; the limit of a Sigma 1 aggregation is a number.
        K::NUMBER if parent == K::OF_EXPR => Capture::KEYWORD,
        K::NUMBER | K::INT | K::FLOAT | K::DURATION => Capture::NUMBER,
        K::AGG_FN => Capture::FUNCTION_BUILTIN,
        K::LT | K::LT_EQ | K::GT | K::GT_EQ | K::EQ => Capture::OPERATOR,
        K::L_PAREN | K::R_PAREN | K::L_BRACK | K::R_BRACK | K::L_BRACE | K::R_BRACE => {
            Capture::BRACKET
        }
        K::COLON | K::DASH | K::COMMA | K::DOC_START | K::DOC_END | K::DIRECTIVE => {
            Capture::DELIMITER
        }
        K::PLAIN | K::SQUOTED | K::DQUOTED | K::UNCLOSED_QUOTED | K::TIMESTAMP => Capture::STRING,
        K::BLOCK_HEADER => Capture::OPERATOR,
        K::BLOCK_BODY => Capture::STRING,
        K::BOOL => Capture::BOOLEAN,
        K::NULL => Capture::CONSTANT,
        K::QUESTION | K::COND_JUNK | K::ERROR_TOKEN => Capture::ERROR,
        _ => return None,
    })
}

/// Whether the key token is the name of a search identifier: the key of an entry of a
/// `detection` or a `filter` mapping, but `condition` and the keys Sigma reads otherwise
/// (`timeframe`, `rules`).
fn defines_identifier(token: &SyntaxToken, above: &[K]) -> bool {
    // KEY, MAPPING_ENTRY, a mapping, DETECTION or FILTER.
    let [.., owner, mapping, entry, K::KEY] = above else {
        return false;
    };
    matches!(owner, K::DETECTION | K::FILTER)
        && matches!(mapping, K::BLOCK_MAPPING | K::FLOW_MAPPING)
        && *entry == K::MAPPING_ENTRY
        && !matches!(
            crate::model::key_text(token.text()).as_str(),
            "condition" | "timeframe" | "rules"
        )
}

#[cfg(test)]
mod tests {
    use crate::highlight_captures;

    /// Each highlighted piece of `source`: its text and capture.
    fn captures(source: &str) -> Vec<(&str, &'static str)> {
        highlight_captures(source)
            .into_iter()
            .map(|(span, capture)| {
                (
                    source.get(span.start..span.end).unwrap_or("<no text>"),
                    capture,
                )
            })
            .collect()
    }

    #[test]
    fn a_search_identifier_is_a_constant_and_other_keys_properties() {
        assert_eq!(
            captures("detection:\n  sel:\n    a: 1\n  condition: sel\n  timeframe: 5m\n"),
            [
                ("detection", "property"),
                (":", "punctuation.delimiter"),
                ("sel", "constant"),
                (":", "punctuation.delimiter"),
                ("a", "variable"),
                (":", "punctuation.delimiter"),
                ("1", "number"),
                ("condition", "property"),
                (":", "punctuation.delimiter"),
                ("sel", "constant"),
                ("timeframe", "property"),
                (":", "punctuation.delimiter"),
                ("5m", "string"),
            ]
        );
        assert_eq!(
            captures("filter:\n  rules: [a]\n  f1:\n    x: 1\n"),
            [
                ("filter", "property"),
                (":", "punctuation.delimiter"),
                ("rules", "property"),
                (":", "punctuation.delimiter"),
                ("[", "punctuation.bracket"),
                ("a", "string"),
                ("]", "punctuation.bracket"),
                ("f1", "constant"),
                (":", "punctuation.delimiter"),
                ("x", "variable"),
                (":", "punctuation.delimiter"),
                ("1", "number"),
            ]
        );
    }

    #[test]
    fn numbers_and_a_quoted_conditions_quotes_have_their_captures() {
        assert_eq!(
            captures("n: 5\nf: 1.5\ncorrelation:\n  timespan: 5m\n"),
            [
                ("n", "property"),
                (":", "punctuation.delimiter"),
                ("5", "number"),
                ("f", "property"),
                (":", "punctuation.delimiter"),
                ("1.5", "number"),
                ("correlation", "property"),
                (":", "punctuation.delimiter"),
                ("timespan", "property"),
                (":", "punctuation.delimiter"),
                ("5m", "number"),
            ]
        );
        assert_eq!(
            captures("detection:\n  condition: 'sel'\n").get(4..),
            Some([("'", "string"), ("sel", "constant"), ("'", "string"),].as_slice())
        );
    }

    #[test]
    fn a_values_wildcards_are_operators_between_its_pieces() {
        let source = "detection:\n  sel:\n    b: x*yy?z\n    c: a**\n    d: '*'\n";
        assert_eq!(
            captures(source).get(4..),
            Some(
                [
                    ("b", "variable"),
                    (":", "punctuation.delimiter"),
                    ("x", "string"),
                    ("*", "operator"),
                    ("yy", "string"),
                    ("?", "operator"),
                    ("z", "string"),
                    ("c", "variable"),
                    (":", "punctuation.delimiter"),
                    ("a", "string"),
                    ("*", "operator"),
                    ("*", "operator"),
                    ("d", "variable"),
                    (":", "punctuation.delimiter"),
                    ("'", "string"),
                    ("*", "operator"),
                    ("'", "string"),
                ]
                .as_slice()
            )
        );
    }

    #[test]
    fn an_error_colours_its_tokens_but_not_its_blanks() {
        assert_eq!(
            captures("a: b: c d\n"),
            [
                ("a", "property"),
                (":", "punctuation.delimiter"),
                ("b", "error"),
                (":", "error"),
                ("c d", "error"),
            ]
        );
    }

    #[test]
    fn the_number_of_n_of_is_a_keyword() {
        assert_eq!(
            captures("detection:\n  condition: 1 of sel*\n").get(4..),
            Some(
                [
                    ("1", "keyword"),
                    ("of", "keyword"),
                    ("sel", "constant"),
                    ("*", "operator"),
                ]
                .as_slice()
            )
        );
    }

    #[test]
    fn comments_properties_blocks_and_quoted_field_keys_have_their_captures() {
        assert_eq!(
            captures("# c\na: &x !!str v\nb: *x\nc: |\n  text\n"),
            [
                ("# c", "comment"),
                ("a", "property"),
                (":", "punctuation.delimiter"),
                ("&x", "type"),
                ("!!str", "type"),
                ("v", "string"),
                ("b", "property"),
                (":", "punctuation.delimiter"),
                ("*x", "type"),
                ("c", "property"),
                (":", "punctuation.delimiter"),
                ("|", "operator"),
                ("  text", "string"),
            ]
        );
        assert_eq!(
            captures(
                "detection:\n  sel:\n    'Image|endswith': x\n  condition: sel | count() > 5\n"
            )
            .get(4..),
            Some(
                [
                    ("'", "variable"),
                    ("Image", "variable"),
                    ("|", "operator.pipe"),
                    ("endswith", "function"),
                    ("'", "variable"),
                    (":", "punctuation.delimiter"),
                    ("x", "string"),
                    ("condition", "property"),
                    (":", "punctuation.delimiter"),
                    ("sel", "constant"),
                    ("|", "operator.pipe"),
                    ("count", "function.builtin"),
                    ("(", "punctuation.bracket"),
                    (")", "punctuation.bracket"),
                    (">", "operator"),
                    ("5", "number"),
                ]
                .as_slice()
            )
        );
    }

    #[test]
    fn an_error_token_is_an_error_wherever_it_sits() {
        use crate::syntax::SyntaxKind as K;
        use opentide_highlight::Capture;
        // The parser puts these in an `ERROR` node; the capture says so on its own too.
        for (source, kind) in [
            ("? a\n", K::QUESTION),
            ("detection:\n  condition: $\n", K::COND_JUNK),
            ("\ta: b\n", K::ERROR_TOKEN),
        ] {
            let (root, _) = crate::parser::parse(source);
            let token = root
                .descendants_with_tokens()
                .filter_map(rowan::NodeOrToken::into_token)
                .find(|t| t.kind() == kind);
            assert_eq!(
                token.and_then(|t| super::capture(&t, &[K::SOURCE_FILE, K::DOCUMENT])),
                Some(Capture::ERROR),
                "{source:?}"
            );
        }
    }
}
