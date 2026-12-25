//! yara-x-parser's errors as yara-1.0 codes. YARA-X is the language
//! (#1225): every error is an error, with YARA-X's own text, and a hint
//! where YARA-X's text does not name the fix.

use crate::Finding;
use crate::cst::{Tok, is_trivia};
use opentide_core::{Severity, codes};
use yara_x_parser::Span;
use yara_x_parser::ast::{AST, Error as ParseError, Pattern, TextPattern};
use yara_x_parser::cst::SyntaxKind;

/// The diagnostic for one yara-x-parser error of the text whose tokens are
/// `tokens` ([`crate::cst::parsed_leaves`]).
pub fn classify(error: &ParseError, tokens: &[Tok]) -> Finding {
    let (code, message, span) = match error {
        ParseError::SyntaxError { message, span } => {
            let code = if in_hex_string(tokens, span.start()) {
                codes::YARA_HEX_STRING
            } else {
                codes::YARA_PARSE_ERROR
            };
            // On the wildcard itself, where the error is at the `)` after it.
            if let Some((start, end)) = rule_wildcard_before(tokens, span.start()) {
                return Finding::new(
                    code,
                    Severity::Error,
                    format!(
                        "YARA syntax error: {message}: a rule wildcard in `of` (`name*`) is not YARA-X; list the rules instead, `any of (rule_a, rule_b)`"
                    ),
                    start,
                    end,
                );
            }
            (code, format!("YARA syntax error: {message}"), span)
        }
        // A jump bound past `u32`.
        ParseError::InvalidInteger { message, span } if in_hex_string(tokens, span.start()) => (
            codes::YARA_HEX_STRING,
            format!("invalid jump bound: {message}"),
            span,
        ),
        ParseError::InvalidInteger { message, span } => {
            let code = if in_xor_bound(tokens, span.start()) {
                codes::YARA_STRING_MODIFIER
            } else {
                codes::YARA_NUMBER_OUT_OF_RANGE
            };
            (code, message.clone(), span)
        }
        ParseError::InvalidRegexpModifier { message, span } => {
            (codes::YARA_REGEXP, message.clone(), span)
        }
        ParseError::InvalidFloat { message, span }
        | ParseError::InvalidEscapeSequence { message, span } => {
            (codes::YARA_PARSE_ERROR, message.clone(), span)
        }
        ParseError::InvalidUTF8(span) => (
            codes::YARA_PARSE_ERROR,
            "invalid UTF-8 in the YARA source".to_string(),
            span,
        ),
        ParseError::UnexpectedEscapeSequence(span) => (
            codes::YARA_PARSE_ERROR,
            "escape sequences are not allowed in this string".to_string(),
            span,
        ),
    };
    Finding::new(code, Severity::Error, message, span.start(), span.end())
}

/// The message for an empty text string: libyara's `ERROR_EMPTY_STRING`.
pub const EMPTY_TEXT_STRING: &str = "a text string cannot be empty";

/// Whether a text string is empty, the one `yara_parse_error` that the
/// checker reports and the parser does not.
pub fn is_empty_text(text: &TextPattern<'_>) -> bool {
    text.text.value.is_empty()
}

/// Whether `ast` has a syntax error: the text is one the analysis reports
/// `yara_parse_error` on. The parser's errors, and each empty text string
/// (`check.rs` reports it through [`is_empty_text`]). `format` and the
/// analysis both read this, so they cannot disagree on what a broken text is.
pub fn has_syntax_errors(ast: &AST<'_>) -> bool {
    !ast.errors().is_empty()
        || ast
            .rules()
            .filter_map(|rule| rule.patterns.as_ref())
            .flatten()
            .any(|pattern| matches!(pattern, Pattern::Text(text) if is_empty_text(text)))
}

pub fn span(error: &ParseError) -> Span {
    match error {
        ParseError::SyntaxError { span, .. }
        | ParseError::InvalidInteger { span, .. }
        | ParseError::InvalidFloat { span, .. }
        | ParseError::InvalidRegexpModifier { span, .. }
        | ParseError::InvalidEscapeSequence { span, .. }
        | ParseError::InvalidUTF8(span)
        | ParseError::UnexpectedEscapeSequence(span) => span.clone(),
    }
}

/// The kinds of the tokens before `offset`, the nearest first, without blanks
/// and comments: what decides a code reads these, so a comment never does.
fn kinds_before(tokens: &[Tok], offset: usize) -> impl Iterator<Item = SyntaxKind> + '_ {
    let end = tokens.partition_point(|t| t.span().start() < offset);
    tokens
        .iter()
        .take(end)
        .rev()
        .map(Tok::kind)
        .filter(|&kind| !is_trivia(kind))
}

/// Whether the number at `offset` is a bound of `xor(a-b)`: it follows `xor(`,
/// or the `-` of a range that does. A `-` elsewhere is a negative number,
/// whatever came earlier in the text.
fn in_xor_bound(tokens: &[Tok], offset: usize) -> bool {
    let mut before = kinds_before(tokens, offset).peekable();
    let dash = |kind: &SyntaxKind| matches!(kind, SyntaxKind::HYPHEN | SyntaxKind::MINUS);
    if before.next_if(dash).is_some() {
        before.next_if_eq(&SyntaxKind::INTEGER_LIT);
    }
    before.next() == Some(SyntaxKind::L_PAREN) && before.next() == Some(SyntaxKind::XOR_KW)
}

/// The span of `name*` when the error at `offset` follows it in an `of`
/// tuple: libyara's rule wildcard, which YARA-X reads as an unfinished
/// product.
fn rule_wildcard_before(tokens: &[Tok], offset: usize) -> Option<(usize, usize)> {
    let end = tokens.partition_point(|t| t.span().start() < offset);
    let star = tokens
        .iter()
        .take(end)
        .rposition(|t| !is_trivia(t.kind()))
        .filter(|&i| tokens[i].kind() == SyntaxKind::ASTERISK)?;
    // The name touches its `*`.
    let name = star
        .checked_sub(1)
        .map(|i| &tokens[i])
        .filter(|t| t.kind() == SyntaxKind::IDENT)?;
    let start = name.span().start();
    matches!(
        kinds_before(tokens, start).next(),
        Some(SyntaxKind::L_PAREN | SyntaxKind::COMMA)
    )
    .then(|| (start, tokens[star].span().end()))
}

/// Whether `offset` falls inside a hex string: after `$id = {`, before its
/// `}`. Read in the text's tokens (`tokens`, every one in source order), so a
/// comment between them, or a brace inside one, counts for nothing.
fn in_hex_string(tokens: &[Tok], offset: usize) -> bool {
    let mut before = kinds_before(tokens, offset);
    before.find(|kind| matches!(kind, SyntaxKind::L_BRACE | SyntaxKind::R_BRACE))
        == Some(SyntaxKind::L_BRACE)
        && before.next() == Some(SyntaxKind::EQUAL)
        && before.next() == Some(SyntaxKind::PATTERN_IDENT)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn in_hex(source: &str, offset: usize) -> bool {
        in_hex_string(&crate::cst::parsed_leaves(source), offset)
    }

    fn wildcard_at(source: &str, offset: usize) -> Option<(usize, usize)> {
        rule_wildcard_before(&crate::cst::parsed_leaves(source), offset)
    }

    /// The bounds of an `xor` and a rule's wildcard are named past comments
    /// too (#4670).
    #[test]
    fn comments_around_a_bound_or_a_wildcard_change_no_finding() {
        let first = |source: &str| {
            let found = crate::diagnostics(source, &crate::Context::default());
            found
                .first()
                .map(|d| (d.code.clone(), d.message.clone()))
                .unwrap()
        };
        for (text, code, says) in [
            (
                "rule a { strings: $h = \"x\" xor({c}99999999999{c}) condition: $h }",
                codes::YARA_STRING_MODIFIER,
                "",
            ),
            (
                "rule a { strings: $h = \"x\" xor{c}(1{c}-{c}99999999999) condition: $h }",
                codes::YARA_STRING_MODIFIER,
                "",
            ),
            (
                "rule a { condition: 1{c}-{c}99999999999999999999 }",
                codes::YARA_NUMBER_OUT_OF_RANGE,
                "",
            ),
            (
                "rule a { condition: ({c}99999999999999999999) }",
                codes::YARA_NUMBER_OUT_OF_RANGE,
                "",
            ),
            (
                "rule a { condition: any of ({c}b*{c}, c*) }",
                codes::YARA_PARSE_ERROR,
                "rule wildcard",
            ),
        ] {
            let plain = first(&text.replace("{c}", " "));
            assert_eq!(plain.0, code, "{text}");
            assert!(plain.1.contains(says), "{text}: {}", plain.1);
            assert_eq!(first(&text.replace("{c}", " /* c ( */ ")), plain, "{text}");
        }
    }

    #[test]
    fn hex_string_offsets() {
        let source = "rule a { strings: $h = { 01 ( 02 | [-] 03 ) } condition: $h }";
        assert!(in_hex(source, source.find("[-]").unwrap()));
        assert!(!in_hex(source, source.find("condition").unwrap()));
        assert!(!in_hex(source, 9));
    }

    /// A comment anywhere around a hex string's opening changes nothing, nor
    /// does a brace inside one (#4670).
    #[test]
    fn comments_around_a_hex_string_change_no_code() {
        for hex in [
            "$h = { }",
            "$h = /* c */ { }",
            "$h /* c */ = { }",
            "$h = // c\n{ }",
            "$h = // { c =\n{ }",
            "$h = { /* { */ }",
            "$ /* } */ = { }",
        ] {
            let source = format!("rule a {{ strings: {hex} condition: any of them }}");
            let found = crate::diagnostics(&source, &crate::Context::default());
            assert_eq!(
                found.first().map(|d| d.code.as_ref()),
                Some(codes::YARA_HEX_STRING),
                "{hex}: {found:?}"
            );
        }
    }

    #[test]
    fn rule_wildcards_are_named() {
        let source = "rule b { condition: any of (a, base*) }";
        let at = wildcard_at(source, source.find(')').unwrap());
        assert_eq!(at.and_then(|(s, e)| source.get(s..e)), Some("base*"));
        let strings = "rule b { condition: any of ($a*) }";
        assert_eq!(wildcard_at(strings, strings.find(')').unwrap()), None);
        let product = "rule b { condition: 2 * )";
        assert_eq!(wildcard_at(product, product.find(')').unwrap()), None);
    }

    /// yara-x-parser's offsets are bytes: one past the end reads the whole
    /// text, and one inside a character counts from that character's start.
    #[test]
    fn offsets_in_multi_byte_text() {
        let source = "rule é { strings: $h = { 01 [😀-] 02 } condition: $h }";
        let inside = source.find("[😀").unwrap() + 2;
        assert!(in_hex(source, inside));
        assert!(in_hex(source, inside + 1));
        assert!(!in_hex(source, source.len() + 10));
        let unnamed = "rule a { strings: é = { 01";
        assert!(!in_hex(unnamed, unnamed.len()));
        let wildcard = "rule b { condition: any of (a, /* é */ base*) }";
        let at = wildcard_at(wildcard, wildcard.find(')').unwrap());
        assert_eq!(at.and_then(|(s, e)| wildcard.get(s..e)), Some("base*"));
        assert_eq!(wildcard_at("any of (é😀*)", 13), None);
        assert_eq!(wildcard_at("any of (é😀*)", 15), None);
    }
}
