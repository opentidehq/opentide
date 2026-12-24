//! What the lowering reads off the tree: places, names, texts and patterns.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees

use opentide_core::ByteSpan;
use opentide_cql::ast;
use opentide_cql::{SyntaxKind, SyntaxNode};
use opentide_parse::ast::AstNode;

/// Where a node is, without the space and comments around it.
pub(super) fn span(node: &SyntaxNode) -> ByteSpan {
    let range = node.text_range();
    let mut first = node.first_token();
    while let Some(token) = first.as_ref().filter(|t| is_trivia(t.kind())) {
        first = token.next_token();
    }
    let mut last = node.last_token();
    while let Some(token) = last.as_ref().filter(|t| is_trivia(t.kind())) {
        last = token.prev_token();
    }
    match (first, last) {
        (Some(first), Some(last))
            if first.text_range().start() < last.text_range().end()
                && range.contains_range(first.text_range())
                && range.contains_range(last.text_range()) =>
        {
            ByteSpan::new(
                usize::from(first.text_range().start()),
                usize::from(last.text_range().end()),
            )
        }
        _ => ByteSpan::new(usize::from(range.start()), usize::from(range.end())),
    }
}

fn is_trivia(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SyntaxKind::WHITESPACE | SyntaxKind::LINE_COMMENT | SyntaxKind::BLOCK_COMMENT
    )
}

/// The text of a node without the space and comments around it.
pub(super) fn text<'q>(query: &'q str, node: &SyntaxNode) -> &'q str {
    let at = span(node);
    query.get(at.start..at.end).unwrap_or_default()
}

/// A quoted string's value: `\"`, `\\`, `\n`, `\t`, `\uXXXX`, `\xHH` and a
/// backslash at the end of a line are read; any other backslash stays with what
/// follows it, which a regular expression needs. A text without quotes stays.
pub(super) fn unquote(of: &str) -> String {
    let Some(inner) = of.strip_prefix('"').and_then(|s| s.strip_suffix('"')) else {
        return of.to_owned();
    };
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next() {
            Some('"') => out.push('"'),
            Some('\\') => out.push('\\'),
            Some('n') => out.push('\n'),
            Some('t') => out.push('\t'),
            Some(kind @ ('u' | 'x')) => {
                let width = if kind == 'u' { 4 } else { 2 };
                let digits: String = chars.clone().take(width).collect();
                let read = (digits.len() == width)
                    .then(|| u32::from_str_radix(&digits, 16).ok())
                    .flatten()
                    .and_then(char::from_u32);
                if let Some(read) = read {
                    out.push(read);
                    chars.by_ref().take(width).for_each(drop);
                } else {
                    out.push('\\');
                    out.push(kind);
                }
            }
            Some('\n' | '\r') => {}
            Some(other) => {
                out.push('\\');
                out.push(other);
            }
            None => out.push('\\'),
        }
    }
    out
}

/// The name a field is written with.
pub(super) fn field_name(query: &str, node: &SyntaxNode) -> String {
    unquote(text(query, node))
}

/// Whether a text reads as a number: a sign, digits with a point at most, and
/// an exponent.
pub(super) fn is_number(of: &str) -> bool {
    let rest = of.strip_prefix(['+', '-']).unwrap_or(of);
    let (mantissa, exponent) = match rest.split_once(['e', 'E']) {
        Some((m, e)) => (m, Some(e.strip_prefix(['+', '-']).unwrap_or(e))),
        None => (rest, None),
    };
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    let whole = match mantissa.split_once('.') {
        Some((a, b)) => digits(a) && digits(b),
        None => digits(mantissa),
    };
    whole && exponent.is_none_or(digits)
}

/// What a pattern of a filter asks: `*` is any run of characters and cannot be
/// escaped.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Pattern {
    /// Only that there is a value.
    Any,
    /// The whole text.
    Exact(String),
    /// The start.
    Prefix(String),
    /// The end.
    Suffix(String),
    /// A part.
    Contains(String),
    /// A glob in which `\` is written `\\`.
    Glob(String),
}

/// How a pattern is read.
pub(super) fn pattern(of: &str) -> Pattern {
    if !of.contains('*') {
        return Pattern::Exact(of.to_owned());
    }
    let core = of.trim_matches('*');
    if core.is_empty() {
        return Pattern::Any;
    }
    let (open, closed) = (of.starts_with('*'), of.ends_with('*'));
    if core.contains('*') {
        return Pattern::Glob(glob(of));
    }
    match (open, closed) {
        (true, true) => Pattern::Contains(core.to_owned()),
        (true, false) => Pattern::Suffix(core.to_owned()),
        _ => Pattern::Prefix(core.to_owned()),
    }
}

/// A pattern as a glob of the module, in which `\` escapes.
pub(super) fn glob(of: &str) -> String {
    of.replace('\\', "\\\\")
}

/// The text of a literal: a string, a bare word or number, `true` or `false`.
pub(super) fn literal(query: &str, expr: &ast::Expr) -> Option<String> {
    match expr {
        ast::Expr::String(_)
        | ast::Expr::Number(_)
        | ast::Expr::Boolean(_)
        | ast::Expr::FieldName(_)
        | ast::Expr::Tag(_)
        | ast::Expr::UnquotedPattern(_) => Some(unquote(text(query, expr.syntax()))),
        ast::Expr::UnaryExpression(of) if text(query, of.syntax()).starts_with('-') => {
            let all = text(query, of.syntax());
            is_number(all).then(|| all.to_owned())
        }
        _ => None,
    }
}

/// A length of time as CQL writes one (`5m`, `1day`, `2 h`), in seconds.
pub(super) fn seconds(of: &str) -> Option<i64> {
    let of = of.trim();
    let digits = of.len() - of.trim_start_matches(|c: char| c.is_ascii_digit()).len();
    let count: i64 = of.get(..digits)?.parse().ok()?;
    let unit = of.get(digits..)?.trim().to_ascii_lowercase();
    let size = match unit.as_str() {
        "s" | "sec" | "secs" | "second" | "seconds" => 1,
        "m" | "min" | "mins" | "minute" | "minutes" => 60,
        "h" | "hr" | "hour" | "hours" => 3600,
        "d" | "day" | "days" => 86_400,
        "w" | "week" | "weeks" => 604_800,
        _ => return None,
    };
    count.checked_mul(size).filter(|s| *s > 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_string_keeps_the_backslashes_a_pattern_needs() {
        assert_eq!(unquote(r#""a\\db\d \"c\" \t""#), "a\\db\\d \"c\" \t");
        assert_eq!(unquote(r#""\x41\u00e9\xZZ""#), "Aé\\xZZ");
        assert_eq!(unquote("bare"), "bare");
    }

    #[test]
    fn a_star_is_the_only_wildcard() {
        assert_eq!(pattern("a?"), Pattern::Exact("a?".to_owned()));
        assert_eq!(pattern("**"), Pattern::Any);
        assert_eq!(pattern("a**"), Pattern::Prefix("a".to_owned()));
        assert_eq!(pattern("*a"), Pattern::Suffix("a".to_owned()));
        assert_eq!(pattern("*a*"), Pattern::Contains("a".to_owned()));
        assert_eq!(pattern(r"a*\b"), Pattern::Glob(r"a*\\b".to_owned()));
    }

    #[test]
    fn a_number_is_digits_and_no_more() {
        for yes in ["1", "-2.5", "+3e4", "007"] {
            assert!(is_number(yes), "{yes}");
        }
        for no in ["", "1.", ".5", "1.2.3", "inf", "nan", "0x1", "1_0"] {
            assert!(!is_number(no), "{no}");
        }
    }
}
