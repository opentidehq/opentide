//! The Exabeam Query Language's highlight captures: a token's capture, read
//! from its kind, its node and its text. The tokens are the reference
//! checker's ([`crate::parser`]), and so are the captures: exabeam-1.0's
//! highlight table, in existing HighlightSpec captures.

use crate::ast;
use crate::check::{TIME_FIELDS, parse_ip};
use crate::lexer::is_number;
use crate::parser::parse_memo;
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};
use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;

/// The filter functions.
const FUNCTIONS: [&str; 4] = ["RGX", "RGXi", "WLD", "WLDi"];
/// The aggregations, and `RGX_EXTRACT`.
const AGGREGATES: [&str; 6] = ["COUNT", "MIN", "MAX", "SUM", "AVG", "RGX_EXTRACT"];

fn is_one_of(text: &str, names: &[&str]) -> bool {
    names.iter().any(|n| text.eq_ignore_ascii_case(n))
}

/// A bare value's capture: after a time field, a number or a constant (an
/// exact time, which the checks refuse); otherwise `@field`, a number, a
/// boolean, `null` or an IP address, or else a string.
fn bare_value(text: &str, time_field: bool) -> &'static str {
    if time_field && !text.eq_ignore_ascii_case("null") {
        return if is_number(text) {
            "number"
        } else {
            "constant"
        };
    }
    if text.starts_with('@') {
        "variable"
    } else if is_number(text) {
        "number"
    } else if text.eq_ignore_ascii_case("true") || text.eq_ignore_ascii_case("false") {
        "boolean"
    } else if text.eq_ignore_ascii_case("null") || parse_ip(text).is_some() {
        "constant"
    } else {
        "string"
    }
}

/// Whether the field term `node`'s field is a time field.
fn time_field(node: &SyntaxNode) -> bool {
    ast::FieldTerm::cast(node.clone())
        .and_then(|term| term.field_name()?.word_token())
        .is_some_and(|name| {
            TIME_FIELDS
                .iter()
                .any(|t| name.text().eq_ignore_ascii_case(t))
        })
}

/// The capture of `token`, whose node is `parent`.
pub(crate) fn capture(token: &SyntaxToken, parent: Option<&SyntaxNode>) -> Option<&'static str> {
    let parent_kind = parent.map(SyntaxNode::kind);
    Some(match token.kind() {
        K::Keyword => "keyword",
        K::String if parent_kind == Some(K::ContextTable) => "type",
        K::String => "string",
        K::LParen | K::RParen | K::LBracket | K::RBracket | K::LBrace | K::RBrace => {
            "punctuation.bracket"
        }
        K::Comma | K::Dot => "punctuation.delimiter",
        K::Pipe => "operator.pipe",
        K::Colon | K::Eq | K::EqEq | K::Lt | K::Gt | K::LtEq | K::GtEq => "operator",
        K::NotEqual => "error",
        K::Star => match parent_kind? {
            K::FreeText => "error",
            K::Column | K::Aggregate => "operator",
            _ => return None,
        },
        K::Word => {
            let text = token.text();
            match parent_kind? {
                K::FieldName => "property",
                K::TableName => "type",
                K::Alias => "variable",
                K::FreeText => "string",
                K::LimitClause => "number",
                K::Range => {
                    if text != "*" && is_number(text) {
                        "number"
                    } else {
                        "constant"
                    }
                }
                K::Call => {
                    if token.prev_sibling_or_token().is_none() && is_one_of(text, &FUNCTIONS) {
                        "function.builtin"
                    } else {
                        "error"
                    }
                }
                K::Aggregate => {
                    if is_one_of(text, &AGGREGATES) {
                        "function.builtin"
                    } else {
                        "error"
                    }
                }
                K::FieldTerm => bare_value(text, parent.is_some_and(time_field)),
                K::List => bare_value(text, false),
                _ => return None,
            }
        }
        _ => return None,
    })
}

pub(crate) fn span(range: rowan::TextRange) -> ByteSpan {
    ByteSpan::new(usize::from(range.start()), usize::from(range.end()))
}

/// The highlight spans of `source`'s tree, in source order and not
/// overlapping: `(span, HighlightSpec capture)`.
#[must_use]
pub fn highlight_captures(source: &str) -> Vec<(ByteSpan, &'static str)> {
    let parsed = parse_memo(source);
    parsed
        .root
        .descendants_with_tokens()
        .filter_map(|element| {
            let token = element.into_token()?;
            let parent = token.parent();
            let capture = capture(&token, parent.as_ref())?;
            Some((span(token.text_range()), capture))
        })
        .collect()
}

/// The highlight spans of the tokens the grammar read in `source`: those
/// [`highlight_captures`] gives, but for the text after the first error and
/// the text of a query that starts with `/` (an error node's). Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_read_captures(source: &str) -> Vec<(ByteSpan, &'static str)> {
    let parsed = parse_memo(source);
    parsed
        .root
        .descendants_with_tokens()
        .filter_map(|element| {
            let token = element.into_token()?;
            let parent = token.parent();
            if parent.as_ref().is_some_and(|p| p.kind() == K::Error) {
                return None;
            }
            let capture = capture(&token, parent.as_ref())?;
            Some((span(token.text_range()), capture))
        })
        .collect()
}
