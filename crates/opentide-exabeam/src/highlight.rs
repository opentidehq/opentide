//! The Exabeam Query Language's highlight captures: a token's capture, read
//! from its kind, its node and its text. The tokens are the reference
//! checker's ([`crate::parser`]), and so are the captures: exabeam-1.0's
//! highlight table, in existing HighlightSpec captures. The walk of
//! [`crate::check`] hands each token here.

use crate::check::{highlight_spans, parse_ip};
use crate::lexer::is_number;
use crate::syntax::SyntaxKind as K;
use opentide_core::ByteSpan;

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

/// The capture of a token of `kind` and `text` in a node of kind `parent`:
/// `name` when it is a call's name, `time_field` when it is a field term's
/// value on a time field, not after a comparison.
pub(crate) fn capture(
    kind: K,
    text: &str,
    parent: K,
    name: bool,
    time_field: bool,
) -> Option<&'static str> {
    Some(match kind {
        K::Keyword => "keyword",
        K::String if parent == K::ContextTable => "type",
        K::String => "string",
        K::LParen | K::RParen | K::LBracket | K::RBracket | K::LBrace | K::RBrace => {
            "punctuation.bracket"
        }
        K::Comma | K::Dot => "punctuation.delimiter",
        K::Pipe => "operator.pipe",
        K::Colon | K::Eq | K::EqEq | K::Lt | K::Gt | K::LtEq | K::GtEq => "operator",
        K::NotEqual => "error",
        K::Star => match parent {
            K::FreeText => "error",
            K::Column | K::Aggregate => "operator",
            _ => return None,
        },
        K::Word => match parent {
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
                if name && is_one_of(text, &FUNCTIONS) {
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
            K::FieldTerm => bare_value(text, time_field),
            K::List => bare_value(text, false),
            _ => return None,
        },
        _ => return None,
    })
}

/// The highlight spans of `source`'s tree, in source order and not
/// overlapping: `(span, HighlightSpec capture)`.
#[must_use]
pub fn highlight_captures(source: &str) -> Vec<(ByteSpan, &'static str)> {
    highlight_spans(source)
}

/// The highlight spans of the tokens the grammar read in `source`: those
/// [`highlight_captures`] gives, but for the text after the first error and
/// the text of a query that starts with `/` (an error node's). Not part of the API.
#[doc(hidden)]
#[must_use]
pub fn debug_read_captures(source: &str) -> Vec<(ByteSpan, &'static str)> {
    crate::check::check(source, crate::Profile::Search)
        .tokens
        .iter()
        .map(|t| (ByteSpan::new(t.start, t.end), t.capture))
        .collect()
}
