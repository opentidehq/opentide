//! The HighlightSpec capture of a Falco tree's node or token, from its kind
//! and the node it stands in, and the capture of a bare value-list item that
//! names a list. [`crate::check`]'s one walk hands each element of the tree
//! here and turns what comes back into tokens beside the diagnostics (#1612:
//! one parse and one walk serve both, ADR 0014 §5a).

use crate::Context;
use crate::cst::{is_number, parse_memo};
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};
use opentide_core::ByteSpan;
use rowan::NodeOrToken;

/// A node or a token of the tree: what the walk visits.
pub(crate) type Element = NodeOrToken<SyntaxNode, SyntaxToken>;

/// A bare string's capture: `true` and `false`, a number, or a string.
fn bare_string_capture(text: &str) -> &'static str {
    if text == "true" || text == "false" {
        "boolean"
    } else if is_number(text.as_bytes()) {
        "number"
    } else {
        "string"
    }
}

/// The capture of a node that is one highlighted span: its tokens are not
/// captured on their own.
fn node_capture(node: &SyntaxNode, text: &str) -> Option<&'static str> {
    Some(match node.kind() {
        K::ComparisonOperator => "operator",
        K::ListOperator | K::UnaryOperator | K::OperatorModifier => "keyword",
        K::ArgumentValue => "string",
        K::BareString => bare_string_capture(slice(text, node.text_range())),
        _ => return None,
    })
}

fn token_capture(token: &SyntaxToken, parent: Option<K>) -> Option<&'static str> {
    Some(match token.kind() {
        K::FieldName if parent == Some(K::Field) => "property",
        K::TransformerName => "function.builtin",
        K::Identifier => match parent {
            Some(K::MacroReference) => "macro",
            Some(K::ListReference) => "variable",
            _ => return None,
        },
        K::Number => "number",
        K::QuotedString => "string",
        K::AndKw | K::OrKw | K::NotKw => "keyword",
        K::LParen | K::RParen | K::LBracket | K::RBracket => "punctuation.bracket",
        K::Comma => "punctuation.delimiter",
        _ => return None,
    })
}

/// The text of `range`: the tree is of `text`, so the range is on its
/// char boundaries.
fn slice(text: &str, range: rowan::TextRange) -> &str {
    text.get(usize::from(range.start())..usize::from(range.end()))
        .unwrap_or("")
}

/// A range of the tree as a byte span.
pub(crate) fn span(range: rowan::TextRange) -> ByteSpan {
    ByteSpan::new(usize::from(range.start()), usize::from(range.end()))
}

/// The capture of `element` of the tree of `text`, `parent` being the kind of
/// the node it stands in. A node's capture is that of the whole node: the
/// walk captures nothing inside it ([`crate::check::walk`]).
pub(crate) fn capture(element: &Element, parent: Option<K>, text: &str) -> Option<&'static str> {
    match element {
        NodeOrToken::Node(node) => node_capture(node, text),
        NodeOrToken::Token(token) => token_capture(token, parent),
    }
}

/// `capture` of the span `at` of `text`, where a bare value-list item that
/// names a list is a reference, not text.
pub(crate) fn reference(
    capture: &'static str,
    text: &str,
    at: ByteSpan,
    ctx: &Context,
) -> &'static str {
    if capture == "string" && ctx.is_list(text.get(at.start..at.end).unwrap_or("")) {
        "variable"
    } else {
        capture
    }
}

/// The highlight spans of `source`'s tree, in source order and not
/// overlapping: `(span, HighlightSpec capture)`.
#[must_use]
pub fn highlight_captures(source: &str) -> Vec<(ByteSpan, &'static str)> {
    let mut out = Vec::new();
    crate::check::walk(&parse_memo(source).0, source, |span, capture| {
        out.push((span, capture));
    });
    out
}
