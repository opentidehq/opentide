//! The HighlightSpec capture of a Falco tree's node or token, from its kind
//! and the node it stands in, and the capture of a bare value-list item that
//! names a list. [`crate::check`] turns them into tokens beside the
//! diagnostics (#1612: one parse serves both).

use crate::Context;
use crate::cst::{self, is_number, parse_memo};
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};
use opentide_core::ByteSpan;
use opentide_highlight::{HighlightSpec, HighlightToken, tokens_from_spans};
use rowan::{NodeOrToken, WalkEvent};

fn span(range: rowan::TextRange) -> ByteSpan {
    ByteSpan::new(usize::from(range.start()), usize::from(range.end()))
}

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
fn node_capture(node: &SyntaxNode) -> Option<&'static str> {
    Some(match node.kind() {
        K::ComparisonOperator => "operator",
        K::ListOperator | K::UnaryOperator | K::OperatorModifier => "keyword",
        K::ArgumentValue => "string",
        K::BareString => bare_string_capture(&node.text().to_string()),
        _ => return None,
    })
}

fn token_capture(token: &SyntaxToken) -> Option<&'static str> {
    let parent = token.parent().map(|p| p.kind());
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

pub(crate) fn captures_of(root: &SyntaxNode) -> Vec<(ByteSpan, &'static str)> {
    let mut out = Vec::new();
    let mut walk = root.preorder_with_tokens();
    while let Some(event) = walk.next() {
        match event {
            WalkEvent::Enter(NodeOrToken::Node(node)) => {
                if let Some(capture) = node_capture(&node) {
                    out.push((span(node.text_range()), capture));
                    walk.skip_subtree();
                }
            }
            WalkEvent::Enter(NodeOrToken::Token(token)) => {
                if let Some(capture) = token_capture(&token) {
                    out.push((span(token.text_range()), capture));
                }
            }
            WalkEvent::Leave(_) => {}
        }
    }
    out
}

/// The highlight spans of `source`'s tree, in source order and not
/// overlapping: `(span, HighlightSpec capture)`.
#[must_use]
pub fn highlight_captures(source: &str) -> Vec<(ByteSpan, &'static str)> {
    captures_of(&parse_memo(source).0)
}

pub(crate) fn highlight(
    spec: &HighlightSpec,
    text: &str,
    ctx: &Context,
    tree: &cst::Parsed,
) -> Vec<HighlightToken> {
    // A bare value-list item that names a list is a reference, not text.
    let refs: Vec<(ByteSpan, &str)> = captures_of(&tree.0)
        .into_iter()
        .map(|(span, capture)| {
            let raw = text.get(span.start..span.end).unwrap_or("");
            if capture == "string" && ctx.is_list(raw) {
                (span, "variable")
            } else {
                (span, capture)
            }
        })
        .collect();
    tokens_from_spans(spec, text, &refs).unwrap_or_default()
}
