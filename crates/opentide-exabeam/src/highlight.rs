//! The Exabeam Query Language's highlight captures, read from the tree of
//! [`crate::parser`]: what the editor reads from it.

use crate::parser::{number_len, parse_memo};
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};
use opentide_core::ByteSpan;
use regex::Regex;
use rowan::{NodeOrToken, WalkEvent};
use std::sync::OnceLock;

fn span(range: rowan::TextRange) -> ByteSpan {
    ByteSpan::new(usize::from(range.start()), usize::from(range.end()))
}

/// An IPv4 or IPv6 address, as `highlights.scm` matches one.
fn is_address(text: &str) -> bool {
    static ADDRESS: OnceLock<Regex> = OnceLock::new();
    #[expect(
        clippy::expect_used,
        reason = "a regex literal: an invalid pattern fails every test that reaches it"
    )]
    let address = ADDRESS.get_or_init(|| {
        Regex::new(r"^((25[0-5]|2[0-4][0-9]|1[0-9][0-9]|[1-9]?[0-9])(\.(25[0-5]|2[0-4][0-9]|1[0-9][0-9]|[1-9]?[0-9])){3}|([0-9A-Fa-f]{0,4}:){2,7}[0-9A-Fa-f.]*(%[^%]+)?)$")
            .expect("regex")
    });
    address.is_match(text)
}

/// A value that is a name: `true`, `false`, `null`, or a string.
fn name_value(text: &str) -> &'static str {
    if text.eq_ignore_ascii_case("true") || text.eq_ignore_ascii_case("false") {
        "boolean"
    } else if text.eq_ignore_ascii_case("null") {
        "constant"
    } else {
        "string"
    }
}

/// A bare value: `@field`, an address, or a string.
fn bare_value(text: &str) -> &'static str {
    if text.starts_with('@') {
        "variable"
    } else if is_address(text) {
        "constant"
    } else {
        "string"
    }
}

fn is_one_of(text: &str, names: &[&str]) -> bool {
    names.iter().any(|n| text.eq_ignore_ascii_case(n))
}

/// What to do with a node: one capture for all of it, none for any of it,
/// or look inside.
enum Read {
    Capture(&'static str),
    Skip,
    Inside,
}

fn node_read(node: &SyntaxNode) -> Read {
    let parent = node.parent().map(|p| p.kind());
    let text = || node.text().to_string();
    Read::Capture(match node.kind() {
        K::Keyword => "keyword",
        K::EqEq | K::LtEq | K::GtEq => "operator",
        K::NotEqual => "error",
        K::FieldName => "property",
        K::TableName | K::ContextTable => "type",
        K::Alias => "variable",
        // `highlights.scm` marks a free-text `*` as an error, but the
        // free text's own capture, on the same span, comes first.
        K::FreeText => "string",
        K::Identifier => match parent {
            Some(K::Call) if node.prev_sibling().is_none() => {
                if is_one_of(&text(), &["rgx", "rgxi", "wld", "wldi"]) {
                    "function.builtin"
                } else {
                    "error"
                }
            }
            Some(K::Aggregate) => {
                if is_one_of(
                    &text(),
                    &["count", "min", "max", "sum", "avg", "rgx_extract"],
                ) {
                    "function.builtin"
                } else {
                    "error"
                }
            }
            Some(K::Call) => "error",
            Some(K::FieldTerm | K::List) => name_value(&text()),
            _ => return Read::Skip,
        },
        K::Number => {
            if parent == Some(K::Call) {
                "error"
            } else {
                "number"
            }
        }
        K::BareWord => match parent {
            Some(K::FieldTerm | K::List) => bare_value(&text()),
            Some(K::Call) => "error",
            _ => return Read::Skip,
        },
        K::Bound => {
            let t = text();
            if number_len(t.as_bytes()) == t.len() {
                "number"
            } else {
                "constant"
            }
        }
        K::TextWord => return Read::Skip,
        _ => return Read::Inside,
    })
}

fn token_capture(token: &SyntaxToken) -> Option<&'static str> {
    Some(match token.kind() {
        K::String => "string",
        K::Colon | K::Eq | K::Lt | K::Gt | K::Star => "operator",
        K::Pipe => "operator.pipe",
        K::LParen | K::RParen | K::LBracket | K::RBracket | K::LBrace | K::RBrace => {
            "punctuation.bracket"
        }
        K::Comma | K::Dot => "punctuation.delimiter",
        _ => return None,
    })
}

fn captures_of(root: &SyntaxNode) -> Vec<(ByteSpan, &'static str)> {
    let mut out = Vec::new();
    let mut walk = root.preorder_with_tokens();
    while let Some(event) = walk.next() {
        match event {
            WalkEvent::Enter(NodeOrToken::Node(node)) => match node_read(&node) {
                Read::Capture(capture) => {
                    out.push((span(node.text_range()), capture));
                    walk.skip_subtree();
                }
                Read::Skip => walk.skip_subtree(),
                Read::Inside => {}
            },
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
