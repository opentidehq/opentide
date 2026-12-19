//! The semantic model of a Sigma document: what the checks, the hover and the completion read
//! instead of the tree's YAML. A scalar's type and text, a field key's name and modifiers, the
//! search identifiers of a document and the references its conditions make.
//!
//! The walk of [`crate::check`] fills a document's tables as it enters the nodes (it keeps
//! the nodes it needs, never the tokens, ADR 0014 §5a); the checks then read those nodes' direct
//! children through the typed AST.

use crate::syntax::SyntaxKind as K;
use opentide_core::ByteSpan;
use rowan::TextRange;
use std::borrow::Cow;

/// The bytes of `range`.
pub(crate) fn span(range: TextRange) -> ByteSpan {
    ByteSpan::new(usize::from(range.start()), usize::from(range.end()))
}

/// The text of a quoted scalar token without its quotes, escapes read: `''` is a quote in a
/// single-quoted string; a double-quoted one reads `\\`, `\"`, `\n`, `\t`, `\xNN` and `\uNNNN`
/// (any other escape is kept as written). An unquoted token is its own text.
pub(crate) fn unquote(kind: K, text: &str) -> Cow<'_, str> {
    match kind {
        K::SQUOTED | K::UNCLOSED_QUOTED if text.starts_with('\'') => {
            let body = text.strip_prefix('\'').unwrap_or(text);
            let body = if kind == K::SQUOTED {
                body.strip_suffix('\'').unwrap_or(body)
            } else {
                body
            };
            if body.contains("''") {
                Cow::Owned(body.replace("''", "'"))
            } else {
                Cow::Borrowed(body)
            }
        }
        K::DQUOTED | K::UNCLOSED_QUOTED if text.starts_with('"') => {
            let body = text.strip_prefix('"').unwrap_or(text);
            let body = if kind == K::DQUOTED {
                body.strip_suffix('"').unwrap_or(body)
            } else {
                body
            };
            if body.contains('\\') {
                Cow::Owned(read_escapes(body))
            } else {
                Cow::Borrowed(body)
            }
        }
        _ => Cow::Borrowed(text),
    }
}

/// A double-quoted scalar's body with its escapes read.
fn read_escapes(body: &str) -> String {
    let mut out = String::with_capacity(body.len());
    let mut chars = body.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next() {
            Some('n') => out.push('\n'),
            Some('t') => out.push('\t'),
            Some('\\') => out.push('\\'),
            Some('"') => out.push('"'),
            Some(marker @ ('x' | 'u')) => {
                let width = if marker == 'x' { 2 } else { 4 };
                let rest = chars.as_str();
                let hex = rest.get(..width).unwrap_or("");
                match u32::from_str_radix(hex, 16).ok().and_then(char::from_u32) {
                    Some(decoded) if hex.len() == width => {
                        out.push(decoded);
                        chars = rest.get(width..).unwrap_or("").chars();
                    }
                    _ => {
                        out.push('\\');
                        out.push(marker);
                    }
                }
            }
            Some(other) => {
                out.push('\\');
                out.push(other);
            }
            None => out.push('\\'),
        }
    }
    out
}

/// A key's text with its quotes removed: what two keys are compared by.
pub(crate) fn key_text(text: &str) -> String {
    let kind = match text.as_bytes().first() {
        Some(b'\'') => K::SQUOTED,
        Some(b'"') => K::DQUOTED,
        _ => K::PLAIN,
    };
    unquote(kind, text).into_owned()
}
