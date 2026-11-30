//! The HighlightSpec capture of a Kibana KQL token, from its kind and the
//! node it stands in; the walk in `check.rs` hands each token here.

use crate::syntax::{SyntaxKind as K, SyntaxToken};
use regex::Regex;
use std::sync::OnceLock;

#[cfg(test)]
thread_local! {
    /// Tokens [`capture`] read on this thread: every highlight, by a walk of
    /// its own or not, reads each token there.
    pub(crate) static CAPTURES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The HighlightSpec capture of each token: the tree-sitter highlight query
/// (`highlights/queries/kuery/highlights.scm`) as a match on kinds.
#[expect(
    clippy::expect_used,
    reason = "regex literals: an invalid pattern fails every test that reaches it"
)]
pub(crate) fn capture(token: &SyntaxToken) -> Option<&'static str> {
    #[cfg(test)]
    CAPTURES.set(CAPTURES.get() + 1);
    static NUMBER: OnceLock<Regex> = OnceLock::new();
    let in_field = |levels: usize| {
        token
            .parent_ancestors()
            .nth(levels)
            .is_some_and(|n| n.kind() == K::Field)
    };
    Some(match token.kind() {
        K::Word
            if token
                .parent()
                .is_some_and(|p| p.kind() == K::UnquotedLiteral)
                && in_field(1) =>
        {
            "property"
        }
        K::QuotedString if in_field(0) => "property",
        K::Word => {
            let t = token.text();
            let number =
                NUMBER.get_or_init(|| Regex::new(r"^-?[0-9]+(\.[0-9]+)?$").expect("regex"));
            if t.eq_ignore_ascii_case("true") || t.eq_ignore_ascii_case("false") {
                "boolean"
            } else if t.eq_ignore_ascii_case("null") {
                "constant"
            } else if number.is_match(t) {
                "number"
            } else {
                "string"
            }
        }
        K::QuotedString => "string",
        K::OrKw | K::AndKw | K::NotKw => "keyword",
        K::Colon | K::Lt | K::Lte | K::Gt | K::Gte => "operator",
        K::LParen | K::RParen | K::LBrace | K::RBrace => "punctuation.bracket",
        _ => return None,
    })
}
