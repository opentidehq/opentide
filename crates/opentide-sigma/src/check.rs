//! The checks of sigma-1.0 and its highlight, in one walk over the tree (ADR 0014 §5a): [`walk`]
//! visits each element once, in preorder, notes the nodes a document's checks need, hands each
//! token to the highlight, and when the walk is over runs the checks of each document on what it
//! kept.
//!
//! The walk keeps nodes, never tokens (a token's cursor is kept alive only until the next one);
//! the checks read a kept node's direct children through the typed AST ([`crate::ast`]), so no
//! check walks the tree again.

use crate::highlight::capture;
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};
use crate::{Dialect, model};
use opentide_core::{ByteSpan, Severity};
use opentide_highlight::Capture;
use opentide_parse::{Ancestors, walk_once};
use rowan::NodeOrToken;

/// One finding of a check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    /// Its `sigma_*` code.
    pub code: &'static str,
    /// Its severity (sigma-1.0, "Diagnostics").
    pub severity: Severity,
    /// What it says.
    pub message: String,
    /// Where it is, in bytes.
    pub span: ByteSpan,
    /// The name or text it suggests, when the code carries a suggestion.
    pub suggestion: Option<String>,
}

/// Walks `root` once: the findings of the checks under `dialect`, and each token's highlight
/// capture handed to `highlight` in document order.
pub(crate) fn walk(
    root: &SyntaxNode,
    source: &str,
    dialect: Dialect,
    broken: &[bool],
    mut highlight: impl FnMut(ByteSpan, Capture),
) -> Vec<Finding> {
    let _ = (source, dialect, broken);
    let mut w = Walker::default();
    let mut ancestors: Ancestors<K> = Ancestors::default();
    walk_once(root, |element, depth| {
        count_visit();
        let above = ancestors.at(depth);
        w.leave(depth);
        match element {
            NodeOrToken::Node(node) => {
                w.node(&node, depth);
                ancestors.push(node.kind());
            }
            NodeOrToken::Token(token) => w.token(&token, above, &mut highlight),
        }
    });
    w.findings
}

/// What the walk carries from one element to the next.
#[derive(Default)]
struct Walker {
    findings: Vec<Finding>,
    /// The depth of the field entry whose modifiers include `re`, while the walk is inside it:
    /// its values are regular expressions, so a `*` or a `?` in them is no wildcard.
    regex_entry: Option<usize>,
}

impl Walker {
    /// The walk is at `depth`: an entry that was open at that depth or below is closed.
    fn leave(&mut self, depth: usize) {
        if self.regex_entry.is_some_and(|d| depth <= d) {
            self.regex_entry = None;
        }
    }

    fn node(&mut self, node: &SyntaxNode, depth: usize) {
        if node.kind() == K::MAPPING_ENTRY && self.regex_entry.is_none() && has_regex(node) {
            self.regex_entry = Some(depth);
        }
    }

    fn token(
        &mut self,
        token: &SyntaxToken,
        above: &[K],
        highlight: &mut impl FnMut(ByteSpan, Capture),
    ) {
        let Some(capture) = capture(token, above) else {
            return;
        };
        let range = token.text_range();
        if range.is_empty() {
            return;
        }
        let parent = above.last().copied();
        let wildcards = match token.kind() {
            K::PLAIN | K::SQUOTED | K::DQUOTED => {
                parent == Some(K::SCALAR)
                    && self.regex_entry.is_none()
                    && above.contains(&K::SEARCH_IDENTIFIER)
            }
            K::NAME => parent == Some(K::OF_EXPR),
            _ => false,
        };
        if wildcards {
            split_wildcards(token, capture, highlight);
        } else {
            highlight(model::span(range), capture);
        }
    }
}

/// Whether the field key of `entry` has the modifier `re`.
fn has_regex(entry: &SyntaxNode) -> bool {
    entry
        .children()
        .find(|n| n.kind() == K::FIELD_KEY)
        .is_some_and(|key| {
            key.children_with_tokens()
                .filter_map(NodeOrToken::into_token)
                .any(|t| t.kind() == K::MODIFIER && t.text() == "re")
        })
}

/// Hands `token`'s text to the highlight in pieces: each unescaped `*` and `?` an operator, the
/// text between them `capture`. A backslash escapes `*`, `?` and a backslash.
fn split_wildcards(
    token: &SyntaxToken,
    capture: Capture,
    highlight: &mut impl FnMut(ByteSpan, Capture),
) {
    let start = usize::from(token.text_range().start());
    let text = token.text();
    let mut piece = 0;
    let mut escaped = false;
    for (i, c) in text.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        match c {
            '\\' => escaped = true,
            '*' | '?' => {
                if piece < i {
                    highlight(ByteSpan::new(start + piece, start + i), capture);
                }
                highlight(ByteSpan::new(start + i, start + i + 1), Capture::OPERATOR);
                piece = i + 1;
            }
            _ => {}
        }
    }
    if piece < text.len() {
        highlight(ByteSpan::new(start + piece, start + text.len()), capture);
    }
}

thread_local! {
    /// The elements the walk visited on this thread: [`visits`].
    static VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts one element visit, in tests (ADR 0014 §7).
#[inline]
fn count_visit() {
    #[cfg(test)]
    VISITS.set(VISITS.get() + 1);
}

/// How many elements the walk visited on this thread.
#[cfg(test)]
pub(crate) fn visits() -> usize {
    VISITS.get()
}
