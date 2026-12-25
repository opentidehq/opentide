//! The highlight capture of each leaf of the tree-sitter tree, from its kind
//! and the node it stands in, and the highlight of the leaves the walk of
//! [`crate::check`] hands over.

use crate::catalog::Catalog;
use crate::check::gates::{SyntaxElement, element_span};
use crate::embedded::InnerTokens;
use crate::syntax::SyntaxKind as K;
use crate::tree::{node_name, parent_of, token_name};
#[cfg(test)]
use crate::{check::gates, tree};
use opentide_core::ByteSpan;
use opentide_highlight::{HighlightSpec, HighlightToken, tokens_from_spans};
use rowan::NodeOrToken;
use std::sync::OnceLock;

/// The highlight of the tree-sitter leaves `leaves` ([`walk`](crate::check::walk)): a string
/// that holds a query has the tokens of `inner`, the query's.
pub(crate) fn highlight_leaves(
    spec: &HighlightSpec,
    leaves: Vec<SyntaxElement>,
    source: &str,
    catalog: &Catalog,
    inner: &InnerTokens,
) -> Vec<HighlightToken> {
    let mut spans: Vec<(ByteSpan, String)> = Vec::new();
    for element in leaves {
        let span = element_span(&element);
        if span.end <= span.start {
            continue;
        }
        if let Some(tokens) = inner.get(&span.start) {
            spans.extend_from_slice(tokens);
            continue;
        }
        let Some(capture) = capture(&element) else {
            continue;
        };
        let capture = if capture == "function"
            && catalog
                .function(source.get(span.start..span.end).unwrap_or(""))
                .is_some()
        {
            "function.builtin"
        } else {
            capture
        };
        spans.push((span, capture.to_string()));
    }
    let refs: Vec<(ByteSpan, &str)> = spans.iter().map(|(s, c)| (*s, c.as_str())).collect();
    tokens_from_spans(spec, source, &refs).unwrap_or_default()
}

#[cfg(test)]
pub(crate) fn highlight(
    spec: &HighlightSpec,
    tree: &tree::Tree,
    source: &str,
    catalog: &Catalog,
) -> Vec<HighlightToken> {
    let mut spans: Vec<(ByteSpan, String)> = Vec::new();
    // The tree-sitter tree's leaves in document order: tokens, comments,
    // one-token nodes.
    let mut stack = vec![NodeOrToken::Node(tree.syntax.clone())];
    while let Some(element) = stack.pop() {
        if let NodeOrToken::Node(node) = &element {
            let kids = gates::children_of(node);
            if !kids.is_empty() {
                stack.extend(kids.into_iter().rev());
                continue;
            }
        }
        let span = element_span(&element);
        if span.end <= span.start {
            continue;
        }
        let Some(capture) = capture(&element) else {
            continue;
        };
        let capture = if capture == "function"
            && catalog
                .function(source.get(span.start..span.end).unwrap_or(""))
                .is_some()
        {
            "function.builtin"
        } else {
            capture
        };
        spans.push((span, capture.to_string()));
    }
    let refs: Vec<(ByteSpan, &str)> = spans.iter().map(|(s, c)| (*s, c.as_str())).collect();
    tokens_from_spans(spec, source, &refs).unwrap_or_default()
}

/// The highlight capture of a leaf, by the patterns of `highlights.scm` in
/// their order (first wins): what `capture(token, parent)` becomes on the rowan tree.
/// The capture of each keyword and symbol of the highlight table, by text:
/// built once (a scan of the table per token was a tenth of a long query's
/// analysis).
fn keyword_captures() -> &'static std::collections::HashMap<&'static str, &'static str> {
    static CAPTURES: OnceLock<std::collections::HashMap<&'static str, &'static str>> =
        OnceLock::new();
    CAPTURES.get_or_init(|| {
        let mut captures = std::collections::HashMap::new();
        for (token, capture) in
            opentide_highlight::keywords(opentide_core::LanguageId::Esql).unwrap_or_default()
        {
            // The table's first row for a text wins, as the scan's did.
            captures.entry(*token).or_insert(capture.name());
        }
        captures
    })
}

#[cfg(test)]
thread_local! {
    /// Elements [`capture`] read on this thread: every highlight, by a walk
    /// of its own or not, reads each leaf there.
    pub(crate) static CAPTURES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The highlight capture of a leaf of the tree-sitter tree (a token, a comment, a
/// one-token node), by the patterns of `highlights.scm` in their order
/// (first wins).
pub(crate) fn capture(element: &SyntaxElement) -> Option<&'static str> {
    #[cfg(test)]
    CAPTURES.set(CAPTURES.get() + 1);
    let node = match element {
        NodeOrToken::Token(t) if t.kind() == K::COMMENT => return Some("comment"),
        NodeOrToken::Token(t) => {
            return keyword_captures()
                .get(token_name(t.kind(), t.text()))
                .copied();
        }
        NodeOrToken::Node(n) => n,
    };
    let kind = node_name(node.kind());
    let parent_node = parent_of(element);
    let parent = parent_node.as_ref().map(|p| node_name(p.kind()));
    // The first node of the parent: a call's or an option's name.
    let first = || {
        parent_node
            .as_ref()
            .and_then(|p| p.children().next())
            .as_ref()
            == Some(node)
    };
    // FUSE's method: its first node, before `KEY`, `GROUP` or `SCORE`.
    let method = || {
        parent_node.as_ref().is_some_and(|p| {
            let parts = crate::check::gates::parts(p);
            let at = parts.iter().position(|e| e.as_node().is_some());
            at.is_some_and(|at| {
                parts[at].as_node() == Some(node)
                    && !parts[..at]
                        .iter()
                        .any(|e| matches!(e.kind(), K::KEY_KW | K::GROUP_KW | K::SCORE_KW))
            })
        })
    };
    let capture = match kind {
        "command_name" if parent == Some("unknown_command") => "error",
        "identifier" | "parameter" if parent == Some("function_call") && first() => "function",
        "identifier" | "quoted_identifier" if parent == Some("type_name") => "type",
        "time_unit" if parent == Some("qualified_interval") => "constant",
        "index_name" | "cluster" => "type",
        "selector" | "metadata_field" => "constant",
        "policy_name" if parent == Some("enrich_policy") => "type",
        "enrich_mode" if parent == Some("enrich_policy") => "constant",
        "identifier" if parent == Some("command_option") && first() => "keyword",
        "identifier" if parent == Some("fuse_command") && method() => "constant",
        "star" => "operator",
        "promql_text" | "unknown_text" => "string",
        "identifier" | "quoted_identifier" if parent == Some("qualified_name") => "property",
        "id_pattern" | "quoted_identifier" if parent == Some("name_pattern") => "property",
        "identifier" | "quoted_identifier" => "variable",
        "string" => "string",
        "number" => "number",
        "boolean" => "boolean",
        "null" | "parameter" => "constant",
        _ => return None,
    };
    Some(capture)
}
