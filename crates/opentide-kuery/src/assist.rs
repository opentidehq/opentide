//! Hover and completion on a Kibana KQL query, and the fields it names.

use crate::check::text;
use crate::parser;
use crate::syntax::SyntaxKind as K;
use opentide_core::{CompletionItem, CompletionKind};
use rowan::{NodeOrToken, TextRange, TextSize};

const KQL_DOCS: &str = "https://www.elastic.co/docs/reference/query-languages/kql";

/// Field names a query mentions, for completion and for Tide checks.
pub fn fields(source: &str) -> Vec<String> {
    let parsed = parser::parse_memo(source);
    let root = &parsed.0;
    let names: std::collections::BTreeSet<String> = root
        .descendants()
        .filter(|n| n.kind() == K::Field)
        .filter_map(|n| crate::ecs::field_text(&n, source).map(|(name, _)| name.into_owned()))
        .collect();
    names.into_iter().collect()
}

const OPERATORS: &[(&str, &str)] = &[
    (
        "and",
        "Both clauses must match. Case-insensitive; binds tighter than `or`.",
    ),
    ("or", "Either clause matches. Case-insensitive."),
    ("not", "Negates the clause that follows. Case-insensitive."),
    (
        ":",
        "`field:value` matches a value; `field:*` matches documents that have the field; `field:{ ... }` queries a nested field.",
    ),
    ("<", "Range: less than."),
    ("<=", "Range: less than or equal."),
    (">", "Range: greater than."),
    (">=", "Range: greater than or equal."),
];

/// Hover at byte `offset` of `source` (an LSP host converts the editor's
/// UTF-16 position once, with `opentide_core::position_to_offset`).
pub fn hover(source: &str, offset: usize) -> Option<String> {
    let offset = offset.min(source.len());
    // An offset inside a character (a decoded escape) has nothing to show.
    if !source.is_char_boundary(offset) {
        return None;
    }
    let (root, _) = parser::parse(source, false);
    // The token under the cursor (the one that starts there at a boundary),
    // else the smallest node around it.
    let at = TextSize::from(u32::try_from(offset).ok()?);
    // As tree-sitter's root: from the first token to the end of the text.
    let first = root
        .descendants_with_tokens()
        .find(|e| e.as_token().is_some_and(|t| t.kind() != K::Whitespace));
    let end = root.text_range().end();
    let mut range = TextRange::new(first.map_or(end, |f| f.text_range().start()), end);
    let mut node = root;
    loop {
        let inner = node
            .children_with_tokens()
            .filter(|e| e.kind() != K::Whitespace)
            .find(|e| e.text_range().start() <= at && at < e.text_range().end());
        match inner {
            Some(NodeOrToken::Node(n)) => {
                range = n.text_range();
                node = n;
            }
            Some(NodeOrToken::Token(t)) => {
                range = t.text_range();
                break;
            }
            None => break,
        }
    }
    let word = text(range, source).to_ascii_lowercase();
    OPERATORS
        .iter()
        .find(|(k, _)| *k == word)
        .map(|(k, d)| format!("**`{k}`** (KQL)\n\n{d}\n\n[Elastic docs]({KQL_DOCS})"))
}

/// The completions at byte `offset` of `source`.
pub fn completions(source: &str, offset: usize) -> Vec<CompletionItem> {
    // An offset inside a character (a decoded escape) completes nothing.
    let Some(before) = source.get(..offset.min(source.len())) else {
        return Vec::new();
    };
    let mut items = Vec::new();
    let after_value = before
        .trim_end()
        .chars()
        .last()
        .is_some_and(|c| !matches!(c, ':' | '(' | '{' | '<' | '>' | '='));
    if after_value && before.ends_with(char::is_whitespace) {
        for kw in ["and", "or", "not"] {
            items.push(CompletionItem::new(kw, CompletionKind::Keyword));
        }
    }
    items.extend(
        fields(source)
            .into_iter()
            .map(|f| CompletionItem::new(f, CompletionKind::Property)),
    );
    items
}
