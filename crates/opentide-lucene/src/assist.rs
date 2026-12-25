//! Hover and completion on a Lucene query, in each dialect, and the fields it
//! names.

use crate::syntax::SyntaxKind as K;
use crate::tree::Tree;
use crate::{Dialect, carbon_black, graylog};
use opentide_core::{CompletionItem, CompletionKind};

const SYNTAX_DOCS: &str = "https://www.elastic.co/docs/reference/query-languages/query-dsl/query-dsl-query-string-query#query-string-syntax";

/// Field names a query mentions, for completion.
pub fn fields(source: &str) -> Vec<String> {
    let tree = Tree::parse(source);
    let names: std::collections::BTreeSet<String> = tree
        .root
        .descendants()
        .filter(|n| n.kind() == K::FieldName)
        .map(|n| n.text().to_string())
        .collect();
    names.into_iter().collect()
}

const OPERATORS: &[(&str, &str)] = &[
    (
        "AND",
        "Both clauses must match. Also `&&`. Upper case only.",
    ),
    ("&&", "Same as `AND`."),
    ("OR", "Either clause matches. Also `||`. Upper case only."),
    ("||", "Same as `OR`."),
    (
        "NOT",
        "Excludes the clause that follows. Also `!`. Upper case only.",
    ),
    ("!", "Same as `NOT`."),
    ("+", "The clause must match."),
    ("-", "The clause must not match."),
    (
        "TO",
        "Range bounds: `[a TO b]` inclusive, `{a TO b}` exclusive, `*` for an open end.",
    ),
    (
        ":",
        "`field:value`. `_exists_:field` matches documents that have the field.",
    ),
];

/// Hover at byte `offset` of `source` (an LSP host converts the editor's
/// UTF-16 position once, with `opentide_core::position_to_offset`).
pub fn hover(source: &str, offset: usize) -> Option<String> {
    operator_hover(source, offset, Dialect::Elastic)
}

/// Hover on an operator of `source`, as `dialect` reads it.
fn operator_hover(source: &str, offset: usize, dialect: Dialect) -> Option<String> {
    let offset = offset.min(source.len());
    // An offset inside a character (a decoded escape) has nothing to show.
    if !source.is_char_boundary(offset) {
        return None;
    }
    let tree = Tree::parse_in(source, dialect);
    let node = tree.root().at_offset(offset)?;
    let word = node.text(source);
    if node.kind() == K::Boost {
        return Some(format!(
            "**`^`** boost\n\nRaises the clause's relevance weight.\n\n[Elastic docs]({SYNTAX_DOCS})"
        ));
    }
    if node.kind() == K::Fuzzy {
        return Some(format!(
            "**`~`** fuzzy or proximity\n\nAfter a term, edit distance; after a phrase, word slop.\n\n[Elastic docs]({SYNTAX_DOCS})"
        ));
    }
    OPERATORS
        .iter()
        .find(|(k, _)| *k == word)
        .map(|(k, d)| format!("**`{k}`** (Lucene)\n\n{d}\n\n[Elastic docs]({SYNTAX_DOCS})"))
}

/// Hover in a dialect: Carbon Black fields from its process search catalog,
/// Graylog's built-in message fields, then the operators every dialect
/// shares.
pub fn hover_dialect(source: &str, offset: usize, dialect: Dialect) -> Option<String> {
    // An offset inside a character (a decoded escape) has nothing to show.
    if !source.is_char_boundary(offset.min(source.len())) {
        return None;
    }
    if dialect == Dialect::Graylog {
        let offset = offset.min(source.len());
        let tree = Tree::parse(source);
        let mut node = tree.root().at_offset(offset);
        while let Some(n) = node {
            if n.kind() == K::FieldName {
                if let Some(docs) = graylog::field_docs(n.text(source)) {
                    return Some(docs);
                }
                break;
            }
            node = n.parent();
        }
    }
    if dialect == Dialect::CarbonBlack {
        let offset = offset.min(source.len());
        let tree = Tree::parse_in(source, dialect);
        // A field name is a `term` (or a wildcard) under `field_name`.
        let mut node = tree.root().at_offset(offset);
        while let Some(n) = node {
            if n.kind() == K::FieldName {
                if let Some(f) = carbon_black::field(n.text(source)) {
                    return Some(carbon_black::markdown(f));
                }
                break;
            }
            node = n.parent();
        }
    }
    operator_hover(source, offset, dialect)
}

/// Completion in a dialect: a Carbon Black query is offered its process
/// search fields (or a field's values), never ECS fields; a Graylog query
/// the fields it names and Graylog's built-in message fields.
pub fn completions_dialect(source: &str, offset: usize, dialect: Dialect) -> Vec<CompletionItem> {
    // An offset inside a character (a decoded escape) completes nothing.
    let Some(before) = source.get(..offset.min(source.len())) else {
        return Vec::new();
    };
    match dialect {
        Dialect::Elastic | Dialect::Esql { .. } => completions(source, offset),
        Dialect::Graylog => {
            let mut items = completions(source, offset);
            for item in graylog::completions() {
                if !items.iter().any(|i| i.label == item.label) {
                    items.push(item);
                }
            }
            items
        }
        Dialect::CarbonBlack => {
            let mut items = Vec::new();
            if before.ends_with(char::is_whitespace) && !before.trim().is_empty() {
                for kw in ["AND", "OR", "NOT"] {
                    items.push(CompletionItem::new(kw, CompletionKind::Keyword));
                }
            }
            items.extend(carbon_black::completions(before));
            items
        }
    }
}

pub fn completions(source: &str, offset: usize) -> Vec<CompletionItem> {
    // An offset inside a character (a decoded escape) completes nothing.
    let Some(before) = source.get(..offset.min(source.len())) else {
        return Vec::new();
    };
    let mut items = Vec::new();
    if before.ends_with(char::is_whitespace) && !before.trim().is_empty() {
        for kw in ["AND", "OR", "NOT"] {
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
