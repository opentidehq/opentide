//! Hover and completion, from the tokens before the cursor and the catalogue.
//!
//! Verus: out of scope (rule 1): editor suggestions

use crate::catalog::{Catalog, EventType, Lookup};
use crate::check::unquote;
use crate::lexer::lex;
use crate::parser::CLAUSES;
use crate::syntax::SyntaxKind as K;
use opentide_core::{CompletionItem, CompletionKind};
use std::collections::BTreeMap;

/// The significant tokens of `source`, each its kind, start and text.
fn tokens(source: &str) -> Vec<(K, usize, &str)> {
    lex(source)
        .into_iter()
        .filter_map(|l| {
            let kind = K::from_raw(l.kind);
            let start = usize::from(l.range.start());
            let text = source.get(start..usize::from(l.range.end()))?;
            (kind != K::WHITESPACE).then_some((kind, start, text))
        })
        .collect()
}

/// The event types the query names in `from`, or all of the catalogue's.
fn scope<'c>(tokens: &[(K, usize, &str)], catalog: &'c Catalog) -> Vec<&'c EventType> {
    let named = tokens
        .windows(3)
        .find(|w| w[0].2.eq_ignore_ascii_case("event_type") && w[1].0 == K::EQ)
        .and_then(|w| catalog.event_type(&unquote(w[2].2)));
    match named {
        Some(event) => vec![event],
        None => catalog.data().event_types.iter().collect(),
    }
}

/// Markdown about the key at byte `offset`.
#[must_use]
pub fn hover(source: &str, offset: usize, catalog: Option<&Catalog>) -> Option<String> {
    let catalog = catalog?;
    let tokens = tokens(source);
    let &(_, _, text) = tokens.iter().find(|(kind, start, text)| {
        matches!(kind, K::WORD | K::STRING) && *start <= offset && offset < start + text.len()
    })?;
    let name = unquote(text);
    let key = scope(&tokens, catalog)
        .into_iter()
        .find_map(|e| match e.lookup(&name) {
            Lookup::Known(keys) => keys.first().copied(),
            _ => None,
        })?;
    let mut out = format!("`{}` ({:?})", key.path, key.kind);
    if !key.description.is_empty() {
        out.push_str("\n\n");
        out.push_str(&key.description);
    }
    if !key.values.is_empty() {
        out.push_str("\n\nValues: ");
        out.push_str(&key.values.join(", "));
    }
    Some(out)
}

/// What can stand at byte `offset`: event types, keys, a key's values, or clause names.
#[must_use]
pub fn completions(source: &str, offset: usize, catalog: Option<&Catalog>) -> Vec<CompletionItem> {
    let all = tokens(source);
    let mut before: Vec<(K, usize, &str)> = all
        .iter()
        .copied()
        .take_while(|(_, start, _)| *start < offset)
        .collect();
    // The word being typed is not context.
    if before
        .last()
        .is_some_and(|(k, start, text)| *k == K::WORD && start + text.len() >= offset)
    {
        before.pop();
    }
    let depth = before.iter().fold(0_usize, |d, (k, _, _)| match k {
        K::L_PAREN => d + 1,
        K::R_PAREN => d.saturating_sub(1),
        _ => d,
    });
    if depth == 0 {
        return CLAUSES
            .iter()
            .map(|(name, _, _)| CompletionItem::new(*name, CompletionKind::Keyword))
            .collect();
    }
    let Some(catalog) = catalog else {
        return Vec::new();
    };
    let last = before.last().map(|(k, _, _)| *k);
    let back = |n: usize| before.len().checked_sub(n).and_then(|i| before.get(i));
    if last == Some(K::EQ) && back(2).is_some_and(|t| t.2.eq_ignore_ascii_case("event_type")) {
        return catalog
            .event_type_names()
            .map(|n| CompletionItem::new(n, CompletionKind::Value))
            .collect();
    }
    let events = scope(&all, catalog);
    if matches!(last, Some(K::EQ | K::NEQ)) {
        let Some(&(_, _, key)) = back(2) else {
            return Vec::new();
        };
        let name = unquote(key);
        let mut values = Vec::new();
        for event in events {
            if let Lookup::Known(keys) = event.lookup(&name) {
                values.extend(keys.iter().flat_map(|k| k.values.iter()));
            }
        }
        values.sort_unstable();
        values.dedup();
        return values
            .into_iter()
            .map(|v| CompletionItem::new(v.as_str(), CompletionKind::Value))
            .collect();
    }
    let keys: BTreeMap<&str, &str> = events
        .into_iter()
        .flat_map(|e| &e.keys)
        .map(|k| (k.path.as_str(), k.description.as_str()))
        .collect();
    keys.into_iter()
        .map(|(path, docs)| CompletionItem::new(path, CompletionKind::Property).with_docs(docs))
        .collect()
}
