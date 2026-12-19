//! Hover and completion over the catalogues (sigma-1.0). Sigma has no function calls, so there
//! is no signature help.

use crate::Dialect;
use crate::catalog::{Document, Spec};
use opentide_core::CompletionItem;

/// The hover at byte `offset` of `source`, in Markdown.
#[must_use]
pub fn hover(source: &str, offset: usize, dialect: Dialect) -> Option<String> {
    let _ = (source, offset, dialect);
    None
}

/// The completions at byte `offset` of `source`.
#[must_use]
pub fn completions(source: &str, offset: usize, dialect: Dialect) -> Vec<CompletionItem> {
    let _ = (source, offset, dialect);
    Spec::cached()
        .top_level(Document::Detection)
        .map(|a| {
            let mut item = CompletionItem::new(a.path.clone(), "property");
            item.documentation = Some(a.summary.clone());
            item
        })
        .collect()
}
