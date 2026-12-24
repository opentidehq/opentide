//! Where a part of the expanded search is in the search as it is written.
//!
//! Verus: pending #4959

use opentide_core::ByteSpan;
use opentide_core::splunk_macros::Expanded;

use crate::form::Via;

/// The places of a search whose macros are expanded.
pub(super) struct Places<'e>(pub(super) Option<&'e Expanded>);

impl Places<'_> {
    /// Where the search writes a range of the expanded text: for a part of a
    /// macro's definition, its outermost call.
    pub(super) fn span(&self, range: (usize, usize)) -> ByteSpan {
        let Some(expanded) = self.0 else {
            return ByteSpan::new(range.0, range.1);
        };
        let call = |at: usize| {
            expanded
                .pieces
                .iter()
                .find(|p| p.chain.len() == 1 && p.range.start < at && at < p.range.end)
        };
        let start = expanded.source_offset(range.0);
        let end =
            call(range.1).map_or_else(|| expanded.source_offset(range.1), |piece| piece.call.end);
        ByteSpan::new(start, end.max(start))
    }

    /// The macros a range comes from, outermost first.
    pub(super) fn via(&self, range: (usize, usize)) -> Vec<Via> {
        let Some(expanded) = self.0 else {
            return Vec::new();
        };
        let inside = |p: &&opentide_core::splunk_macros::Piece| {
            p.range.start <= range.0 && range.1 <= p.range.end && !p.range.is_empty()
        };
        expanded
            .pieces
            .iter()
            .filter(inside)
            .max_by_key(|p| p.chain.len())
            .map(|piece| {
                piece
                    .chain
                    .iter()
                    .map(|name| Via {
                        name: name.clone(),
                        at: Some(ByteSpan::new(piece.call.start, piece.call.end)),
                        definition: format!("macro::{name}"),
                    })
                    .collect()
            })
            .unwrap_or_default()
    }
}
