//! Where a part of the expanded search is in the search as it is written.
//!
//! Verus: proved in #4959
//!
//! What is proved is `Expanded::source_range` and `Expanded::piece_over`
//! (`opentide-core`), which this reads into the module's own types.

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
        let (start, end) = expanded.source_range(range.0, range.1);
        ByteSpan::new(start, end)
    }

    /// The macros a range comes from, outermost first.
    pub(super) fn via(&self, range: (usize, usize)) -> Vec<Via> {
        let Some(expanded) = self.0 else {
            return Vec::new();
        };
        expanded
            .piece_over(range.0, range.1)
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
