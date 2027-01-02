//! Where a part of the expanded search is in the search as it is written.
//!
//! Verus: proved in #4959
//!
//! What is proved is `Expanded::source_range` and `Expanded::piece_over`
//! (`opentide-core`), which this reads into the module's own types.

use opentide_core::ByteSpan;
use opentide_core::splunk_macros::Expanded;
use vstd::prelude::*;

use crate::form::Via;

/// The places of a search whose macros are expanded.
#[verus_verify]
pub(super) struct Places<'e>(pub(super) Option<&'e Expanded>);

#[verus_verify]
impl Places<'_> {
    /// Where the search writes a range of the expanded text: for a part of a
    /// macro's definition, its outermost call.
    #[verus_spec(r =>
        ensures
            self.0 is None ==> r.start == range.0 && r.end == range.1,
    )]
    pub(super) fn span(&self, range: (usize, usize)) -> ByteSpan {
        let Some(expanded) = self.0 else {
            return ByteSpan {
                start: range.0,
                end: range.1,
            };
        };
        let (start, end) = expanded.source_range(range.0, range.1);
        ByteSpan { start, end }
    }

    /// The macros a range comes from, outermost first.
    #[verus_spec(r =>
        ensures
            self.0 is None ==> r@.len() == 0,
    )]
    pub(super) fn via(&self, range: (usize, usize)) -> Vec<Via> {
        let Some(expanded) = self.0 else {
            return Vec::new();
        };
        let mut out = Vec::new();
        let Some(piece) = expanded.piece_over(range.0, range.1) else {
            return out;
        };
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= piece.chain.len(),
            decreases piece.chain.len() - i,
        ))]
        while i < piece.chain.len() {
            let name = &piece.chain[i];
            let mut definition = "macro::".to_owned();
            definition.push_str(name);
            out.push(Via {
                name: name.clone(),
                at: Some(ByteSpan {
                    start: piece.call.start,
                    end: piece.call.end,
                }),
                definition,
            });
            i += 1;
        }
        out
    }
}
