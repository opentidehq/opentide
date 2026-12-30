//! Correlate(): the stages and calls that are not proved yet, each behind a contract
//! that is stated under `pending_holds` and not proved. Its family's proof takes the entries over and
//! deletes this file.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::super::*;

#[verus_verify]
impl Lowerer<'_> {
    /// Stated and not proved yet: `correlate()`.
    // unproved(pending #5245): stated under `pending_holds`
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (correlate_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn correlate_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        self.correlate(call, flow, at);
    }
}
