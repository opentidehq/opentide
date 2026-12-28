//! Case, match, saved searches and createEvents() (S-B): the stages and calls that are not proved yet, each behind a contract
//! marked TEMPORARY. Its family's proof takes the entries over and deletes this file.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::super::*;

#[verus_verify]
impl Lowerer<'_> {
    /// TEMPORARY contract: `createEvents()`.
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (create_events_means(*call, s) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn create_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        self.create_events(call, flow, at);
    }

    /// TEMPORARY contract: `case { }`.
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (case_means(old(self).query@, old(flow).cols.layout(), branches@, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn case_entry(
        &mut self,
        branches: &[Pipeline],
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        self.case_step(branches, flow, at);
    }

    /// TEMPORARY contract: `match { }`.
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (match_means(old(self).query@, old(flow).cols.layout(), *field, branches@, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn match_entry(
        &mut self,
        field: &Arg,
        branches: &[Matched],
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        self.match_step(field, branches, flow, at);
    }

    /// TEMPORARY contract: a saved search.
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (saved_means(old(self).query@, old(flow).cols.layout(), at, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn saved_entry(&mut self, at: ByteSpan, flow: &mut Flow) {
        self.saved_step(at, flow);
    }
}
