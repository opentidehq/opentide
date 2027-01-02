//! Case, match and createEvents(): the stages and calls that are not proved yet, each behind a contract
//! that is stated under `pending_holds` and not proved. Its family's proof takes the entries over and
//! deletes this file.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::super::*;

#[verus_verify]
impl Lowerer<'_> {
    /// `createEvents()`: of strings that are written out, as the first stage, it is proved
    /// ([`Lowerer::create_written`]); the rest is [`Lowerer::create_other`]'s.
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
                (create_events_means(*call, s) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn create_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        if !self.create_written(call, flow, at) {
            self.create_other(call, flow, at);
        }
    }

    /// Stated and not proved yet: `createEvents()` where [`Lowerer::create_written`] does
    /// not take it.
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
                (create_events_means(*call, s) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn create_other(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        self.create_events(call, flow, at);
    }

    /// Stated and not proved yet: a `case { }` that is not of the usual form
    /// (`steps/calls/branches.rs` proves that one).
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
                (case_means(old(self).query@, old(flow).cols.layout(), branches@, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn case_rest(
        &mut self,
        branches: &[Pipeline],
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        self.case_step(branches, flow, at);
    }

    /// Stated and not proved yet: a `match { }` that is not of the usual form
    /// (`steps/calls/branches/matches.rs` proves that one).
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
                (match_means(old(self).query@, old(flow).cols.layout(), *field, branches@, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn match_rest(
        &mut self,
        field: &Arg,
        branches: &[Matched],
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        self.match_step(field, branches, flow, at);
    }
}
