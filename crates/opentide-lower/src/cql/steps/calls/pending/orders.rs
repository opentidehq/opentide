//! `head()` and `tail()` where `steps/calls/ends.rs` does not prove them: behind a contract that
//! is stated under `pending_holds` and not proved.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::super::*;

#[verus_verify]
impl Lowerer<'_> {
    /// Stated and not proved yet: `head()` and `tail()` where a stage changed the rows or
    /// assigned `@timestamp`, so that the columns do not say where each row has its time.
    ///
    /// The node orders by one column, and the meaning goes event by event: by `@timestamp`,
    /// and by `@ingesttimestamp` where an event has none (`meaning`'s `ended`). The two
    /// agree where each event that has `@ingesttimestamp` has `@timestamp` too. That is a
    /// fact about the events, which a `Layout` does not say: `events_timed` holds of
    /// unchanged rows only, and of an assigned `@timestamp` no column says that it is there.
    /// An assignment does not take the time away ("if f already existed as a field on the
    /// event and expr did not yield any result, then f is unchanged", functions-eval), so a
    /// proof needs the flow to carry that fact, or the node to order by a column that holds
    /// the first of the two that is there.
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
                (sort_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn ends_rest(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        if self.lower_ends(call, flow, at) {
            flow.aggregated = true;
            return;
        }
        self.box_call(call, flow, at);
    }
}
