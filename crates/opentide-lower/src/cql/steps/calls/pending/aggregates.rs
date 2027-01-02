//! The aggregate functions and `[f(), g()]`: the stages and calls that are not proved yet, each behind a contract
//! that is stated under `pending_holds` and not proved. Its family's proof takes the entries over and
//! deletes this file.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::super::*;

#[verus_verify]
impl Lowerer<'_> {
    /// Stated and not proved yet: the aggregate functions that `aggregate_entry` does not prove.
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
                (aggregate_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s)
                    && (call.name@ == "top"@ ==> gives_order(*call, s, final(flow).cols.kept().2)),
    )]
    pub(in crate::cql) fn aggregate_rest(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        match call.name.as_str() {
            "groupBy" => self.group_by(call, flow, at),
            "top" => self.top(call, flow, at),
            "sankey" => self.sankey(call, flow, at),
            "bucket" | "timeChart" => self.bucket(call, flow, at),
            "array:intersection" => self.array_intersection(call, flow, at),
            "appendAggregation" => self.append_aggregation(call, flow, at),
            _ => self.stats_step(call, flow, at),
        }
    }

    /// Stated and not proved yet: `[f(), g()]`.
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
                (stats_means(old(self).query@, old(flow).cols.layout(), functions@, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn stats_entry(&mut self, functions: &[Arg], flow: &mut Flow, at: ByteSpan) {
        self.shorthand_stats(functions, flow, at);
    }
}
