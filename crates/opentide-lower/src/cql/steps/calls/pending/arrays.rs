//! The functions of arrays: `split()`, `splitString()`, `array:filter()`, `array:eval()`, `array:append()`,
//! `array:sort()`, `array:reduceColumn()` and `array:reduceAll()`. Which of them a call is, is proved; what each makes
//! is behind a contract that is stated under `pending_holds` and not proved. Its proof takes the entry over; the file
//! goes with the last.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::super::*;

#[verus_verify]
impl Lowerer<'_> {
    /// The functions of arrays: each is lowered, or is its box.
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
                (array_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn array_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        proof! {
            reveal_strlit("split");
            reveal_strlit("splitString");
            reveal_strlit("array:sort");
            reveal_strlit("array:reduceColumn");
            reveal_strlit("array:reduceAll");
            reveal_strlit("array:filter");
            reveal_strlit("array:eval");
            reveal_strlit("array:append");
        }
        let name = call.name.as_str();
        if name == "split" {
            self.split_entry(call, flow, at);
        } else if name == "splitString" {
            self.split_list_entry(call, flow, at);
        } else if name == "array:sort" {
            self.sort_array_entry(call, flow, at);
        } else if name == "array:reduceColumn" {
            self.reduce_column_entry(call, flow, at);
        } else if name == "array:reduceAll" {
            self.reduce_all_entry(call, flow, at);
        } else if name == "array:filter" || name == "array:eval" || name == "array:append" {
            self.array_step_entry(call, flow, at);
        } else {
            self.boxed_call(call, flow, at);
        }
    }

    /// Stated and not proved yet: `split()`.
    ///
    /// Two things keep this contract from the code. `rows::split` has the events of one
    /// event stand together, in the order of the events, and an `expand` node over rows
    /// that stand in no order is a flow of that only in any order
    /// (`flow::arrays::expands`). And a field inside an element (`a[0].b`) stays in the
    /// rows where the query does not name one, as no term can list it.
    // unproved(pending #5245): stated under `pending_holds`
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "split"@,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (array_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn split_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        self.split(call, flow, at);
    }

    /// Stated and not proved yet: `splitString()` to a list.
    // unproved(pending #5245): stated under `pending_holds`
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "splitString"@,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (array_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn split_list_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        self.split_list(call, flow, at);
    }

    /// Stated and not proved yet: `array:sort()`.
    // unproved(pending #5245): stated under `pending_holds`
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "array:sort"@,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (array_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn sort_array_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        self.sort_array(call, flow, at);
    }

    /// Stated and not proved yet: `array:reduceColumn()`.
    // unproved(pending #5245): stated under `pending_holds`
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "array:reduceColumn"@,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (array_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn reduce_column_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        self.reduce_column(call, flow, at);
    }

    /// Stated and not proved yet: `array:reduceAll()`.
    // unproved(pending #5245): stated under `pending_holds`
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "array:reduceAll"@,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (array_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn reduce_all_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        self.reduce_all(call, flow, at);
    }

    /// Stated and not proved yet: `array:filter()`, `array:eval()` and `array:append()`.
    // unproved(pending #5245): stated under `pending_holds`
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "array:filter"@ || call.name@ == "array:eval"@ || call.name@ == "array:append"@,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (array_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn array_step_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        self.array_step(call, flow, at);
    }
}
