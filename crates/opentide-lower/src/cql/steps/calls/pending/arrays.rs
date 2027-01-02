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

    /// `split()`: of an array that is one column it is proved ([`Lowerer::split_listed`]);
    /// the rest is [`Lowerer::split_other`]'s.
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
        if !self.split_listed(call, flow, at) {
            self.split_other(call, flow, at);
        }
    }

    /// Stated and not proved yet: `split()` where [`Lowerer::split_listed`] does not take it.
    ///
    /// The meaning's half is proved: a node whose runs are the pieces of its events is a
    /// flow behind `split()`'s meaning (`flow::arrays::pieces`, `lemma_split_behind`).
    /// What is missing is that the other lowered nodes have such runs (`expands_by` with
    /// `split_run`), which for an array held as fields takes the maps before and after the
    /// `expand` too. And for some events they have other runs: where the array has
    /// objects, more elements than the module reads, or no `a[0]`, the module asks the
    /// vendor, and `rows::split` states the pieces of every event. The meaning has to leave
    /// those open before the whole of `split()` can be proved.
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
    fn split_other(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        self.split(call, flow, at);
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

    /// `array:filter()`, `array:eval()` and `array:append()`: `array:append()` of an array
    /// held as fields is proved ([`Lowerer::append_fields`]), and `array:append()` and
    /// `array:filter()` of an array that is one column ([`Lowerer::append_listed`],
    /// [`Lowerer::filter_listed`]); the rest is
    /// [`Lowerer::array_step_other`]'s.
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
        if !(call.name.as_str() == "array:append"
            && (self.append_fields(call, flow, at) || self.append_listed(call, flow, at))
            || call.name.as_str() == "array:filter"
                && (self.filter_listed(call, flow, at) || self.filter_fields(call, flow, at))
            || call.name.as_str() == "array:eval" && self.eval_array(call, flow, at))
        {
            self.array_step_other(call, flow, at);
        }
    }

    /// Stated and not proved yet: `array:eval()`, and `array:filter()` and `array:append()`
    /// where [`Lowerer::filter_listed`], [`Lowerer::append_fields`] and
    /// [`Lowerer::append_listed`] do not take them.
    ///
    /// `array:filter()` of an array held as fields is not said by its meaning where the
    /// array has more elements than the module reads: the plan filters those it reads.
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
    fn array_step_other(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        self.array_step(call, flow, at);
    }
}
