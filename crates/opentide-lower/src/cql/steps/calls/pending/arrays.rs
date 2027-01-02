//! The functions of arrays: `split()`, `splitString()`, `array:filter()`, `array:eval()`, `array:append()`,
//! `array:sort()`, `array:reduceColumn()` and `array:reduceAll()`. Which of them a call is, is proved; what each makes
//! is behind a contract that is stated under `pending_holds` and not proved. Its proof takes the entry over; the file
//! goes with the last.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[cfg(verus_keep_ghost)]
use super::super::super::super::flow::each_by;
#[cfg(verus_keep_ghost)]
use super::super::super::super::lemma_list_columns_of;
#[cfg(verus_keep_ghost)]
use super::super::super::super::stages::arrays::sort_args;
#[cfg(verus_keep_ghost)]
use super::super::super::super::stages::arrays::{array_sort_means, sort_does};
use super::super::sort_asked::{Sorting, sort_asked};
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
    /// `expand` too. Where an array has more elements than the module reads, the meaning
    /// states LogScale's answer (`asked_run`). For an array with objects or without `a[0]`
    /// the module asks the vendor too, and `rows::split` still states the pieces of every
    /// event: the meaning has to leave those open before the whole of `split()` can be
    /// proved.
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

    /// `array:sort()`: any other form than the page's is a box, and that is proved; what
    /// the page's form gives is [`Lowerer::sort_other`]'s.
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
        let Some(asked) = sort_asked(call) else {
            self.boxed_call(call, flow, at);
            return;
        };
        proof! {
            lemma_list_columns_of(flow.cols.lists.of(), asked.name@);
            lemma_list_columns_of(flow.cols.lists.of(), asked.out@);
        }
        // The texts of one column sorted into itself, or into another, are proved.
        if asked.number
            || !flow.cols.lists.contains(&asked.name)
            || !flow.cols.lists.contains(&asked.out)
        {
            self.sort_other(call, asked, flow, at);
            return;
        }
        proof_decl! {
            let ghost (query, depth, layout) = (self.query@, self.depth as nat, flow.cols.layout());
        }
        if asked.out == asked.name {
            proof_with! { Ghost(call.at) }
            self.sort_itself(&asked.name, asked.order, flow, at);
        } else {
            proof_with! { Ghost(call.at) }
            self.sort_into(&asked.name, &asked.out, asked.order, flow, at);
        }
        proof! {
            let (name, out) = (asked.name@, asked.out@);
            let s = each_by(sort_does(query, layout, name, false, asked.order is Desc, out, call.at));
            reveal_strlit("split");
            reveal_strlit("splitString");
            reveal_strlit("array:filter");
            reveal_strlit("array:eval");
            reveal_strlit("array:append");
            reveal_strlit("array:sort");
            assert("split"@.len() != "array:sort"@.len());
            assert("splitString"@.len() != "array:sort"@.len());
            assert("array:filter"@.len() != "array:sort"@.len());
            assert("array:eval"@[6] != "array:sort"@[6]);
            assert("array:append"@.len() != "array:sort"@.len());
            assert(array_sort_means(query, layout, *call, s));
            assert(array_means(query, layout, *call, depth, s, flow.cols.layout()));
        }
    }

    /// Stated and not proved yet: `array:sort()` of the form that
    /// [`sort_asked`](super::super::sort_asked::sort_asked) reads.
    ///
    /// Its term of a sort of texts is built and read
    /// ([`Lowerer::sorted_texts`]); what it is worth is not proved, nor are the writes.
    // unproved(pending #5245): stated under `pending_holds`
    #[verus_verify(external_body)]
    #[verus_spec(
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "array:sort"@,
            sort_args(*call) == Some((asked.name@, asked.number, asked.order is Desc, asked.out@)),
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
    fn sort_other(&mut self, call: &Call, asked: Sorting, flow: &mut Flow, at: ByteSpan) {
        self.sort_array(call, asked, flow, at);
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

    /// `array:filter()`, `array:eval()` and `array:append()`. Proved are `array:append()` of
    /// an array held as fields ([`Lowerer::append_fields`]) or as one column
    /// ([`Lowerer::append_listed`]), `array:filter()` in place, with a `var`
    /// ([`Lowerer::filter_listed`], [`Lowerer::filter_fields`]), and `array:eval()` in place
    /// ([`Lowerer::eval_array`]). The rest is [`Lowerer::array_step_other`]'s.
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

    /// Stated and not proved yet: `array:filter()` and `array:eval()` into another array than
    /// the one read, and what else the proved functions of [`Lowerer::array_step_entry`] do
    /// not take. Of an array held as fields with more elements than the module reads, the
    /// plan asks LogScale.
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
