//! `sort()` and `table()`, whatever their keys are; `head()` and `tail()` are in `ends` and
//! `either`.
//!
//! What is proved: the events behind their nodes are those that `meaning`'s `sort_means` says.
//! `steps::sorts` proves what the nodes do where the events have what their keys compare
//! ([`sorted_by`], [`tabled_by`]). A call that is not lowered so is a box of it.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::*;

#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::names_given;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::kept_order::{gives_order, in_its_order};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::orders::{
    in_any_order, sort_asked, sort_means, sorted_by, table_asked, tabled_by,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows;

#[verus_verify]
impl Lowerer<'_> {
    /// `sort()`, `table()`, `head()` and `tail()`, as proved here, in `ends` and in
    /// `either`. A call that none of them lowers is a box of it.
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
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s)
                    && gives_order(*call, s, final(flow).cols.kept().2),
    )]
    pub(in crate::cql) fn sort_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        proof_decl! { let ghost was = flow.may(); }
        let sorts = call.name.as_str() == "sort" || call.name.as_str() == "table";
        let lowered = if sorts {
            self.sort_proved(call, flow, at)
        } else {
            self.ends_proved(call, flow, at) || self.ends_either(call, flow, at)
        };
        if !lowered {
            self.box_call(call, flow, at);
            proof! {
                let (name, rows, fields) = choose|name: Text, rows: BoxRows, fields: Option<Set<Text>>|
                    flow.may() == behind(was, #[trigger] left_open(name, rows, fields));
                let s = left_open(name, rows, fields);
                assert(is_box(s));
                lemma_behind_closed(was, s);
            }
        }
    }

    /// A `sort()` or a `table()`. Whether the call is one that is lowered; where it is not, the flow is as it was.
    #[verus_spec(r =>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            !r ==> *final(flow) == *old(flow),
            r ==> final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    sort_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout())
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s)
                    && gives_order(*call, s, final(flow).cols.kept().2),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn sort_proved(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        proof_decl! {
            let ghost (query, depth, before) = (self.query@, self.depth as nat, flow.cols.layout());
            let ghost was = flow.may();
        }
        if call.name.as_str() == "sort" {
            if !self.lower_sort(call, flow, at) {
                return false;
            }
            flow.aggregated = true;
            proof! {
                let lost = flow.cols.kept().2;
                let (by, limit) = choose|by: Seq<rows::By>, limit: nat|
                    #![trigger sorted_by(by, limit)]
                    sort_asked(*call, by, limit) && limit >= 1 && flow.may() == behind(
                        was,
                        in_any_order(lost, sorted_by(by, limit)),
                    );
                let s = in_any_order(lost, sorted_by(by, limit));
                assert(gives_order(*call, s, lost));
                assert(sort_means(query, before, *call, depth, s, flow.cols.layout()));
                lemma_behind_closed(was, s);
                assert(flow.may() == behind(was, s));
            }
            return true;
        }
        if call.name.as_str() == "table" {
            if !self.lower_table(call, flow, at) {
                return false;
            }
            flow.aggregated = true;
            proof! {
                reveal_strlit("sort");
                reveal_strlit("table");
                assert("sort"@.len() != "table"@.len());
                let lost = flow.cols.kept().2;
                let (fields, by, limit) = choose|fields: Seq<Text>, by: Seq<rows::By>, limit: nat|
                    #![trigger tabled_by(fields, by, limit)]
                    table_asked(*call, fields, by, limit) && limit >= 1 && flow.may() == behind(
                        was,
                        in_any_order(lost, tabled_by(fields, by, limit)),
                    );
                let s = in_any_order(lost, tabled_by(fields, by, limit));
                assert(gives_order(*call, s, lost));
                assert(sort_means(query, before, *call, depth, s, flow.cols.layout()));
                lemma_behind_closed(was, s);
                assert(flow.may() == behind(was, s));
            }
            return true;
        }
        false
    }
}
