//! Joins, tables and sequences: the stages and calls that are not proved yet, each behind a contract
//! that is stated under `pending_holds` and not proved. Its family's proof takes the entries over and
//! deletes this file.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::super::*;

#[verus_verify]
impl Lowerer<'_> {
    /// Stated and not proved yet: the negated joins. Whether the call is one of them.
    // unproved(pending #5245): stated under `pending_holds`
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> negates_join(call.name@) && final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    (join_not_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn negated_entry(
        &mut self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
        written: ByteSpan,
    ) -> bool {
        match call.name.as_str() {
            "match" => self.match_table(call, flow, at, Some(written)),
            "matchAsArray" => self.match_array(call, flow, at, Some(written)),
            _ => return false,
        }
        true
    }

    /// Stated and not proved yet: the functions that read the rows in their order.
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
                (sequence_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s)
                    && passes_order(*call, s, old(flow).cols.kept().2),
    )]
    pub(in crate::cql) fn sequence_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        self.sequence_step(call, flow, at);
    }

    /// The joins and the tables: `selfJoin()` and `readFile()` in the forms that are proved,
    /// and the rest.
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
                (join_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    pub(in crate::cql) fn join_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        proof! { reveal_strlit("selfJoin"); }
        if (call.name.as_str() == "selfJoin" && self.self_join_step(call, flow, at))
            || self.read_file_step(call, flow, at)
        {
            proof! {
                let s = choose|s: Stage|
                    (join_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, flow.cols.layout()) || is_box(s))
                        && flow.may() == #[trigger] behind(old(flow).may(), s);
                assert((join_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, flow.cols.layout()) || is_box(s))
                    && flow.may() == behind(old(flow).may(), s));
            }
            return;
        }
        self.join_other(call, flow, at);
    }

    /// Stated and not proved yet: the tables, and the forms of `selfJoin()` and
    /// `readFile()` that `self_join_step` and `read_file_step` do not take.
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
                (join_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    fn join_other(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        match call.name.as_str() {
            "selfJoin" => self.self_join(call, flow, at),
            "match" => self.match_table(call, flow, at, None),
            "matchAsArray" => self.match_array(call, flow, at, None),
            _ => self.read_file(call, flow, at),
        }
    }
}
