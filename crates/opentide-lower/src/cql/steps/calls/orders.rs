//! `sort()` and `table()` whose last key is not the time of the events.
//!
//! What is proved: the events behind their nodes are those that `meaning`'s `sort_means` says.
//! `steps::sorts` proves what the nodes do where the events have what their keys compare, and
//! the time where the last key is `@timestamp` ([`sorted`], [`tabled`]). The meaning asks
//! nothing of the time ([`sorted_by`], [`tabled_by`]), and where the last key is another field
//! the two are one stage. A call whose last key is `@timestamp`, which `table()` without
//! `sortby` is, and every `head()` and `tail()` go to `sort_rest`, which is not proved yet: the
//! proofs of `steps::sorts` say nothing of an event without the time.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::*;

#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::names_given;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::orders::{
    all_compared, all_sortable, fields_given, in_any_order, keys_asked, sort_asked, sort_means,
    sorted, sorted_by, table_asked, tabled, tabled_by,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows;
use super::super::sorts::keys_written;

verus! {

/// Whether the last of the fields that a parameter names is not the time.
spec fn ends_elsewhere(args: Seq<(Text, Arg)>, parameter: Text, left_out: Text) -> bool {
    fields_given(args, parameter, left_out) matches Some(fields) && fields.len() > 0
        && fields.last() != "@timestamp"@
}

/// The keys of such a call do not end in the time.
proof fn lemma_last_key(args: Seq<(Text, Arg)>, parameter: Text, left_out: Text, by: Seq<rows::By>)
    requires
        ends_elsewhere(args, parameter, left_out),
        keys_asked(args, parameter, left_out, by),
    ensures
        by.len() > 0,
        by.last().field != "@timestamp"@,
{
    let k = by.len() - 1;
    assert(by[k] == by.last());
}

/// Where the last key is not the time, what a sort compares is all that the meaning asks.
proof fn lemma_compared(by: Seq<rows::By>, events: Events)
    requires
        by.len() > 0,
        by.last().field != "@timestamp"@,
    ensures
        all_sortable(by, events) == all_compared(by, events),
{
    if all_compared(by, events) {
        assert forall|i: int|
            0 <= i < events.len() implies crate::cql::stages::read::orders::sortable(
            by,
            #[trigger] events[i],
        ) by {
            assert(crate::cql::stages::read::orders::compared_by(by, events[i]));
        }
    }
    if all_sortable(by, events) {
        assert forall|i: int|
            0 <= i < events.len() implies crate::cql::stages::read::orders::compared_by(
            by,
            #[trigger] events[i],
        ) by {
            assert(crate::cql::stages::read::orders::sortable(by, events[i]));
        }
    }
}

proof fn lemma_sorted_by(by: Seq<rows::By>, limit: nat)
    requires
        by.len() > 0,
        by.last().field != "@timestamp"@,
    ensures
        sorted(by, limit) == sorted_by(by, limit),
{
    assert(sorted(by, limit) =~= sorted_by(by, limit)) by {
        assert forall|g: Ground, before: Events, after: Events| #[trigger]
            sorted(by, limit)(g, before, after) == sorted_by(by, limit)(g, before, after) by {
            lemma_compared(by, before);
        }
    }
}

proof fn lemma_tabled_by(fields: Seq<Text>, by: Seq<rows::By>, limit: nat)
    requires
        by.len() > 0,
        by.last().field != "@timestamp"@,
    ensures
        tabled(fields, by, limit) == tabled_by(fields, by, limit),
{
    assert(tabled(fields, by, limit) =~= tabled_by(fields, by, limit)) by {
        assert forall|g: Ground, before: Events, after: Events| #[trigger]
            tabled(fields, by, limit)(g, before, after) == tabled_by(fields, by, limit)(
                g,
                before,
                after,
            ) by {
            lemma_compared(by, before);
        }
    }
}

} // verus!

/// Whether the keys of a call may end in the time: `false` only where the last one is another
/// field.
#[verus_verify]
#[verus_spec(r =>
    ensures
        !r ==> ends_elsewhere(args_of(*call), parameter@, left_out@),
)]
fn may_end_in_time(call: &Call, parameter: &str, left_out: &str) -> bool {
    let Some(keys) = keys_written(call, parameter, left_out) else {
        return true;
    };
    if keys.is_empty() {
        return true;
    }
    let at = keys.len() - 1;
    let r = keys[at].field.as_str() == "@timestamp";
    proof! {
        let by = crate::cql::steps::sorts::keys_said(keys@);
        assert(by[at as int].field == keys@[at as int].field@);
    }
    r
}

#[verus_verify]
impl Lowerer<'_> {
    /// `sort()`, `table()`, `head()` and `tail()`: a `sort()` or `table()` whose last key is
    /// not the time as proved here, any other as yet unproved.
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
    pub(in crate::cql) fn sort_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        if !self.sort_elsewhere(call, flow, at) {
            self.sort_rest(call, flow, at);
        }
    }

    /// A `sort()` or a `table()` whose last key is not the time. Whether the call is one that
    /// is lowered; where it is not, the flow is as it was.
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
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn sort_elsewhere(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        proof_decl! {
            let ghost (query, depth, before) = (self.query@, self.depth as nat, flow.cols.layout());
            let ghost was = flow.may();
        }
        if call.name.as_str() == "sort" {
            if may_end_in_time(call, "field", "_count") || !self.lower_sort(call, flow, at) {
                return false;
            }
            flow.aggregated = true;
            proof! {
                let lost = flow.cols.kept().2;
                let (by, limit) = choose|by: Seq<rows::By>, limit: nat|
                    #![trigger sorted(by, limit)]
                    sort_asked(*call, by, limit) && limit >= 1 && flow.may() == behind(
                        was,
                        in_any_order(lost, sorted(by, limit)),
                    );
                lemma_last_key(args_of(*call), "field"@, "_count"@, by);
                lemma_sorted_by(by, limit);
                let s = in_any_order(lost, sorted_by(by, limit));
                assert(sort_means(query, before, *call, depth, s, flow.cols.layout()));
                lemma_behind_closed(was, s);
                assert(flow.may() == behind(was, s));
            }
            return true;
        }
        if call.name.as_str() == "table" {
            if may_end_in_time(call, "sortby", "@timestamp") || !self.lower_table(call, flow, at) {
                return false;
            }
            flow.aggregated = true;
            proof! {
                reveal_strlit("sort");
                reveal_strlit("table");
                assert("sort"@.len() != "table"@.len());
                let lost = flow.cols.kept().2;
                let (fields, by, limit) = choose|fields: Seq<Text>, by: Seq<rows::By>, limit: nat|
                    #![trigger tabled(fields, by, limit)]
                    table_asked(*call, fields, by, limit) && limit >= 1 && flow.may() == behind(
                        was,
                        in_any_order(lost, tabled(fields, by, limit)),
                    );
                lemma_last_key(args_of(*call), "sortby"@, "@timestamp"@, by);
                lemma_tabled_by(fields, by, limit);
                let s = in_any_order(lost, tabled_by(fields, by, limit));
                assert(sort_means(query, before, *call, depth, s, flow.cols.layout()));
                lemma_behind_closed(was, s);
                assert(flow.may() == behind(was, s));
            }
            return true;
        }
        false
    }
}
