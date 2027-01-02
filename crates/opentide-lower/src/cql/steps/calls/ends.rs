//! `head()` and `tail()` of the events of a search.
//!
//! "@timestamp ... If not available, the @ingesttimestamp field is used instead"
//! (functions-tail), event by event: `meaning`'s `ended` says so. The module orders by one
//! column. It is proved to be what the meaning says where every row has its time in that
//! column, which the columns say while the rows are still the events of the search
//! ([`dated_by_columns`]): `@timestamp` where no stage assigned it, and `@ingesttimestamp`
//! where a stage took the time away. So is the box, of `tail(0)` and of a call that no column
//! orders. Where a stage changed the rows (`split()`, `select()`) or assigned either time,
//! `either` orders by a column that holds the first of the two times: rows that the query
//! writes (`createEvents()`) have neither of their own.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::*;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::lemma_seen;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sort_nodes::lemma_weaker;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sort_page::lemma_millis;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{
    May, Shape, a_time, arranged, event_of, events, fit, flows, in_turn, sits,
};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{column_of, last_open, millis};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::kept_order::{gives_order, in_its_order};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::orders::{
    all_dated, dated, ended, ends_asked, gone_by, headed, in_any_order, least_limit, plain,
    sort_means, tailed,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::there;
#[cfg(verus_keep_ghost)]
use super::super::super::{lemma_columns_of, lemma_no_list_is};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Names, table_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, one, value_at};

verus! {

/// Whether the columns of a flow say where each of its rows has its time: in the event's own
/// `@timestamp`, or, where a stage took that away, in its own `@ingesttimestamp`.
pub(super) open spec fn dated_by_columns(cols: Layout) -> bool {
    &&& !cols.changed
    &&& !cols.made.contains(column_of("@timestamp"@))
    &&& !cols.lists.contains(column_of("@timestamp"@))
    &&& !cols.lists.contains(column_of("@ingesttimestamp"@))
    &&& !cols.made.contains(column_of("@ingesttimestamp"@))
}

/// Then each sound row has it there, as a value that a sort compares.
proof fn lemma_row_dated(g: Ground, query: Text, cols: Layout, row: Record)
    requires
        dated_by_columns(cols),
        sound(g, query, cols, row),
    ensures
        gone_by(cols) is Some,
        dated(gone_by(cols)->0, event_of(g, query, cols, row)),
{
    reveal_strlit("@timestamp");
    reveal_strlit("@ingesttimestamp");
    reveal_with_fuel(last_open, 18);
    assert(last_open("@timestamp"@) == -1);
    assert(last_open("@ingesttimestamp"@) == -1);
    assert(column_of("@timestamp"@) == "@timestamp"@);
    assert(column_of("@ingesttimestamp"@) == "@ingesttimestamp"@);
    assert("@timestamp"@.len() != "@ingesttimestamp"@.len());
    lemma_seen(g, query, cols, row);
    let e = event_of(g, query, cols, row);
    assert(e("@timestamp"@) == crate::cql::flow::layouts::seen(cols, row, "@timestamp"@));
    assert(e("@ingesttimestamp"@) == crate::cql::flow::layouts::seen(
        cols,
        row,
        "@ingesttimestamp"@,
    ));
    if cols.no_time {
        lemma_millis_compared(one(value_at(row, "$arrived"@)));
    } else {
        lemma_millis_compared(one(value_at(row, "$time"@)));
    }
}

/// The milliseconds of a timestamp's time are a number that a sort compares, and of no time
/// nothing.
proof fn lemma_millis_compared(time: Value)
    requires
        a_time(time),
    ensures
        plain(millis(time)),
        there(millis(time)) == !(time is Missing),
{
    lemma_millis(time);
}

/// What a flow may have given, held to rows that have their time in one column.
spec fn dated_may(may: May, field: Text) -> May {
    |g: Ground, after: Events| may(g, after) && all_dated(field, after)
}

/// A flow whose rows are all dated so may be told of dated events alone.
proof fn lemma_told_dated(j: formal::Json, names: Names, s: Shape, may: May)
    requires
        flows(j, names, s, may),
        dated_by_columns(s.cols),
    ensures
        gone_by(s.cols) is Some,
        flows(j, names, s, dated_may(may, gone_by(s.cols)->0)),
{
    let field = gone_by(s.cols)->0;
    let more = dated_may(may, field);
    assert forall|g: Ground, rows: Table| #[trigger] sits(g, s, may, rows) implies sits(
        g,
        s,
        more,
        rows,
    ) by {
        assert forall|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order) implies more(
            g,
            arranged(events(g, s, rows), order),
        ) by {
            let after = arranged(events(g, s, rows), order);
            assert forall|i: int| 0 <= i < after.len() implies dated(
                field,
                #[trigger] after[i],
            ) by {
                let k = order[i];
                assert(0 <= k < rows.len());
                assert(fit(g, s, rows[k].row));
                lemma_row_dated(g, s.query, s.cols, rows[k].row);
                assert(after[i] == event_of(g, s.query, s.cols, rows[k].row));
            }
        }
    }
    reveal(table_of);
}

/// Of dated events, what a sort by that column gives is what `head()` and `tail()` mean.
proof fn lemma_ended(
    may: May,
    field: Text,
    newest: bool,
    limit: nat,
    lost: bool,
    g: Ground,
    after: Events,
)
    requires
        behind(
            dated_may(may, field),
            in_any_order(
                lost,
                if newest {
                    tailed(field, limit)
                } else {
                    headed(field, limit)
                },
            ),
        )(g, after),
    ensures
        behind(may, in_any_order(lost, ended(newest, limit)))(g, after),
{
    let had = if newest {
        tailed(field, limit)
    } else {
        headed(field, limit)
    };
    let (before, made) = choose|before: Events, made: Events| #[trigger]
        dated_may(may, field)(g, before) && #[trigger] in_any_order(lost, had)(g, before, made)
            && all_alike(made, after);
    assert(may(g, before) && all_dated(field, before));
    assert forall|some: Events| #[trigger] had(g, before, some) implies ended(newest, limit)(
        g,
        before,
        some,
    ) by {}
    assert(in_any_order(lost, ended(newest, limit))(g, before, made)) by {
        if lost {
            let (some, order) = choose|some: Events, order: Seq<int>|
                {
                    &&& #[trigger] had(g, before, some)
                    &&& #[trigger] is_order(order, some.len())
                    &&& made == arranged(some, order)
                };
            assert(ended(newest, limit)(g, before, some) && is_order(order, some.len()));
        }
    }
}

} // verus!

/// Whether the columns say where each row has its time.
#[verus_spec(r =>
    ensures
        r == dated_by_columns(cols.layout()),
)]
fn dates_by_columns(cols: &Columns) -> bool {
    proof! {
        lemma_columns_of(cols.made.of(), "@timestamp"@);
        lemma_columns_of(cols.made.of(), "@ingesttimestamp"@);
        reveal_strlit("@timestamp");
        reveal_strlit("@ingesttimestamp");
        reveal_with_fuel(last_open, 18);
        assert(last_open("@timestamp"@) == -1);
        assert(last_open("@ingesttimestamp"@) == -1);
        assert(column_of("@timestamp"@) == "@timestamp"@);
        assert(column_of("@ingesttimestamp"@) == "@ingesttimestamp"@);
        lemma_no_list_is(cols.lists.of(), "@timestamp"@);
        lemma_no_list_is(cols.lists.of(), "@ingesttimestamp"@);
    }
    !cols.changed && !cols.made.contains("@timestamp") && !cols.made.contains("@ingesttimestamp")
}

#[verus_verify]
impl Lowerer<'_> {
    /// `head()` and `tail()` as proved here. Whether the call is one of these; where it is
    /// not, the flow is as it was.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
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
                    (sort_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s)
                    && gives_order(*call, s, final(flow).cols.kept().2),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn ends_proved(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        proof_decl! {
            let ghost (query, depth, before) = (self.query@, self.depth as nat, flow.cols.layout());
            let ghost was = flow.may();
        }
        proof! {
            reveal_strlit("head");
            reveal_strlit("tail");
            reveal_strlit("sort");
            reveal_strlit("table");
            reveal_strlit("top");
            assert("top"@.len() == 3);
            assert("head"@[0] != "tail"@[0]);
            assert("head"@[0] != "sort"@[0]);
            assert("tail"@[0] != "sort"@[0]);
            assert("head"@.len() != "table"@.len());
            assert("tail"@.len() != "table"@.len());
        }
        if !(call.name.as_str() == "head" || call.name.as_str() == "tail") {
            return false;
        }
        if !dates_by_columns(&flow.cols) {
            return false;
        }
        proof_decl! { let ghost shape = flow.shape(query); }
        proof! {
            lemma_told_dated(flow.plan.formal(), self.plans(), shape, was);
            flow.said@ = dated_may(was, gone_by(before)->0);
        }
        if self.lower_ends(call, flow, at) {
            flow.aggregated = true;
            proof! {
                let newest = call.name@ == "tail"@;
                let field = gone_by(before)->0;
                let lost = flow.cols.kept().2;
                let limit = choose|limit: nat|
                    #![trigger ends_asked(*call, limit)]
                    ends_asked(*call, limit) && (newest ==> limit >= 1) && flow.may() == behind(
                        dated_may(was, field),
                        in_any_order(
                            lost,
                            if newest { tailed(field, limit) } else { headed(field, limit) },
                        ),
                    );
                assert(limit >= least_limit(call.name@));
                let s = in_any_order(lost, ended(newest, limit));
                assert(gives_order(*call, s, lost));
                let made = behind(was, s);
                assert forall|g: Ground, after: Events| #[trigger] flow.may()(g, after) implies made(
                    g,
                    after,
                ) by {
                    lemma_ended(was, field, newest, limit, lost, g, after);
                }
                let now = flow.shape(query);
                lemma_weaker(flow.plan.formal(), self.plans(), now, now.also, flow.may(), made);
                flow.said@ = made;
                assert(sort_means(query, before, *call, depth, s, flow.cols.layout()));
                lemma_behind_closed(was, s);
            }
            return true;
        }
        proof! { flow.said@ = was; }
        self.box_call(call, flow, at);
        proof! {
            let (name, rows, fields) = choose|name: Text, rows: BoxRows, fields: Option<Set<Text>>|
                flow.may() == behind(was, #[trigger] left_open(name, rows, fields));
            let s = left_open(name, rows, fields);
            assert(is_box(s));
            lemma_behind_closed(was, s);
        }
        true
    }
}
