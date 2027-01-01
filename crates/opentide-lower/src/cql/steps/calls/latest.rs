//! The aggregate of `selectLast()` of one field: the value of the latest event that has it,
//! by the time the event came with. Where an earlier stage set `@timestamp`, or the rows are
//! no longer the events, the step is not proved here ([`events_by_time`]).
use opentide_core::ByteSpan;
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Choice, Keys, Order, Plan};
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
use crate::placed;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names};
use crate::words::{Dir, OnEmpty, Place};

#[cfg(verus_keep_ghost)]
use super::super::super::flow;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::members::says_in;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::{set_in, settled};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds::{
    Said, folded, grouped_row, lemma_group_folds, on_none, read_from,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_count::a_row_of_none;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_latest_said::{
    by_the_time, lemma_in_latest, lemma_says_latest, reads_the_time,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_list::says_latest;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_row::{lemma_value_flows, one_column};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::sets_in;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sort_terms::{either_json, lemma_picks_open, picks, taken_of};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::ways::by_keys;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{May, behind};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, args_of, column_of, field, last_open};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates::{
    self, bare, gives_one, last_value, latest_has, shows,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::{Reading, alone, gathered, select_last_read};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Asked as Stated, Event, Events, there};
use super::super::super::{Columns, Flow, Lowerer};
#[cfg(verus_keep_ghost)]
use super::super::super::{lemma_columns_of, lemma_no_list_is};
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
use super::super::folds::grouped_columns;
#[cfg(verus_keep_ghost)]
use super::super::folds::lemma_group_node;
use super::lists::latest_asked;

/// Whether the rows are still the events and no stage has set their `@timestamp`, so that the
/// order of the events is that of the times they came with.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r ==> !cols.layout().made.contains(column_of("@timestamp"@))
            && !cols.layout().lists.contains(column_of("@timestamp"@)),
)]
pub(super) fn events_by_time(cols: &Columns) -> bool {
    proof! {
        lemma_columns_of(cols.made.of(), "@timestamp"@);
        reveal_strlit("@timestamp");
        reveal_with_fuel(last_open, 18);
        assert(last_open("@timestamp"@) == -1);
        assert(column_of("@timestamp"@) == "@timestamp"@);
        lemma_no_list_is(cols.lists.of(), "@timestamp"@);
    }
    !cols.changed && !cols.made.contains("@timestamp")
}

verus! {

/// A grouping of all rows that says the latest value of a field is a flow of `selectLast()`
/// of the field.
proof fn lemma_latest_flows(
    j: formal::Json,
    names: Names,
    s: flow::Shape,
    may: May,
    t: flow::Shape,
    reading: Reading,
    name: Text,
)
    requires
        folded(
            j,
            names,
            s,
            may,
            a_row_of_none(),
            grouped_row(seq![column_of(name)], seq![says_latest(name)]),
        ),
        name.len() > 0,
        t.cols == one_column(name, false),
        t.by == by_keys(Seq::empty(), false),
        forall|g: Ground, row: Record| #[trigger] (t.also)(g, row),
        forall|q: Stated, before: Events, after: Events| #[trigger]
            (reading.gives)(q, before, after) == aggregates::select_last(
                q,
                before,
                seq![name],
                after,
            ),
    ensures
        flow::flows(j, names, t, flow::behind(may, alone(reading))),
{
    let said = says_latest(name);
    let of_none = a_row_of_none();
    let fields = seq![name];
    assert(fields[0] == name);
    assert forall|g0: Ground, read: Events, v: Value|
        #![trigger read_from(g0, s, read), said(g0.env, read, v)]
        (read.len() > 0 || of_none(g0.env)) && read_from(g0, s, read) && said(
            g0.env,
            read,
            v,
        ) implies {
        &&& settled(v)
        &&& one_string(v)
        &&& false ==> v is Int || v is Real || v is Missing
        &&& false ==> !(v is Missing)
        &&& forall|e: Event| #[trigger]
            shows(e, name, v) && e(name) == v ==> (reading.gives)(rows_asked(g0), read, seq![e])
    } by {
        let q = rows_asked(g0);
        assert forall|e: Event| #[trigger] shows(e, name, v) && e(name) == v implies (
        reading.gives)(q, read, seq![e]) by {
            let after = seq![e];
            assert(after[0] == e);
            let none = forall|i: int| 0 <= i < read.len() ==> !there((#[trigger] read[i])(name));
            assert(none == forall|f: int, k: int|
                0 <= f < fields.len() && 0 <= k < read.len() ==> !there(
                    (#[trigger] read[k])(#[trigger] fields[f]),
                )) by {
                if none {
                    assert forall|f: int, k: int|
                        0 <= f < fields.len() && 0 <= k < read.len() implies !there(
                        (#[trigger] read[k])(#[trigger] fields[f]),
                    ) by {
                        assert(fields[f] == name);
                    }
                } else {
                    let k = choose|k: int| 0 <= k < read.len() && there((#[trigger] read[k])(name));
                    assert(there(read[k](fields[0])));
                }
            }
            if none {
                if v is Missing {
                    assert(bare(e)) by {
                        assert(!there(e(name)));
                    }
                }
                assert(gives_one(q, read, name, Value::Missing, after));
            } else {
                assert forall|n: Text| last_value(read, fields, n, #[trigger] after[0](n)) by {
                    assert(fields.contains(n) <==> n == name) by {
                        if n == name {
                            assert(fields[0] == n);
                        }
                    }
                    if n == name {
                        let k = choose|k: int|
                            0 <= k < read.len() && there((#[trigger] read[k])(name));
                        let i = choose|i: int| #[trigger]
                            latest_has(read, name, i) && v == read[i](name);
                        assert(there(read[k](n)));
                        assert(latest_has(read, n, i) && after[0](n) == read[i](n));
                    }
                }
            }
        }
    }
    assert forall|g0: Ground| !of_none(g0.env) implies #[trigger] (reading.gives)(
        rows_asked(g0),
        Seq::empty(),
        Seq::empty(),
    ) by {
        let q = rows_asked(g0);
        let none = Seq::<Event>::empty();
        assert(gives_one(q, none, name, Value::Missing, Seq::empty()));
    }
    lemma_value_flows(j, names, s, may, of_none, said, t, reading, name, false, false);
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// The aggregate of `selectLast()` of one field, under the field's own name.
    #[verus_spec(r =>
        with
            Ghost(s): Ghost<flow::Shape>,
        requires
            s.query == self.query@,
            s.cols == cols.layout(),
            of@.len() > 0,
            !s.cols.made.contains(column_of("@timestamp"@)),
            !s.cols.lists.contains(column_of("@timestamp"@)),
        ensures
            flow::folds::says_of(self.plans(), s, r.formal(), column_of(of@), says_latest(of@)),
            says_in(self.plans(), s, r.formal(), column_of(of@), says_latest(of@)),
    )]
    pub(super) fn latest_aggregate(&self, of: &str, cols: &Columns, at: ByteSpan) -> Aggregate {
        let column = stored(of);
        proof_decl! {
            let ghost (query, names) = (self.query@, self.plans());
            let ghost cols_g = cols.layout();
            let ghost says = |q: Asked| field(q, of@);
        }
        let (read, _) = self.field(of, cols, at);
        proof! {
            assert(flow::worth_there(names, query, cols_g, read, says));
        }
        proof_decl! { let ghost read_g = read; }
        let time = self.column_of_row("$time", at);
        proof_decl! { let ghost time_g = time; }
        let order = Order(vec![(time, Choice::of(Dir::Asc), Choice::of(Place::Last))]);
        proof_decl! { let ghost order_g = order; }
        let written = Choice::of(order);
        proof_decl! { let ghost written_g = written; }
        let aggregate = Aggregate::new(&column, Agg::Last(read, written));
        proof_decl! { let ghost made = aggregate.formal(); }
        let aggregate = aggregate.at(self.s.place(at), self.s.via());
        proof! {
            assert(column@ == column_of(of@));
            assert(made == crate::made::nodes::aggregate_json(
                column@,
                Agg::Last(read_g, written_g),
            ));
            assert(by_the_time(order_g, time_g));
            assert(reads_the_time(time_g));
            lemma_says_latest(
                names,
                s,
                aggregate.formal(),
                column@,
                of@,
                read_g,
                time_g,
                order_g,
                written_g,
            );
            lemma_in_latest(
                names,
                s,
                aggregate.formal(),
                column@,
                of@,
                read_g,
                time_g,
                order_g,
                written_g,
            );
        }
        aggregate
    }

    /// `selectLast()` of one field as a stage: a `group` of all rows with its one aggregate.
    /// Where the call is another, or the rows are not in the order of their own times, the
    /// flow is as it was.
    #[verus_spec(r =>
        requires
            old(flow).told(self.query@, self.plans()),
        ensures
            r ==> final(flow).told(self.query@, self.plans()) && staged(*final(flow)) && (
            select_last_read(args_of(*call), call.stray) matches Some(reading) && final(flow).may()
                == flow::behind(old(flow).may(), alone(reading)) && final(flow).cols.layout()
                == sets_in(gathered(), reading.columns)),
            !r ==> *final(flow) == *old(flow),
    )]
    pub(in super::super) fn latest_step(&self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let Some(name) = latest_asked(call) else {
            return false;
        };
        if !events_by_time(&flow.cols) {
            return false;
        }
        proof_decl! {
            let ghost column = column_of(name@);
            let ghost was = *flow;
            let ghost (query, names) = (self.query@, self.plans());
            let ghost s = was.shape(query);
        }
        proof_with! { Ghost(s) }
        let aggregate = self.latest_aggregate(name.as_str(), &flow.cols, call.at);
        proof_decl! {
            let ghost counted = aggregate.formal();
            let ghost said: Said = says_latest(name@);
        }
        let why = self.open_value("empty_aggregate");
        let empty = Choice::open(&why, OnEmpty::Row, OnEmpty::None);
        let aggs = vec![aggregate];
        proof_decl! {
            let ghost listed = aggs@.map_values(|one: Aggregate| crate::form::Value::formal(one));
            let ghost on = empty.formal();
        }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let group = input.group(Keys::None, aggs, empty);
        proof_decl! { let ghost node = group.formal(); }
        proof! {
            assert(Keys::<(String, Term)>::None.of() =~= Seq::empty());
            assert(crate::made::each_pair(Seq::<(String, Term)>::empty())->List_0 =~= Seq::empty());
            assert(listed =~= seq![counted]);
            lemma_group_node(node, under, counted, on);
        }
        flow.plan = placed::plan(&self.s, group, at);
        self.closes(&flow.cols);
        let mut cols = grouped_columns();
        cols.set(name.as_str(), false);
        proof_decl! { let ghost name_of = name@; }
        flow.cols = cols;
        flow.aggregated = true;
        proof! {
            let reading = select_last_read(args_of(*call), call.stray)->Some_0;
            assert(reading.columns =~= seq![(name_of, false)]);
            let columns = seq![column];
            let each_said = seq![said];
            let of_all = seq![counted];
            reveal_strlit("cql:");
            reveal_strlit("empty_aggregate");
            reveal_strlit("cql:empty_aggregate");
            assert("cql:"@ + "empty_aggregate"@ =~= "cql:empty_aggregate"@);
            OnEmpty::Row.lemma_reads();
            OnEmpty::None.lemma_reads();
            lemma_picks_open::<OnEmpty>(why, OnEmpty::Row, OnEmpty::None);
            assert forall|e: Env| #[trigger]
                picks::<OnEmpty>(on, e, on_none(a_row_of_none()(e))) by {
                assert(picks::<OnEmpty>(
                    either_json(why, OnEmpty::Row.formal(), OnEmpty::None.formal()),
                    e,
                    taken_of(e, why.name(), OnEmpty::Row, OnEmpty::None),
                ));
            }
            lemma_group_folds(
                node,
                under,
                names,
                s,
                was.said@,
                of_all,
                on,
                a_row_of_none(),
                columns,
                each_said,
            );
            let t = flow.shape(query);
            assert(t.cols == set_in(gathered(), name_of, false));
            assert(flow.cols.kept().1 =~= Seq::empty());
            assert(flow.cols.kept().0 =~= Set::empty());
            assert forall|g: Ground, row: Record| #[trigger] (t.also)(g, row) by {
                assert(flow.cols.kept().0.contains(name_of) == false);
            }
            let behind = flow::behind(was.said@, alone(reading));
            lemma_latest_flows(node, names, s, was.said@, t, reading, name_of);
            lemma_as_flows(flow.plan.formal(), node, names, t, behind);
            flow.said@ = behind;
            lemma_behind_closed(was.said@, alone(reading));
            assert(flow.told(query, names));
            assert(staged(*flow));
            assert(flow.cols.layout() == sets_in(gathered(), reading.columns)) by {
                assert(reading.columns.drop_last() =~= Seq::empty());
                reveal_with_fuel(sets_in, 2);
            }
        }
        true
    }
}
