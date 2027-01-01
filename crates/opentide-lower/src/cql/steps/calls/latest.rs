//! The aggregate of `selectLast()` of a field: the value of the latest event that has it,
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
use super::super::super::flow::columns::settled;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::fit;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds::{
    Said, folded, grouped_row, lemma_folds_flows, lemma_group_folds, on_none, read_from, row_event,
    row_of,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_count::a_row_of_none;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_extreme::a_number;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_latest_said::{
    by_the_time, lemma_in_latest, lemma_says_latest, reads_the_time,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_list::says_latest;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_list::{
    Worth, columns_named, headed, lemma_in_list_row, lemma_list_row, numeric, own_names, stands,
    typed,
};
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
use super::super::super::names::texts_of;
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
#[cfg(verus_keep_ghost)]
use super::lists::lemma_list_node;
use super::lists::{each_once_named, latest_fields};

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

/// A grouping of all rows that says the latest value of each of these fields is a flow of
/// `selectLast()` of the fields.
proof fn lemma_latest_flows(
    j: formal::Json,
    names: Names,
    s: flow::Shape,
    may: May,
    t: flow::Shape,
    reading: Reading,
    fields: Seq<Text>,
    worths: Seq<Worth>,
)
    requires
        folded(
            j,
            names,
            s,
            may,
            a_row_of_none(),
            grouped_row(columns_named(fields), fields.map_values(|f: Text| says_latest(f))),
        ),
        fields.len() > 0,
        own_names(fields),
        worths.len() == fields.len(),
        t.cols == sets_in(gathered(), typed(fields, worths)),
        forall|i: int| 0 <= i < fields.len() ==> !numeric(#[trigger] worths[i]),
        t.by == by_keys(Seq::empty(), false),
        forall|g: Ground, row: Record| #[trigger] (t.also)(g, row),
        forall|q: Stated, before: Events, after: Events| #[trigger]
            (reading.gives)(q, before, after) == aggregates::select_last(q, before, fields, after),
    ensures
        flow::flows(j, names, t, flow::behind(may, alone(reading))),
{
    let of_none = a_row_of_none();
    let columns = columns_named(fields);
    let said = fields.map_values(|f: Text| says_latest(f));
    let holds = grouped_row(columns, said);
    let to = typed(fields, worths);
    assert forall|g: Ground, read: Events, row: Record|
        #![trigger read_from(g, s, read), holds(g, read, row)]
        (read.len() > 0 || of_none(g.env)) && read_from(g, s, read) && holds(
            g,
            read,
            row,
        ) implies fit(g, t, row) && (reading.gives)(
        rows_asked(g),
        read,
        seq![row_event(g, t, row)],
    ) by {
        let values = choose|values: Seq<Value>|
            #![trigger row_of(columns, values)]
            values.len() == columns.len() && row == row_of(columns, values) && forall|k: int|
                0 <= k < columns.len() ==> (#[trigger] said[k])(g.env, read, values[k]);
        let q = rows_asked(g);
        lemma_in_list_row(fields, values);
        assert(stands(fields, values, row));
        assert forall|i: int| 0 <= i < values.len() implies settled(#[trigger] values[i])
            && one_string(values[i]) && (to[i].1 ==> a_number(values[i])) by {
            assert(said[i](g.env, read, values[i]));
        }
        assert(headed(to, fields));
        lemma_list_row(g, t, fields, to, values, row);
        let event = row_event(g, t, row);
        let after = seq![event];
        assert(after[0] == event);
        assert((t.also)(g, row));
        let none = forall|f: int, k: int|
            0 <= f < fields.len() && 0 <= k < read.len() ==> !there(
                (#[trigger] read[k])(#[trigger] fields[f]),
            );
        if none {
            assert(bare(event)) by {
                assert forall|n: Text| !there(#[trigger] event(n)) by {
                    if fields.contains(n) {
                        let i = fields.index_of(n);
                        assert(said[i](g.env, read, values[i]));
                        assert forall|k: int| 0 <= k < read.len() implies !there(
                            (#[trigger] read[k])(fields[i]),
                        ) by {}
                        assert(event(fields[i]) == values[i]);
                    }
                }
            }
            assert(gives_one(q, read, fields[0], Value::Missing, after));
        } else {
            assert forall|n: Text| last_value(read, fields, n, #[trigger] after[0](n)) by {
                if fields.contains(n) {
                    let i = fields.index_of(n);
                    assert(said[i](g.env, read, values[i]));
                    assert(event(fields[i]) == values[i]);
                    if exists|k: int| 0 <= k < read.len() && there((#[trigger] read[k])(n)) {
                        let k = choose|k: int|
                            0 <= k < read.len() && there((#[trigger] read[k])(n));
                        assert(there(read[k](fields[i])));
                        let w = choose|w: int| #[trigger]
                            latest_has(read, fields[i], w) && values[i] == read[w](fields[i]);
                        assert(latest_has(read, n, w) && after[0](n) == read[w](n));
                    } else {
                        assert forall|k: int| 0 <= k < read.len() implies !there(
                            (#[trigger] read[k])(fields[i]),
                        ) by {}
                        assert(!there(after[0](n)));
                    }
                }
            }
        }
    }
    assert forall|g: Ground| !of_none(g.env) implies #[trigger] (reading.gives)(
        rows_asked(g),
        Seq::empty(),
        Seq::empty(),
    ) by {
        let q = rows_asked(g);
        let none = Seq::<Event>::empty();
        assert(gives_one(q, none, fields[0], Value::Missing, Seq::empty()));
    }
    lemma_folds_flows(j, names, s, may, of_none, holds, t, reading);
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

    /// `selectLast()` of some fields as a stage: a `group` of all rows with an aggregate for
    /// each. Where the call is another, names a field twice, or the rows are not in the order
    /// of their own times, the flow is as it was.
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
    #[expect(clippy::too_many_lines, reason = "most of its lines are its proof")]
    pub(in super::super) fn latest_step(&self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let Some(fields) = latest_fields(call) else {
            return false;
        };
        if !events_by_time(&flow.cols) || !each_once_named(fields.as_slice()) {
            return false;
        }
        proof_decl! {
            let ghost was = *flow;
            let ghost (query, names) = (self.query@, self.plans());
            let ghost s = was.shape(query);
            let ghost all = texts_of(fields@);
            let ghost under_names = columns_named(all);
            let ghost said: Seq<Said> = all.map_values(|f: Text| says_latest(f));
            let ghost worths: Seq<Worth> = all.map_values(|f: Text| Worth::Latest(f));
        }
        let mut aggs: Vec<Aggregate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= fields@.len(),
                aggs@.len() == i,
                s.query == self.query@,
                s.cols == flow.cols.layout(),
                names == self.plans(),
                *flow == was,
                all == texts_of(fields@),
                all.len() == fields@.len(),
                under_names == columns_named(all),
                said == all.map_values(|f: Text| says_latest(f)),
                forall|k: int| 0 <= k < fields@.len() ==> (#[trigger] fields@[k])@.len() > 0,
                !s.cols.made.contains(column_of("@timestamp"@)),
                !s.cols.lists.contains(column_of("@timestamp"@)),
                forall|k: int|
                    0 <= k < i ==> flow::folds::says_of(
                        names,
                        s,
                        (#[trigger] aggs@[k]).formal(),
                        under_names[k],
                        said[k],
                    ),
            decreases fields@.len() - i,
        ))]
        while i < fields.len() {
            proof_with! { Ghost(s) }
            let aggregate = self.latest_aggregate(fields[i].as_str(), &flow.cols, call.at);
            proof! {
                assert(all[i as int] == fields@[i as int]@);
            }
            aggs.push(aggregate);
            i += 1;
        }
        let why = self.open_value("empty_aggregate");
        let empty = Choice::open(&why, OnEmpty::Row, OnEmpty::None);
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
            lemma_list_node(node, under, listed, on);
        }
        flow.plan = placed::plan(&self.s, group, at);
        self.closes(&flow.cols);
        let mut cols = grouped_columns();
        proof_decl! { let ghost to = typed(all, worths); }
        proof! { assert(to.take(0) =~= Seq::empty()); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= fields@.len(),
                all == texts_of(fields@),
                all.len() == fields@.len(),
                worths == all.map_values(|f: Text| Worth::Latest(f)),
                to == typed(all, worths),
                cols.layout() == sets_in(gathered(), to.take(i as int)),
                cols.kept().0 == Set::<Text>::empty(),
                cols.kept().1.len() == 0,
                cols.layout().elements == Map::<Text, Text>::empty(),
            decreases fields@.len() - i,
        ))]
        while i < fields.len() {
            cols.set(fields[i].as_str(), false);
            proof! {
                assert(to.take(i + 1).drop_last() =~= to.take(i as int));
                assert(all[i as int] == fields@[i as int]@);
                assert(to.take(i + 1).last() == (all[i as int], false));
                reveal_with_fuel(sets_in, 2);
                assert(cols.kept().0 =~= Set::<Text>::empty());
                assert(cols.layout().elements =~= Map::<Text, Text>::empty());
            }
            i += 1;
        }
        flow.cols = cols;
        flow.aggregated = true;
        proof! {
            assert(to.take(fields@.len() as int) =~= to);
            let reading = select_last_read(args_of(*call), call.stray)->Some_0;
            assert(reading.columns =~= to);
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
                listed,
                on,
                a_row_of_none(),
                under_names,
                said,
            );
            let t = flow.shape(query);
            assert(t.cols == sets_in(gathered(), to));
            assert(flow.cols.kept().1 =~= Seq::empty());
            assert(flow.cols.kept().0 =~= Set::empty());
            assert forall|g: Ground, row: Record| #[trigger] (t.also)(g, row) by {
                assert(flow.cols.kept().0 =~= Set::<Text>::empty());
            }
            let behind = flow::behind(was.said@, alone(reading));
            lemma_latest_flows(node, names, s, was.said@, t, reading, all, worths);
            lemma_as_flows(flow.plan.formal(), node, names, t, behind);
            flow.said@ = behind;
            lemma_behind_closed(was.said@, alone(reading));
            assert(flow.told(query, names));
            assert(flow::ways::columns(flow.cols.kept().1) =~= Seq::<Text>::empty()) by {
                reveal_with_fuel(Seq::filter, 2);
            }
            assert(staged(*flow));
        }
        true
    }
}
