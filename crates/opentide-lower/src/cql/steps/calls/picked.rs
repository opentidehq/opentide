//! `selectFromMax()` and `selectFromMin()` of a field that no stage computed: a `group` of all
//! rows with an aggregate for each field of `include`, `last` in the order of the number of
//! `field`, of the rows that have one. What the row then is, is `flow::folds_picked`.
//!
//! The other forms go to `aggregate_rest`, which is not proved yet: a `field` or an
//! `include` that an earlier stage computed, `field=@timestamp` of the events, and a field
//! named twice.
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_picked::lemma_taken_selected;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names};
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
use crate::form::{Agg, Aggregate, Choice, Keys, Order, Plan, Predicate};
use crate::placed;
use crate::words::{Dir, OnEmpty, Place};

#[cfg(verus_keep_ghost)]
use super::super::super::flow;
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
use super::super::super::flow::folds_extreme::{a_number, lemma_settled_field};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_list::{
    Worth, columns_named, headed, lemma_in_list_row, lemma_list_row, numeric, own_names, stands,
    typed,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_picked::{
    by_the_number, lemma_says_taken, made_for, picked_json, says_taken, taken_at,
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
use super::super::super::meaning::{Asked, args_of, column_of, field};
#[cfg(verus_keep_ghost)]
use super::super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates::{self, bare, gives_one};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::{
    Reading, alone, field_in, fields_in, gathered, only, plain_in, select_from_read,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Asked as Stated, Event, Events, there};
use super::super::super::{Columns, Flow, Lowerer};
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
use super::super::folds::grouped_columns;
#[cfg(verus_keep_ghost)]
use super::super::folds::lemma_group_node;
use super::super::written::{each_once, field_written, given, names_written};
use super::lists::each_once_named;
#[cfg(verus_keep_ghost)]
use super::lists::lemma_list_node;

verus! {

/// A grouping of all rows that says, of each of these fields, what the event taken has is a
/// flow of `selectFromMax()`, or of `selectFromMin()`, of the fields.
#[verifier::spinoff_prover]
proof fn lemma_taken_flows(
    j: formal::Json,
    names: Names,
    s: flow::Shape,
    may: May,
    t: flow::Shape,
    reading: Reading,
    by: Text,
    greatest: bool,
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
            grouped_row(
                columns_named(fields),
                fields.map_values(|f: Text| says_taken(by, greatest, f)),
            ),
        ),
        fields.len() > 0,
        own_names(fields),
        worths.len() == fields.len(),
        t.cols == sets_in(gathered(), typed(fields, worths)),
        forall|i: int| 0 <= i < fields.len() ==> !numeric(#[trigger] worths[i]),
        t.by == by_keys(Seq::empty(), false),
        forall|g: Ground, row: Record| #[trigger] (t.also)(g, row),
        forall|q: Stated, before: Events, after: Events| #[trigger]
            (reading.gives)(q, before, after) == (plain_in(before, by) ==> aggregates::select_from(
                q,
                before,
                by,
                fields,
                greatest,
                after,
            )),
    ensures
        flow::flows(j, names, t, flow::behind(may, alone(reading))),
{
    let of_none = a_row_of_none();
    let columns = columns_named(fields);
    let said = fields.map_values(|f: Text| says_taken(by, greatest, f));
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
        if plain_in(read, by) {
            let p = taken_at(read, by, greatest);
            assert forall|n: Text| #[trigger]
                after[0](n) == if p >= 0 && fields.contains(n) {
                    read[p](n)
                } else {
                    Value::Missing
                } by {
                if fields.contains(n) {
                    let i = fields.index_of(n);
                    assert(said[i](g.env, read, values[i]));
                    assert(event(fields[i]) == values[i]);
                }
            }
            if read.len() > 0 {
                lemma_taken_selected(q, read, by, fields, greatest, after);
            } else {
                assert(p < 0);
                assert(bare(after[0])) by {
                    assert forall|n: Text| !there(#[trigger] event(n)) by {
                        assert(after[0](n) == Value::Missing);
                    }
                }
                lemma_none_selected(q, read, by, fields, greatest, after);
            }
        }
    }
    assert forall|g: Ground| !of_none(g.env) implies #[trigger] (reading.gives)(
        rows_asked(g),
        Seq::empty(),
        Seq::empty(),
    ) by {
        let q = rows_asked(g);
        lemma_none_selected(q, Seq::empty(), by, fields, greatest, Seq::empty());
    }
    lemma_folds_flows(j, names, s, may, of_none, holds, t, reading);
}

/// Of no event there is no row, or an empty one.
proof fn lemma_none_selected(
    q: Stated,
    read: Events,
    by: Text,
    include: Seq<Text>,
    greatest: bool,
    after: Events,
)
    requires
        read.len() == 0,
        gives_one(q, read, by, Value::Missing, after),
    ensures
        aggregates::select_from(q, read, by, include, greatest, after),
{
    assert(aggregates::selected(q, read, by, include, false, greatest, after));
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// The aggregate of one field of `include`, under the field's own name.
    #[verus_spec(r =>
        with
            Ghost(s): Ghost<flow::Shape>,
        requires
            s.query == self.query@,
            s.cols == cols.layout(),
            of@.len() > 0,
            by@.len() > 0,
        ensures
            flow::folds::says_of(
                self.plans(),
                s,
                r.formal(),
                column_of(of@),
                says_taken(by@, greatest, of@),
            ),
    )]
    fn picked_aggregate(
        &self,
        of: &str,
        by: &str,
        greatest: bool,
        cols: &Columns,
        at: ByteSpan,
    ) -> Aggregate {
        let column = stored(of);
        proof_decl! {
            let ghost (query, names) = (self.query@, self.plans());
            let ghost cols_g = cols.layout();
            let ghost says_by = |q: Asked| field(q, by@);
        }
        let (number, _) = self.field(by, cols, at);
        proof! {
            lemma_settled_field(names, query, cols_g, by@);
        }
        proof_with! { Ghost(cols_g), Ghost(says_by) }
        let key = self.number_of_key(&number, at);
        proof_decl! { let ghost key_g = key; }
        let there = key.again();
        let direction = if greatest { Dir::Asc } else { Dir::Desc };
        let order = Order(vec![(key, Choice::of(direction), Choice::of(Place::First))]);
        proof_decl! { let ghost order_g = order; }
        let written = Choice::of(order);
        proof_decl! { let ghost written_g = written; }
        let meets = placed::put(&self.s, Predicate::present(there), at);
        let (read, _) = self.field(of, cols, at);
        proof_decl! { let ghost read_g = read; }
        let aggregate = Aggregate::new(&column, Agg::Last(read, written));
        proof_decl! { let ghost first = aggregate.formal(); }
        let aggregate = aggregate.with("skip_missing", false);
        proof_decl! { let ghost mid = aggregate.formal(); }
        let aggregate = aggregate.only(meets.again());
        proof_decl! { let ghost base = aggregate.formal(); }
        let aggregate = aggregate.at(self.s.place(at), self.s.via());
        proof! {
            assert(column@ == column_of(of@));
            assert(first == crate::made::nodes::aggregate_json(
                column@,
                Agg::Last(read_g, written_g),
            ));
            assert(picked_json(base, column@, read_g, written_g, meets));
            assert(by_the_number(order_g, key_g, greatest));
            assert(made_for(names, s, read_g, key_g, meets, by@, of@));
            lemma_says_taken(
                names,
                s,
                aggregate.formal(),
                base,
                column@,
                of@,
                by@,
                read_g,
                key_g,
                order_g,
                written_g,
                meets,
                greatest,
            );
        }
        aggregate
    }

    /// The `field` and the fields of `include` of a call that is proved here: named, each
    /// once, and none that a stage computed.
    #[verus_spec(r =>
        ensures
            r matches Some(read) ==> read.0@.len() > 0 && read.1@.len() > 0 && (forall|k: int|
                0 <= k < read.1@.len() ==> (#[trigger] read.1@[k])@.len() > 0)
                && texts_of(read.1@).no_duplicates() && !call.stray && only(
                args_of(*call),
                call.stray,
                seq!["field"@, "include"@],
            ) && field_in(args_of(*call), "field"@) == Some(read.0@) && fields_in(
                args_of(*call),
                "include"@,
            ) == Some(texts_of(read.1@)),
    )]
    fn picked_fields(
        &self,
        call: &Call,
        cols: &Columns,
        at: ByteSpan,
    ) -> Option<(String, Vec<String>)> {
        let parameters = ["field", "include"];
        if call.stray || !each_once(call, &parameters) {
            return None;
        }
        proof! {
            reveal_strlit("field");
            reveal_strlit("include");
            assert(parameters@.map_values(|one: &str| one@) =~= seq!["field"@, "include"@]);
        }
        let by = given(call, "field").and_then(field_written)?;
        given(call, "include")?;
        let fields = names_written(call, "include")?;
        if by.is_empty() || fields.is_empty() || !each_once_named(fields.as_slice()) {
            return None;
        }
        // The events' own times and what a stage computed are sorted another way.
        if by.as_str() == "@timestamp" || self.read(by.as_str(), cols, at).1 {
            return None;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= fields@.len(),
                forall|k: int| 0 <= k < i ==> (#[trigger] fields@[k])@.len() > 0,
            decreases fields@.len() - i,
        ))]
        while i < fields.len() {
            if fields[i].is_empty() || self.read(fields[i].as_str(), cols, at).1 {
                return None;
            }
            i += 1;
        }
        Some((by, fields))
    }

    /// `selectFromMax()` (`greatest`) and `selectFromMin()` as a stage. Where the call is
    /// another, or not one that is proved here, the flow is as it was.
    #[verus_spec(r =>
        requires
            old(flow).told(self.query@, self.plans()),
        ensures
            r ==> final(flow).told(self.query@, self.plans()) && staged(*final(flow)) && (
            select_from_read(args_of(*call), call.stray, greatest) matches Some(reading)
                && final(flow).may() == flow::behind(old(flow).may(), alone(reading))
                && final(flow).cols.layout() == sets_in(gathered(), reading.columns)),
            !r ==> *final(flow) == *old(flow),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(clippy::too_many_lines, reason = "most of its lines are its proof")]
    pub(in super::super) fn picked_step(
        &self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
        greatest: bool,
    ) -> bool {
        let Some((by, fields)) = self.picked_fields(call, &flow.cols, at) else {
            return false;
        };
        proof_decl! {
            let ghost was = *flow;
            let ghost (query, names) = (self.query@, self.plans());
            let ghost s = was.shape(query);
            let ghost all = texts_of(fields@);
            let ghost under_names = columns_named(all);
            let ghost said: Seq<Said> = all.map_values(|f: Text| says_taken(by@, greatest, f));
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
                said == all.map_values(|f: Text| says_taken(by@, greatest, f)),
                by@.len() > 0,
                forall|k: int| 0 <= k < fields@.len() ==> (#[trigger] fields@[k])@.len() > 0,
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
            let aggregate = self.picked_aggregate(
                fields[i].as_str(),
                by.as_str(),
                greatest,
                &flow.cols,
                call.at,
            );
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
            let reading = select_from_read(args_of(*call), call.stray, greatest)->Some_0;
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
            lemma_taken_flows(
                node,
                names,
                s,
                was.said@,
                t,
                reading,
                by@,
                greatest,
                all,
                worths,
            );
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
