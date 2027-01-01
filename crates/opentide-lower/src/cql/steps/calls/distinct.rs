//! `count(field, distinct=true)` as a stage: a `group` of all rows whose one aggregate
//! counts the different texts of the field.
use opentide_core::ByteSpan;
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one, value_at};
use vstd::prelude::*;

use super::super::super::names::Names as Present;
#[cfg(verus_keep_ghost)]
use crate::form::Aggregate;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Keys, Plan};
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
use crate::placed;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, has_all};
use crate::words::OnEmpty;

#[cfg(verus_keep_ghost)]
use super::super::super::flow;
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
use super::super::super::flow::folds_distinct::{
    lemma_distinct_counted, lemma_none_counted, says_distinct,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_row::{lemma_value_flows, one_column};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sort_terms::{either_json, lemma_picks_open, picks, taken_of};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::ways::by_keys;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{May, behind};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{args_of, column_of};
#[cfg(verus_keep_ghost)]
use super::super::super::read::{known_number, lemma_known_number};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::Events;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates::{self, gives_one, shows};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::{Reading, alone, count_reading, gathered};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::rows_asked;
use super::super::super::{Flow, Lowerer};
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
use super::super::folds::count_written;
use super::super::folds::grouped_columns;
#[cfg(verus_keep_ghost)]
use super::super::folds::lemma_group_node;

verus! {

/// A grouping of all rows that says how many different values a field has is a flow of
/// `count()` of them.
proof fn lemma_distinct_flows(
    j: formal::Json,
    names: Names,
    s: flow::Shape,
    may: May,
    t: flow::Shape,
    reading: Reading,
    of: Text,
    name: Text,
)
    requires
        folded(
            j,
            names,
            s,
            may,
            a_row_of_none(),
            grouped_row(seq![column_of(name)], seq![says_distinct(of)]),
        ),
        name.len() > 0,
        t.cols == one_column(name, true),
        t.by == by_keys(Seq::empty(), false),
        forall|g: Ground, row: Record| #[trigger]
            (t.also)(g, row) == !(value_at(row, column_of(name)) is Missing),
        forall|q: super::super::super::stages::Asked, before: Events, after: Events|
            aggregates::count(q, before, Some(of), true, name, after) ==> #[trigger] (
            reading.gives)(q, before, after),
    ensures
        flow::flows(j, names, t, behind(may, alone(reading))),
{
    let said = says_distinct(of);
    let of_none = a_row_of_none();
    assert forall|g: Ground, read: Events, v: Value|
        #![trigger read_from(g, s, read), said(g.env, read, v)]
        (read.len() > 0 || of_none(g.env)) && read_from(g, s, read) && said(
            g.env,
            read,
            v,
        ) implies {
        &&& settled(v)
        &&& v is Int || v is Real || v is Missing
        &&& !(v is Missing)
        &&& forall|e: super::super::super::stages::Event| #[trigger]
            shows(e, name, v) && e(name) == v ==> (reading.gives)(rows_asked(g), read, seq![e])
    } by {
        let q = rows_asked(g);
        lemma_distinct_counted(q, read, Some(of), v);
        assert(settled(v)) by {
            reveal_with_fuel(one, 2);
        }
        assert forall|e: super::super::super::stages::Event| #[trigger]
            shows(e, name, v) && e(name) == v implies (reading.gives)(q, read, seq![e]) by {
            assert(seq![e][0] == e);
            assert(gives_one(q, read, name, v, seq![e]));
            assert(aggregates::count(q, read, Some(of), true, name, seq![e]));
        }
    }
    assert forall|g: Ground| !of_none(g.env) implies #[trigger] (reading.gives)(
        rows_asked(g),
        Seq::empty(),
        Seq::empty(),
    ) by {
        let q = rows_asked(g);
        let none = Seq::<super::super::super::stages::Event>::empty();
        let zero = Value::Int(0);
        lemma_none_counted(q, Some(of));
        assert(gives_one(q, none, name, zero, Seq::empty()));
    }
    lemma_value_flows(j, names, s, may, of_none, said, t, reading, name, true, true);
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// `count(field, distinct=true)` as a stage: a `group` of all rows with its one
    /// aggregate. Where the call is another, or the field holds a number, the flow is as it
    /// was.
    #[verus_spec(r =>
        requires
            old(flow).told(self.query@, self.plans()),
        ensures
            r ==> final(flow).told(self.query@, self.plans()) && staged(*final(flow)) && (
            count_reading(*call) matches Some(reading) && final(flow).may() == flow::behind(
                old(flow).may(),
                alone(reading),
            ) && final(flow).cols.layout() == flow::layouts::sets_in(gathered(), reading.columns)),
            !r ==> *final(flow) == *old(flow),
    )]
    #[expect(clippy::too_many_lines, reason = "most of its lines are its proof")]
    pub(in super::super) fn distinct_step(
        &self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
    ) -> bool {
        let Some((name, Some(field))) = count_written(call, true) else {
            return false;
        };
        let (_, numeric) = self.read(field.as_str(), &flow.cols, call.at);
        proof! {
            let q = flow::asked(arbitrary(), self.query@, flow.cols.layout(), Seq::empty());
            lemma_known_number(q, field@);
            assert(numeric == super::super::super::meaning::is_number(q, field@));
        }
        if numeric {
            return false;
        }
        proof_decl! {
            let ghost column = column_of(name@);
            let ghost was = *flow;
            let ghost (query, names) = (self.query@, self.plans());
            let ghost s = was.shape(query);
            let ghost of_field = field@;
        }
        proof_with! { Ghost(s) }
        let aggregate = self.distinct_aggregate(name.as_str(), field.as_str(), &flow.cols, call.at);
        proof_decl! {
            let ghost counted_of = aggregate.formal();
            let ghost said: Said = says_distinct(of_field);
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
            assert(listed =~= seq![counted_of]);
            lemma_group_node(node, under, counted_of, on);
        }
        flow.plan = placed::plan(&self.s, group, at);
        let mut cols = grouped_columns();
        cols.set(name.as_str(), true);
        proof_decl! { let ghost name_of = name@; }
        let present = vec![name];
        cols.present = Present::of_all(&present);
        flow.cols = cols;
        flow.aggregated = true;
        proof! {
            let reading = count_reading(*call)->Some_0;
            assert(reading.columns =~= seq![(name_of, true)]);
            let columns = seq![column];
            let each_said = seq![said];
            let of_all = seq![counted_of];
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
            assert(t.cols == set_in(gathered(), name_of, true));
            assert(flow.cols.kept().1 =~= Seq::empty());
            assert(flow.cols.kept().0 =~= Set::empty().insert(name_of)) by {
                assert(crate::cql::names::texts_of(present@) =~= seq![name_of]);
                assert(seq![name_of].to_set() =~= Set::empty().insert(name_of)) by {
                    assert(seq![name_of][0] == name_of);
                }
            }
            assert forall|g: Ground, row: Record| #[trigger]
                (t.also)(g, row) == !(value_at(row, column_of(name_of)) is Missing) by {
                assert(flow.cols.kept().0.contains(name_of));
            }
            let behind = flow::behind(was.said@, alone(reading));
            lemma_distinct_flows(node, names, s, was.said@, t, reading, of_field, name_of);
            lemma_as_flows(flow.plan.formal(), node, names, t, behind);
            flow.said@ = behind;
            lemma_behind_closed(was.said@, alone(reading));
            assert(flow.told(query, names));
            assert(staged(*flow));
            assert(flow.cols.layout() == flow::layouts::sets_in(gathered(), reading.columns)) by {
                assert(reading.columns.drop_last() =~= Seq::empty());
                reveal_with_fuel(flow::layouts::sets_in, 2);
            }
        }
        true
    }
}
