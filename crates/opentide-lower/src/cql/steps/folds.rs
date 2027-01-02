//! An aggregate function that stands as a stage of its own: a `group` of all rows.
#[cfg(verus_keep_ghost)]
use super::super::flow::aggregates::members::{
    lemma_in_all, lemma_in_extreme, lemma_in_values, says_in,
};
#[cfg(verus_keep_ghost)]
use super::super::flow::folds_mean::{lemma_in_mean, lemma_says_mean, says_mean};
use opentide_core::ByteSpan;
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Choice, Keys, Plan};
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
use crate::words::OnEmpty;

#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use super::super::columns_of;
#[cfg(verus_keep_ghost)]
use super::super::flow;
#[cfg(verus_keep_ghost)]
use super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::flow::columns::set_in;
#[cfg(verus_keep_ghost)]
use super::super::flow::folds::{Said, grouped_row, lemma_group_folds, on_none, says_of};
#[cfg(verus_keep_ghost)]
use super::super::flow::folds_count::{
    a_row_of_none, count_said, lemma_count_flows, lemma_says_all, lemma_says_values,
};
#[cfg(verus_keep_ghost)]
use super::super::flow::folds_extreme::{
    extreme_kind, lemma_number_flows, lemma_says_extreme, lemma_settled_field, says_extreme,
};
#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use super::super::flow::folds_list::{Worth, gives_by, reads_as_column, said_by};
#[cfg(verus_keep_ghost)]
use super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::flow::sort_terms::{either_json, lemma_picks_open, picks, taken_of};
#[cfg(verus_keep_ghost)]
use super::super::meaning::Asked;
#[cfg(verus_keep_ghost)]
use super::super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::super::meaning::args_of;
#[cfg(verus_keep_ghost)]
use super::super::meaning::argument;
#[cfg(verus_keep_ghost)]
use super::super::meaning::column_of;
#[cfg(verus_keep_ghost)]
use super::super::meaning::field;
use super::super::names::{Names, bare};
#[cfg(verus_keep_ghost)]
use super::super::stages::aggregates;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::aggregates::field_in;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::aggregates::{
    OneField, one_field_gives, one_field_of, one_field_read,
};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::aggregates::{
    Reading, alone, called_reading, collect_read, count_reading, gathered, select_from_read,
    select_last_read,
};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::calls::{aggregate_means, is_box};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::switch;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::kept_order::{gives_order, lemma_not_top};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Asked as Stated, Events};
use super::super::{Columns, Event, Flow, Lowerer};
#[cfg(verus_keep_ghost)]
use super::chain::staged;
use super::written::{each_once, field_written, given, switched, text_written};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::aggregate_json;
use crate::placed;
#[cfg(verus_keep_ghost)]
use crate::told::plans::has_all;

/// The columns behind a `group`, before those of its keys and aggregates.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r.layout() == gathered(),
        r.kept().0 == Set::<Text>::empty(),
        r.kept().1.len() == 0,
)]
pub(in crate::cql) fn grouped_columns() -> Columns {
    let cols = Columns {
        made: Names::new(),
        numbers: Names::new(),
        lists: Names::new(),
        changed: true,
        no_time: true,
        event: Event::Lost,
        present: Names::new(),
        elements: Vec::new(),
        sorted: Vec::new(),
        lost: false,
        open: Vec::new(),
    };
    proof! {
        let layout = cols.layout();
        assert(columns_of(Set::<Text>::empty()) =~= Set::empty());
        assert(layout.made =~= Set::empty() && layout.numbers =~= Set::empty());
        assert(layout.lists =~= Set::empty());
        assert(layout.elements =~= Map::empty()) by {
            reveal_with_fuel(super::super::elements_of, 1);
        }
        assert(layout.around =~= Seq::empty());
        assert(layout == gathered());
    }
    cols
}

verus! {

/// A call of `collect` is read as [`collect_read`] says, and is none of the calls that have
/// a meaning of their own in an entry.
proof fn lemma_collect_called(layout: Layout, call: Call, depth: nat)
    requires
        call.name@ == "collect"@,
    ensures
        call.name@ != "count"@,
        call.name@ != "appendAggregation"@,
        call.name@ != "percentile"@,
        one_field_of(call.name@) is None,
        called_reading(layout, call.name@, args_of(call), call.stray, depth) == collect_read(
            args_of(call),
            call.stray,
        ),
{
    reveal_strlit("count");
    reveal_strlit("sum");
    reveal_strlit("avg");
    reveal_strlit("min");
    reveal_strlit("max");
    reveal_strlit("stats");
    reveal_strlit("range");
    reveal_strlit("stdDev");
    reveal_strlit("percentile");
    reveal_strlit("collect");
    reveal_strlit("appendAggregation");
    assert("collect"@.len() == 7 && "collect"@[0] == 'c');
    assert("count"@.len() == 5);
    assert(call.name@ != "count"@ && call.name@ != "avg"@);
    assert(call.name@ != "min"@ && call.name@ != "max"@);
    assert(one_field_of(call.name@) is None);
    reveal_with_fuel(called_reading, 2);
}

/// A call of `selectLast` is read as [`select_last_read`] says, and is none of the calls that
/// have a meaning of their own in an entry.
pub(super) proof fn lemma_select_last_called(layout: Layout, call: Call, depth: nat)
    requires
        call.name@ == "selectLast"@,
    ensures
        call.name@ != "percentile"@,
        call.name@ != "count"@,
        call.name@ != "collect"@,
        call.name@ != "appendAggregation"@,
        one_field_of(call.name@) is None,
        called_reading(layout, call.name@, args_of(call), call.stray, depth) == select_last_read(
            args_of(call),
            call.stray,
        ),
{
    reveal_strlit("count");
    reveal_strlit("sum");
    reveal_strlit("avg");
    reveal_strlit("min");
    reveal_strlit("max");
    reveal_strlit("stats");
    reveal_strlit("range");
    reveal_strlit("stdDev");
    reveal_strlit("percentile");
    reveal_strlit("collect");
    reveal_strlit("selectLast");
    reveal_strlit("appendAggregation");
    assert("selectLast"@.len() == 10 && "percentile"@.len() == 10);
    assert("selectLast"@[0] == 's' && "percentile"@[0] == 'p');
    assert(call.name@ != "percentile"@);
    assert(call.name@ != "count"@ && call.name@ != "collect"@);
    assert(call.name@ != "appendAggregation"@);
    assert(one_field_of(call.name@) is None);
    reveal_with_fuel(called_reading, 2);
}

} // verus!

verus! {

/// The node of a `group` of all rows with one aggregate, from the parts it was made of.
pub(super) proof fn lemma_group_node(
    node: formal::Json,
    under: formal::Json,
    counted: formal::Json,
    on: formal::Json,
)
    requires
        ({
            let pairs = crate::made::each_pair(Seq::<(String, Term)>::empty());
            crate::made::nodes::is_node(
                node,
                "group"@,
                seq![("input"@, under), ("keys"@, pairs)] + Seq::empty() + seq![
                    ("aggs"@, formal::Json::List(seq![counted])),
                ] + seq![("on_empty"@, on)],
            )
        }),
    ensures
        crate::made::nodes::is_node(
            node,
            "group"@,
            seq![
                ("input"@, under),
                ("keys"@, formal::Json::List(Seq::empty())),
                ("aggs"@, formal::Json::List(seq![counted])),
                ("on_empty"@, on),
            ],
        ),
{
    let pairs = crate::made::each_pair(Seq::<(String, Term)>::empty());
    assert(pairs->List_0 =~= Seq::empty());
    assert(seq![("input"@, under), ("keys"@, pairs)] + Seq::empty() + seq![
        ("aggs"@, formal::Json::List(seq![counted])),
    ] + seq![("on_empty"@, on)] =~= seq![
        ("input"@, under),
        ("keys"@, formal::Json::List(Seq::empty())),
        ("aggs"@, formal::Json::List(seq![counted])),
        ("on_empty"@, on),
    ]);
}

} // verus!

verus! {

/// The field of an optional name.
pub open spec fn written_of(of: Option<String>) -> Option<Text> {
    match of {
        Some(of) => Some(of@),
        None => None,
    }
}

/// The reading of a call of `count()` is the count, of a field or of all, under a name.
pub open spec fn counts_as_read(call: Call, name: Text, of: Option<Text>) -> bool {
    count_reading(call) matches Some(reading) && reading.columns == seq![(name, true)] && forall|
        q: Stated,
        before: Events,
        after: Events,
    | #[trigger]
        (reading.gives)(q, before, after) == aggregates::count(q, before, of, false, name, after)
}

} // verus!

/// The column that a call of `count()` writes and the field it counts, where the call is
/// one that is read.
#[verus_spec(r =>
    ensures
        r matches Some(asked) ==> asked.0@.len() > 0 && (asked.1 matches Some(of) ==> of@.len()
            > 0) && counts_as_read(*call, asked.0@, written_of(asked.1)),
        r matches Some(asked) ==> switch(args_of(*call), "distinct"@, false) == Some(false),
        r matches Some(asked) ==> (asked.1 matches Some(of) ==> field_in(args_of(*call), "field"@)
            == Some(of@)) && (asked.1 is None ==> argument(args_of(*call), "field"@) is None),
)]
pub(in crate::cql) fn count_asked(call: &Call) -> Option<(String, Option<String>)> {
    count_written(call, false)
}

/// The same of a call that counts the events, or, where `distinct` holds, the different
/// values of a field.
#[verus_spec(r =>
    ensures
        r matches Some(asked) ==> asked.0@.len() > 0 && (asked.1 matches Some(of) ==> of@.len()
            > 0) && (distinct ==> asked.1 is Some) && (count_reading(*call) matches Some(reading)
            && reading.columns == seq![(asked.0@, true)] && forall|
            q: Stated,
            before: Events,
            after: Events,
        | #[trigger]
            (reading.gives)(q, before, after) == aggregates::count(
                q,
                before,
                written_of(asked.1),
                distinct,
                asked.0@,
                after,
            )),
        r matches Some(asked) ==> switch(args_of(*call), "distinct"@, false) == Some(distinct),
        r matches Some(asked) ==> (asked.1 matches Some(of) ==> field_in(args_of(*call), "field"@)
            == Some(of@)) && (asked.1 is None ==> argument(args_of(*call), "field"@) is None),
)]
pub(in crate::cql) fn count_written(
    call: &Call,
    distinct: bool,
) -> Option<(String, Option<String>)> {
    proof! {
        reveal_strlit("field");
        reveal_strlit("distinct");
        reveal_strlit("as");
    }
    let parameters = ["field", "distinct", "as"];
    if call.stray || !each_once(call, &parameters) {
        return None;
    }
    proof! {
        assert(parameters@.map_values(|one: &str| one@) =~= seq!["field"@, "distinct"@, "as"@]);
    }
    if switched(call, "distinct", false) != Some(distinct) {
        return None;
    }
    let name = match given(call, "as") {
        Some(arg) => {
            let text = text_written(arg)?;
            bare(text.as_str())
        }
        None => {
            proof! { reveal_strlit("_count"); }
            "_count".to_owned()
        }
    };
    let of = match given(call, "field") {
        Some(arg) => match field_written(arg) {
            Some(of) if !of.is_empty() => Some(of),
            _ => return None,
        },
        None => None,
    };
    if name.is_empty() || (distinct && of.is_none()) {
        return None;
    }
    Some((name, of))
}

/// The column that a call of `min()` or `max()` writes and the field it reads, where the call
/// is one that is read.
#[verus_spec(r =>
    ensures
        r matches Some(asked) ==> asked.0@.len() > 0 && asked.1@.len() > 0 && (one_field_read(
            extreme_kind(greatest),
            if greatest {
                aggregates::max_as()
            } else {
                aggregates::min_as()
            },
            args_of(*call),
            call.stray,
        ) matches Some(reading) && reads_as_column(
            reading,
            asked.0@,
            Worth::Furthest(asked.1@, greatest),
        )),
        r matches Some(asked) ==> field_in(args_of(*call), "field"@) == Some(asked.1@),
)]
pub(in crate::cql) fn extreme_asked(call: &Call, greatest: bool) -> Option<(String, String)> {
    proof! {
        reveal_strlit("field");
        reveal_strlit("as");
        reveal_strlit("_min");
        reveal_strlit("_max");
    }
    let parameters = ["field", "as"];
    if call.stray || !each_once(call, &parameters) {
        return None;
    }
    proof! {
        assert(parameters@.map_values(|one: &str| one@) =~= seq!["field"@, "as"@]);
    }
    let name = match given(call, "as") {
        Some(arg) => {
            let text = text_written(arg)?;
            bare(text.as_str())
        }
        None => {
            if greatest {
                "_max".to_owned()
            } else {
                "_min".to_owned()
            }
        }
    };
    let arg = given(call, "field")?;
    let of = match field_written(arg) {
        Some(of) if !of.is_empty() => of,
        _ => return None,
    };
    if name.is_empty() {
        return None;
    }
    Some((name, of))
}

/// The column that a call of `avg()` writes and the field it reads, where the call
/// is one that is read.
#[verus_spec(r =>
    ensures
        r matches Some(asked) ==> asked.0@.len() > 0 && asked.1@.len() > 0 && (one_field_read(
            OneField::Avg,
            aggregates::avg_as(),
            args_of(*call),
            call.stray,
        ) matches Some(reading) && reads_as_column(
            reading,
            asked.0@,
            Worth::Mean(asked.1@),
        )),
        r matches Some(asked) ==> field_in(args_of(*call), "field"@) == Some(asked.1@),
)]
pub(in crate::cql) fn mean_asked(call: &Call) -> Option<(String, String)> {
    proof! {
        reveal_strlit("field");
        reveal_strlit("as");
        reveal_strlit("_avg");
    }
    let parameters = ["field", "as"];
    if call.stray || !each_once(call, &parameters) {
        return None;
    }
    proof! {
        assert(parameters@.map_values(|one: &str| one@) =~= seq!["field"@, "as"@]);
    }
    let name = match given(call, "as") {
        Some(arg) => {
            let text = text_written(arg)?;
            bare(text.as_str())
        }
        None => "_avg".to_owned(),
    };
    let arg = given(call, "field")?;
    let of = match field_written(arg) {
        Some(of) if !of.is_empty() => of,
        _ => return None,
    };
    if name.is_empty() {
        return None;
    }
    Some((name, of))
}

verus! {

/// The function of one field that a step of `min()`, `max()` or `avg()` is of: the greatest
/// where the flag holds, and the mean where there is no flag.
pub(in crate::cql) open spec fn number_kind(kind: Option<bool>) -> OneField {
    match kind {
        Some(greatest) => extreme_kind(greatest),
        None => OneField::Avg,
    }
}

/// The name of its column where `as` names none.
pub(in crate::cql) open spec fn number_name(kind: Option<bool>) -> Text {
    match kind {
        Some(greatest) => if greatest {
            aggregates::max_as()
        } else {
            aggregates::min_as()
        },
        None => aggregates::avg_as(),
    }
}

/// What its column is worth.
pub(in crate::cql) open spec fn number_worth(kind: Option<bool>, field: Text) -> Worth {
    match kind {
        Some(greatest) => Worth::Furthest(field, greatest),
        None => Worth::Mean(field),
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// `count()` as a stage: a `group` of all rows with one aggregate. Where the
    /// call is not one that is read, the flow is as it was.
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
    pub(in crate::cql) fn count_step(&self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let Some((name, of)) = count_asked(call) else {
            return false;
        };
        proof_decl! {
            let ghost reading = count_reading(*call)->Some_0;
            let ghost name_of = name@;
        }
        proof_with! { Ghost(reading) }
        self.count_rows(name, of, call.at, flow, at);
        proof! {
            assert(reading.columns =~= seq![(name_of, true)]);
            assert(reading.columns.drop_last() =~= Seq::empty());
            reveal_with_fuel(flow::layouts::sets_in, 2);
            assert(flow.cols.layout() == flow::layouts::sets_in(gathered(), reading.columns));
        }
        true
    }

    /// The `group` of all rows that counts them, or those that have a field, under a name.
    /// It is a flow of every stage that may give what that count gives: `count()`, and
    /// `groupBy([])` with that count.
    #[verus_spec(
        with
            Ghost(reading): Ghost<Reading>,
        requires
            old(flow).told(self.query@, self.plans()),
            name@.len() > 0,
            of matches Some(of) ==> of@.len() > 0,
            forall|q: Stated, before: Events, after: Events|
                aggregates::count(q, before, written_of(of), false, name@, after)
                    ==> #[trigger] (reading.gives)(q, before, after),
        ensures
            final(flow).told(self.query@, self.plans()),
            staged(*final(flow)),
            final(flow).may() == flow::behind(old(flow).may(), alone(reading)),
            final(flow).cols.layout() == set_in(gathered(), name@, true),
    )]
    pub(in crate::cql) fn count_rows(
        &self,
        name: String,
        of: Option<String>,
        written: ByteSpan,
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        proof_decl! {
            let ghost was = *flow;
            let ghost (query, names) = (self.query@, self.plans());
            let ghost s = was.shape(query);
            let ghost asked: Option<Text> = written_of(of);
            let ghost column = column_of(name@);
        }
        proof_with! { Ghost(s) }
        let aggregate = self.count_aggregate(name.as_str(), of.as_ref(), &flow.cols, written);
        proof_decl! {
            let ghost counted = aggregate.formal();
            let ghost said: Said = count_said(asked);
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
        let mut cols = grouped_columns();
        cols.set(name.as_str(), true);
        proof_decl! { let ghost name_of = name@; }
        let present = vec![name];
        cols.present = Names::of_all(&present);
        flow.cols = cols;
        flow.aggregated = true;
        proof! {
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
            assert(t.cols == set_in(gathered(), name_of, true));
            assert(flow.cols.kept().1 =~= Seq::empty());
            assert(flow.cols.kept().0 =~= Set::empty().insert(name_of)) by {
                assert(crate::cql::names::texts_of(present@) =~= seq![name_of]);
                assert(seq![name_of].to_set() =~= Set::empty().insert(name_of)) by {
                    assert(seq![name_of][0] == name_of);
                }
            }
            assert forall|g: crate::told::plans::Ground, row: opentide_semantics::value::Record|
                #[trigger] (t.also)(g, row) == !(opentide_semantics::value::value_at(
                    row,
                    column_of(name_of),
                ) is Missing) by {
                assert(flow.cols.kept().0.contains(name_of));
            }
            let behind = flow::behind(was.said@, alone(reading));
            lemma_count_flows(node, names, s, was.said@, t, reading, asked, name_of);
            lemma_as_flows(flow.plan.formal(), node, names, t, behind);
            flow.said@ = behind;
            lemma_behind_closed(was.said@, alone(reading));
            assert(flow.told(query, names));
            assert(staged(*flow));
        }
    }

    /// The aggregate that is `count()` of all rows, or of those that have a field, under the
    /// name of its column, at its place.
    #[verus_spec(r =>
        with
            Ghost(s): Ghost<flow::Shape>,
        requires
            s.query == self.query@,
            s.cols == cols.layout(),
            name@.len() > 0,
            of matches Some(of) ==> of@.len() > 0,
        ensures
            says_of(self.plans(), s, r.formal(), column_of(name@), count_said(match of {
                Some(of) => Some(of@),
                None => None,
            })),
            says_in(self.plans(), s, r.formal(), column_of(name@), count_said(match of {
                Some(of) => Some(of@),
                None => None,
            })),
    )]
    pub(in crate::cql) fn count_aggregate(
        &self,
        name: &str,
        of: Option<&String>,
        cols: &Columns,
        written: ByteSpan,
    ) -> Aggregate {
        let column = stored(name);
        proof_decl! {
            let ghost (query, names) = (self.query@, self.plans());
        }
        let aggregate = match of {
            Some(of) => {
                let (read, _) = self.field(of, cols, written);
                proof_decl! { let ghost term = read; }
                proof! {
                    assert(flow::worth_there(
                        names,
                        query,
                        s.cols,
                        term,
                        |q: super::super::meaning::Asked| field(q, of@),
                    ));
                }
                Aggregate::new(&column, Agg::Count(read))
            }
            None => Aggregate::new(&column, Agg::Rows),
        };
        proof_decl! { let ghost made = aggregate.formal(); }
        let aggregate = aggregate.at(self.s.place(written), self.s.via());
        proof! {
            assert(column@ == column_of(name@));
            match of {
                Some(of) => {
                    let term = choose|term: Term| made == #[trigger] crate::made::nodes::aggregate_json(
                        column@,
                        Agg::Count(term),
                    ) && flow::worth_there(
                        names,
                        query,
                        s.cols,
                        term,
                        |q: super::super::meaning::Asked| field(q, of@),
                    );
                    lemma_says_values(names, s, aggregate.formal(), column@, of@, term);
                    lemma_in_values(names, s, aggregate.formal(), column@, of@, term);
                }
                None => {
                    lemma_says_all(names, s, aggregate.formal(), column@);
                    lemma_in_all(names, s, aggregate.formal(), column@);
                }
            }
        }
        aggregate
    }

    /// The aggregate that is `min()` or `max()` of a field, of rows with these columns, under
    /// the name of its column.
    #[verus_spec(r =>
        with
            Ghost(s): Ghost<flow::Shape>,
        requires
            s.query == self.query@,
            s.cols == cols.layout(),
            name@.len() > 0,
            of@.len() > 0,
        ensures
            says_of(self.plans(), s, r.formal(), column_of(name@), says_extreme(of@, greatest)),
            says_in(self.plans(), s, r.formal(), column_of(name@), says_extreme(of@, greatest)),
    )]
    pub(in crate::cql) fn extreme_aggregate(
        &self,
        name: &str,
        of: &str,
        greatest: bool,
        cols: &Columns,
        written: ByteSpan,
    ) -> Aggregate {
        let column = stored(name);
        proof_decl! {
            let ghost (query, names) = (self.query@, self.plans());
            let ghost cols_g = cols.layout();
            let ghost says = |q: Asked| field(q, of@);
        }
        let (read, _) = self.field(of, cols, written);
        proof! {
            assert(flow::worth_there(names, query, cols_g, read, says));
            lemma_settled_field(names, query, cols_g, of@);
        }
        proof_with! { Ghost(cols_g), Ghost(says) }
        let number = self.number_of_key(&read, written);
        proof_decl! { let ghost number_g = number; }
        let aggregate = if greatest {
            Aggregate::new(&column, Agg::Max(number))
        } else {
            Aggregate::new(&column, Agg::Min(number))
        };
        proof_decl! { let ghost made = aggregate.formal(); }
        let aggregate = aggregate.at(self.s.place(written), self.s.via());
        proof! {
            assert(column@ == column_of(name@));
            assert(made == aggregate_json(
                column@,
                if greatest {
                    Agg::Max(number_g)
                } else {
                    Agg::Min(number_g)
                },
            ));
            lemma_says_extreme(names, s, aggregate.formal(), column@, of@, number_g, greatest);
            lemma_in_extreme(names, s, aggregate.formal(), column@, of@, number_g, greatest);
        }
        aggregate
    }

    /// The aggregate of `avg()` of a field.
    #[verus_spec(r =>
        with
            Ghost(s): Ghost<flow::Shape>,
        requires
            s.query == self.query@,
            s.cols == cols.layout(),
            name@.len() > 0,
            of@.len() > 0,
        ensures
            says_of(self.plans(), s, r.formal(), column_of(name@), says_mean(of@)),
            says_in(self.plans(), s, r.formal(), column_of(name@), says_mean(of@)),
    )]
    pub(in crate::cql) fn mean_aggregate(
        &self,
        name: &str,
        of: &str,
        cols: &Columns,
        written: ByteSpan,
    ) -> Aggregate {
        let column = stored(name);
        proof_decl! {
            let ghost (query, names) = (self.query@, self.plans());
            let ghost cols_g = cols.layout();
            let ghost says = |q: Asked| field(q, of@);
        }
        let (read, _) = self.field(of, cols, written);
        proof! {
            assert(flow::worth_there(names, query, cols_g, read, says));
            lemma_settled_field(names, query, cols_g, of@);
        }
        proof_with! { Ghost(cols_g), Ghost(says) }
        let number = self.number_of_key(&read, written);
        proof_decl! { let ghost number_g = number; }
        let aggregate = Aggregate::new(&column, Agg::Avg(number));
        proof_decl! { let ghost made = aggregate.formal(); }
        let aggregate = aggregate.at(self.s.place(written), self.s.via());
        proof! {
            assert(column@ == column_of(name@));
            assert(made == aggregate_json(column@, Agg::Avg(number_g)));
            lemma_says_mean(names, s, aggregate.formal(), column@, of@, number_g);
            lemma_in_mean(names, s, aggregate.formal(), column@, of@, number_g);
        }
        aggregate
    }

    /// `min()`, `max()` or `avg()` as a stage: a `group` of all rows with one aggregate, of the
    /// number that each row's field is. Where the call is not one that is read, the flow is as it
    /// was.
    #[verus_spec(r =>
        requires
            old(flow).told(self.query@, self.plans()),
        ensures
            r ==> final(flow).told(self.query@, self.plans()) && staged(*final(flow)) && (
            one_field_read(
                number_kind(kind),
                number_name(kind),
                args_of(*call),
                call.stray,
            ) matches Some(reading) && final(flow).may() == flow::behind(
                old(flow).may(),
                alone(reading),
            ) && final(flow).cols.layout() == flow::layouts::sets_in(gathered(), reading.columns)),
            !r ==> *final(flow) == *old(flow),
    )]
    #[expect(
        clippy::let_and_return,
        reason = "the ghost argument goes with a statement"
    )]
    #[expect(clippy::too_many_lines, reason = "most of its lines are its proof")]
    pub(in crate::cql) fn number_step(
        &self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
        kind: Option<bool>,
    ) -> bool {
        let asked = match kind {
            Some(greatest) => extreme_asked(call, greatest),
            None => mean_asked(call),
        };
        let Some((name, of)) = asked else {
            return false;
        };
        proof_decl! {
            let ghost column = column_of(name@);
            let ghost was = *flow;
            let ghost (query, names) = (self.query@, self.plans());
            let ghost s = was.shape(query);
        }
        let aggregate = match kind {
            Some(greatest) => {
                proof_with! { Ghost(s) }
                let made = self.extreme_aggregate(
                    name.as_str(),
                    of.as_str(),
                    greatest,
                    &flow.cols,
                    call.at,
                );
                made
            }
            None => {
                proof_with! { Ghost(s) }
                let made = self.mean_aggregate(name.as_str(), of.as_str(), &flow.cols, call.at);
                made
            }
        };
        proof_decl! {
            let ghost counted = aggregate.formal();
            let ghost w = number_worth(kind, of@);
            let ghost said: Said = said_by(w);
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
        let mut cols = grouped_columns();
        cols.set(name.as_str(), true);
        proof_decl! { let ghost name_of = name@; }
        flow.cols = cols;
        flow.aggregated = true;
        proof! {
            let of_call = one_field_read(number_kind(kind), number_name(kind), args_of(*call), call.stray);
            assert(of_call is Some);
            let reading = of_call->Some_0;
            assert(reads_as_column(reading, name_of, w));
            assert forall|q: Stated, before: Events, after: Events| #[trigger]
                (reading.gives)(q, before, after) == gives_by(w, q, before, name_of, after) by {}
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
            assert(t.cols == set_in(gathered(), name_of, true));
            assert(flow.cols.kept().1 =~= Seq::empty());
            assert(flow.cols.kept().0 =~= Set::empty());
            assert forall|g: crate::told::plans::Ground, row: opentide_semantics::value::Record|
                #[trigger] (t.also)(g, row) by {
                assert(flow.cols.kept().0.contains(name_of) == false);
            }
            let behind = flow::behind(was.said@, alone(reading));
            lemma_number_flows(node, names, s, was.said@, t, reading, w, name_of);
            lemma_as_flows(flow.plan.formal(), node, names, t, behind);
            flow.said@ = behind;
            lemma_behind_closed(was.said@, alone(reading));
            assert(flow.told(query, names));
            assert(staged(*flow));
            assert(of_call == Some(reading));
            assert(flow.may() == behind);
            assert(flow.cols.layout() == flow::layouts::sets_in(gathered(), reading.columns)) by {
                assert(reading.columns =~= seq![(name_of, true)]);
                assert(reading.columns.drop_last() =~= Seq::empty());
                reveal_with_fuel(flow::layouts::sets_in, 2);
            }
        }
        true
    }

    /// An aggregate function as a stage: each form that a step here proves, and whatever
    /// else is one of the functions that `aggregate_rest` has until its proof.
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
                (aggregate_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] flow::behind(old(flow).may(), s)
                    && (call.name@ == "top"@ ==> gives_order(*call, s, final(flow).cols.kept().2)),
    )]
    #[expect(clippy::too_many_lines, reason = "most of its lines are its proof")]
    pub(in crate::cql) fn aggregate_entry(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        proof_decl! {
            let ghost (query, depth, layout) = (self.query@, self.depth as nat, flow.cols.layout());
            let ghost was = flow.may();
        }
        proof! { lemma_not_top(call.name@); }
        if call.name.as_str() == "count" {
            let before = flow.cols.clone();
            if self.count_step(call, flow, at) || self.distinct_step(call, flow, at) {
                // The rows from here on have columns of their own.
                self.closes(&before);
                proof! {
                    reveal_strlit("count");
                    reveal_strlit("appendAggregation");
                    assert(call.name@ == "count"@);
                    assert(call.name@ != "appendAggregation"@);
                    let reading = count_reading(*call)->Some_0;
                    reveal_with_fuel(called_reading, 2);
                    assert(called_reading(layout, call.name@, args_of(*call), call.stray, depth) == count_reading(*call));
                    let s = alone(reading);
                    assert(aggregate_means(query, layout, *call, depth, s, flow.cols.layout()));
                    assert(flow.may() == flow::behind(was, s));
                    assert(has_all(self.plans(), self.plans()));
                }
                return;
            }
        }
        let greatest = call.name.as_str() == "max";
        let mean = call.name.as_str() == "avg";
        if greatest || mean || call.name.as_str() == "min" {
            let kind = if mean { None } else { Some(greatest) };
            let before = flow.cols.clone();
            if self.number_step(call, flow, at, kind) {
                // The rows from here on have columns of their own.
                self.closes(&before);
                proof! {
                    reveal_strlit("count");
                    reveal_strlit("sum");
                    reveal_strlit("avg");
                    reveal_strlit("min");
                    reveal_strlit("max");
                    reveal_strlit("appendAggregation");
                    assert(call.name@ == if mean { "avg"@ } else if greatest { "max"@ } else { "min"@ });
                    assert("avg"@[0] == 'a' && "sum"@[0] == 's' && "min"@[0] == 'm' && "max"@[0] == 'm');
                    assert("min"@[1] == 'i' && "max"@[1] == 'a' && "count"@.len() == 5);
                    assert(call.name@ != "appendAggregation"@);
                    assert(call.name@ != "count"@);
                    reveal_with_fuel(called_reading, 2);
                    let (field_kind, left_out) = (number_kind(kind), number_name(kind));
                    assert(one_field_of(call.name@) == Some((field_kind, left_out)));
                    let reading = one_field_read(field_kind, left_out, args_of(*call), call.stray)->Some_0;
                    assert(called_reading(layout, call.name@, args_of(*call), call.stray, depth) == Some(reading));
                    let s = alone(reading);
                    assert(aggregate_means(query, layout, *call, depth, s, flow.cols.layout()));
                    assert(flow.may() == flow::behind(was, s));
                    assert(has_all(self.plans(), self.plans()));
                }
                return;
            }
        }
        if call.name.as_str() == "selectLast" {
            let before = flow.cols.clone();
            if self.latest_step(call, flow, at) {
                // The rows from here on have columns of their own.
                self.closes(&before);
                proof! {
                    lemma_select_last_called(layout, *call, depth);
                    let reading = select_last_read(args_of(*call), call.stray)->Some_0;
                    let s = alone(reading);
                    assert(aggregate_means(query, layout, *call, depth, s, flow.cols.layout()));
                    assert(flow.may() == flow::behind(was, s));
                    assert(has_all(self.plans(), self.plans()));
                }
                return;
            }
        }
        let greatest = call.name.as_str() == "selectFromMax";
        if greatest || call.name.as_str() == "selectFromMin" {
            let before = flow.cols.clone();
            if self.picked_step(call, flow, at, greatest) {
                // The rows from here on have columns of their own.
                self.closes(&before);
                proof! {
                    reveal_strlit("count");
                    reveal_strlit("sum");
                    reveal_strlit("avg");
                    reveal_strlit("min");
                    reveal_strlit("max");
                    reveal_strlit("range");
                    reveal_strlit("stdDev");
                    reveal_strlit("percentile");
                    reveal_strlit("collect");
                    reveal_strlit("selectLast");
                    reveal_strlit("selectFromMax");
                    reveal_strlit("selectFromMin");
                    reveal_strlit("appendAggregation");
                    assert(call.name@ == if greatest { "selectFromMax"@ } else { "selectFromMin"@ });
                    assert("selectFromMax"@[11] == 'a' && "selectFromMin"@[11] == 'i');
                    assert("selectFromMax"@[0] == 's' && "selectLast"@.len() == 10);
                    assert("selectFromMax"@.len() == 13 && "appendAggregation"@.len() == 17);
                    assert(call.name@ != "appendAggregation"@);
                    reveal_with_fuel(called_reading, 2);
                    let reading = select_from_read(args_of(*call), call.stray, greatest)->Some_0;
                    assert(one_field_of(call.name@) is None);
                    assert(called_reading(layout, call.name@, args_of(*call), call.stray, depth) == Some(reading));
                    let s = alone(reading);
                    assert(aggregate_means(query, layout, *call, depth, s, flow.cols.layout()));
                    assert(flow.may() == flow::behind(was, s));
                    assert(has_all(self.plans(), self.plans()));
                }
                return;
            }
        }
        if call.name.as_str() == "sum" && self.sum_step(call, flow, at) {
            proof! {
                reveal_strlit("count");
                reveal_strlit("sum");
                reveal_strlit("avg");
                reveal_strlit("min");
                reveal_strlit("max");
                reveal_strlit("appendAggregation");
                assert("avg"@[0] == 'a' && "sum"@[0] == 's' && "min"@[0] == 'm' && "max"@[0] == 'm');
                assert("count"@.len() == 5);
                assert(call.name@ != "appendAggregation"@ && call.name@ != "count"@);
                reveal_with_fuel(called_reading, 2);
                assert(one_field_of(call.name@) == Some((OneField::Sum, aggregates::sum_as())));
                let reading = one_field_read(OneField::Sum, aggregates::sum_as(), args_of(*call), call.stray)->Some_0;
                assert(called_reading(layout, call.name@, args_of(*call), call.stray, depth) == Some(reading));
                let s = alone(reading);
                assert(aggregate_means(query, layout, *call, depth, s, flow.cols.layout()));
                assert(flow.may() == flow::behind(was, s));
                assert(has_all(self.plans(), self.plans()));
            }
            return;
        }
        if call.name.as_str() == "collect" && self.collect_step(call, flow, at) {
            proof! {
                reveal_strlit("count");
                reveal_strlit("sum");
                reveal_strlit("avg");
                reveal_strlit("min");
                reveal_strlit("max");
                reveal_strlit("collect");
                reveal_strlit("appendAggregation");
                lemma_collect_called(layout, *call, depth);
                let reading = collect_read(args_of(*call), call.stray)->Some_0;
                let s = alone(reading);
                assert(aggregate_means(query, layout, *call, depth, s, flow.cols.layout()));
                assert(flow.may() == flow::behind(was, s));
                assert(has_all(self.plans(), self.plans()));
            }
            return;
        }
        if call.name.as_str() == "stats" && self.stats_list_step(call, flow) {
            proof! {
                let s = choose|s: Stage|
                    aggregate_means(query, layout, *call, depth, s, flow.cols.layout())
                        && flow.may() == #[trigger] flow::behind(was, s);
                assert(has_all(self.plans(), self.plans()));
            }
            return;
        }
        if call.name.as_str() == "groupBy"
            && (self.group_count_step(call, flow, at)
                || self.group_all_step(call, flow, at)
                || self.group_function_step(call, flow, at)
                || self.group_lists_step(call, flow, at))
        {
            proof! {
                let s = choose|s: Stage|
                    aggregate_means(query, layout, *call, depth, s, flow.cols.layout())
                        && flow.may() == #[trigger] flow::behind(was, s);
                assert(has_all(self.plans(), self.plans()));
            }
            return;
        }
        if call.name.as_str() == "top" && self.top_step(call, flow, at) {
            proof! {
                let s = choose|s: Stage|
                    aggregate_means(query, layout, *call, depth, s, flow.cols.layout())
                        && flow.may() == #[trigger] flow::behind(was, s);
                assert(has_all(self.plans(), self.plans()));
            }
            return;
        }
        self.aggregate_rest(call, flow, at);
    }
}
