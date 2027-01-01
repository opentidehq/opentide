//! `sum()` of one field, as a stage and in `groupBy()`: the aggregate that adds the casts of the values to
//! reals under a scratch column, and the `map` that puts there what a sum of no number is.
use opentide_core::ByteSpan;
use opentide_cql::reading::Call;
use vstd::prelude::*;

use super::super::super::Columns;
use super::super::super::Flow;
use super::super::super::Lowerer;
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
use super::super::folds::grouped_columns;
#[cfg(verus_keep_ghost)]
use super::super::folds::lemma_group_node;
#[cfg(verus_keep_ghost)]
use super::collects_all::{
    counted_said, lemma_collected_folded, lemma_of_from_in, row_has, said_hold,
};
use super::lists::{Column, Function, sum_asked};
#[cfg(verus_keep_ghost)]
use crate::cql::flow;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::aggregates::general::{general_node, general_row};
#[cfg(verus_keep_ghost)]
use crate::cql::flow::aggregates::general_mapped::{
    lemma_general_at, lemma_general_holds, lemma_general_mapped_flows, remade, said_all,
};
#[cfg(verus_keep_ghost)]
use crate::cql::flow::aggregates::general_meant::answers;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::aggregates::groups::{can_group, text_said};
#[cfg(verus_keep_ghost)]
use crate::cql::flow::aggregates::members::says_in;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::bridge::lemma_worth_there;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::columns::lemma_columns_apart;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::columns::set_in;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::fit;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::folds::Said;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::folds::{Holds, folded, lemma_folds_flows, read_from, row_event};
#[cfg(verus_keep_ghost)]
use crate::cql::flow::folds::{grouped_row, lemma_group_folds, on_none, row_of};
#[cfg(verus_keep_ghost)]
use crate::cql::flow::folds_count::{a_row_of_none, says_all};
#[cfg(verus_keep_ghost)]
use crate::cql::flow::folds_extreme::lemma_settled_field;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::folds_list::reads_as_column;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::folds_list::{Worth, columns_named, gives_by, said_by};
#[cfg(verus_keep_ghost)]
use crate::cql::flow::folds_list::{
    headed, lemma_column_gives, lemma_list_row, none_rows, numeric, only_field, own_names, part,
    stands, typed,
};
#[cfg(verus_keep_ghost)]
use crate::cql::flow::folds_noughts::lemma_grouped_columns;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::folds_noughts::set_names;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::folds_sum::nothing_sum;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::folds_sum::{
    cast_real, lemma_in_sum, lemma_sum_shown, says_sum, says_summed, summed_shown,
};
#[cfg(verus_keep_ghost)]
use crate::cql::flow::layouts::sets_in;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::sort_reads::lemma_number_term;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::sort_terms::{either_json, lemma_picks_open, picks, taken_of};
#[cfg(verus_keep_ghost)]
use crate::cql::flow::ways::by_keys;
#[cfg(verus_keep_ghost)]
use crate::cql::lemma_plans_vendors;
#[cfg(verus_keep_ghost)]
use crate::cql::meaning::args_of;
#[cfg(verus_keep_ghost)]
use crate::cql::meaning::{Asked as Read, column_of, field};
#[cfg(verus_keep_ghost)]
use crate::cql::read::known_number;
#[cfg(verus_keep_ghost)]
use crate::cql::stages::Asked;
#[cfg(verus_keep_ghost)]
use crate::cql::stages::Event;
#[cfg(verus_keep_ghost)]
use crate::cql::stages::Events;
#[cfg(verus_keep_ghost)]
use crate::cql::stages::aggregates;
#[cfg(verus_keep_ghost)]
use crate::cql::stages::aggregates::numbers_of;
#[cfg(verus_keep_ghost)]
use crate::cql::stages::read::aggregates::{OneField, gathered, one_field_read};
#[cfg(verus_keep_ghost)]
use crate::cql::stages::read::aggregates::{Reading, alone, as_function};
#[cfg(verus_keep_ghost)]
use crate::cql::stages::read::columns::rows_asked;
use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Choice, Constant, Keys, Op, Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{each_pair, says_plan, says_term};
use crate::placed;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names};
#[cfg(verus_keep_ghost)]
use crate::told::{second, worth};
use crate::words::Kind as Cast;
use crate::words::OnEmpty;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::one;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, holds, value_at};

verus! {

/// Whether a value is one that the scratch column of a sum may hold.
pub(super) open spec fn fine(v: Value) -> bool {
    v is Real || v is Missing || v == Value::Str("nothing"@)
}

/// In a list of functions with a count or a sum, the maps of `sum()` leave the row that the
/// columns of no events are taken out of.
pub(super) proof fn lemma_summed_for_counted(
    names: Seq<Text>,
    under: Seq<Text>,
    said: Seq<Said>,
    rows: Text,
    worths: Seq<Worth>,
    c: int,
    scratch: Text,
    summed: Text,
)
    requires
        0 <= c < names.len(),
        under == names.update(c, scratch).push(rows),
        worths.len() == names.len(),
        worths[c] == Worth::Sum(summed),
        said.len() == names.len() + 1,
        said[c] == says_summed(summed),
        said[names.len() as int] == says_all(),
        forall|i: int| 0 <= i < names.len() && i != c ==> #[trigger] said[i] == said_by(worths[i]),
    ensures
        forall|g: Ground, read: Events, values: Seq<Value>, row: Record|
            #![trigger said_hold(said, g.env, read, values), counted_said(names, rows, worths)(g, read, row)]
            said_hold(said, g.env, read, values) && row_has(
                under.update(c, names[c]),
                values.update(c, summed_shown(g.env, values[c])),
                row,
            ) ==> counted_said(names, rows, worths)(g, read, row),
{
    let n = names.len() as int;
    let finals = under.update(c, names[c]);
    assert(finals =~= names.push(rows));
    assert forall|g: Ground, read: Events, values: Seq<Value>, row: Record|
        #![trigger said_hold(said, g.env, read, values), counted_said(names, rows, worths)(g, read, row)]
        said_hold(said, g.env, read, values) && row_has(
            under.update(c, names[c]),
            values.update(c, summed_shown(g.env, values[c])),
            row,
        ) implies counted_said(names, rows, worths)(g, read, row) by {
        let full = values.update(c, summed_shown(g.env, values[c]));
        let mine = full.take(n);
        assert(said[c](g.env, read, values[c]));
        lemma_sum_shown(summed, g.env, read, values[c]);
        assert forall|i: int| 0 <= i < n implies value_at(row, column_of(#[trigger] names[i]))
            == mine[i] && holds(row, column_of(names[i])) by {
            assert(finals[i] == names[i]);
        }
        assert forall|i: int| 0 <= i < n implies said_by(#[trigger] worths[i])(
            g.env,
            read,
            mine[i],
        ) by {
            if i != c {
                assert(said[i](g.env, read, values[i]));
                assert(said[i] == said_by(worths[i]));
            }
        }
        assert(finals[n] == rows);
        assert(said[n](g.env, read, values[n]));
        assert(holds(row, column_of(rows)) && value_at(row, column_of(rows)) == full[n]);
        assert forall|x: Text| #[trigger]
            value_at(row, x) is Missing || x == column_of(rows) || exists|i: int|
                0 <= i < names.len() && x == column_of(#[trigger] names[i]) by {
            if !(value_at(row, x) is Missing) && x != column_of(rows) {
                let i = choose|i: int|
                    0 <= i < finals.len() && x == column_of(#[trigger] finals[i]);
                assert(finals[i] == names[i]);
            }
        }
        assert(flow::folds_noughts::of_grouped(names, rows, worths, g, read, row, mine));
    }
}

/// A `group` with a scratch column for `sum()`, and the two `map`s over it, are a flow
/// of `groupBy()` with its functions.
pub(super) proof fn lemma_summed_flows(
    grouped: formal::Json,
    placed: formal::Json,
    mapped: formal::Json,
    again: formal::Json,
    dropped: formal::Json,
    input: formal::Json,
    set: Seq<(String, Term)>,
    drop: Seq<String>,
    names_p: Names,
    s: flow::Shape,
    may: flow::May,
    t: flow::Shape,
    fields: Seq<Text>,
    pairs: Seq<(String, Term)>,
    aggs: Seq<formal::Json>,
    names: Seq<Text>,
    said: Seq<Said>,
    finals: Seq<Text>,
    final_said: Seq<Said>,
    c: int,
    scratch: Text,
    name: Text,
    f: Text,
    limit: formal::Json,
    most: u32,
    inner: Reading,
    reading: Reading,
)
    requires
        general_node(grouped, input, each_pair(pairs), aggs, limit),
        forall|p: means::Plan| #[trigger] says_plan(placed, p) ==> says_plan(grouped, p),
        is_node(mapped, "map"@, seq![("input"@, placed), ("set"@, each_pair(set))]),
        forall|p: means::Plan| #[trigger] says_plan(again, p) ==> says_plan(mapped, p),
        is_node(
            dropped,
            "map"@,
            seq![
                ("input"@, again),
                ("set"@, each_pair(Seq::empty())),
                ("drop"@, crate::made::each(drop)),
            ],
        ),
        flow::flows(input, names_p, s, may),
        can_group(fields),
        most >= 1,
        pairs.len() == fields.len(),
        forall|f: int|
            0 <= f < fields.len() ==> (#[trigger] pairs[f]).0@ == column_of(fields[f])
                && flow::worth_there(names_p, s.query, s.cols, pairs[f].1, text_said(fields[f])),
        aggs.len() == names.len(),
        said.len() == names.len(),
        forall|k: int|
            0 <= k < aggs.len() ==> says_in(
                names_p,
                s,
                #[trigger] aggs[k],
                column_of(names[k]),
                said[k],
            ),
        limit == most.formal() || exists|who: crate::form::From| #[trigger]
            crate::made::nodes::by_whom(most.formal(), who) == limit,
        // The columns: those behind the nodes are those of the `group`, but for one.
        0 <= c < finals.len(),
        names == finals.update(c, scratch),
        finals[c] == name,
        (fields + finals).no_duplicates(),
        (fields + names).no_duplicates(),
        column_of(scratch) != column_of(name),
        set.len() == 1,
        set[0].0@ == column_of(name),
        drop.map_values(|one: String| one@) == seq![column_of(scratch)],
        forall|w: World, here: Scope|
            holds(here.row, column_of(scratch)) && fine(value_at(here.row, column_of(scratch)))
                ==> #[trigger] crate::told::worth(
                w,
                set[0].1,
                here,
                summed_shown(w.env, value_at(here.row, column_of(scratch))),
            ),
        final_said.len() == finals.len(),
        said[c] == says_summed(f),
        final_said[c] == says_sum(f),
        forall|j: int| 0 <= j < finals.len() && j != c ==> #[trigger] final_said[j] == said[j],
        t.by == flow::ways::by_keys(Seq::empty(), false),
        forall|g: Ground| #[trigger]
            answers(g, t, fields, finals, final_said, as_function(rows_asked(g), inner)),
        forall|q: Asked, before: Events, after: Events|
            aggregates::group_by(q, before, fields, as_function(q, inner), most as nat, after)
                ==> #[trigger] (reading.gives)(q, before, after),
    ensures
        flow::flows(dropped, names_p, t, flow::behind(may, alone(reading))),
{
    hide(general_node);
    hide(answers);
    let column = column_of(scratch);
    let gone = drop.map_values(|one: String| one@);
    let of = set_names(set);
    assert(of =~= seq![column_of(name)]);
    assert(gone =~= seq![column]);
    let vals = |e: Env, row: Record| seq![summed_shown(e, value_at(row, column))];
    let turned = |e: Env, got: Seq<Value>| got.update(c, summed_shown(e, got[c]));
    lemma_summed_remade(fields, names, finals, c, scratch, name, vals, turned);
    assert forall|w: World, here: Scope, values: Seq<Value>, got: Seq<Value>, read: Events, i: int|
        #![trigger set[i], crate::told::worth(w, set[i].1, here, vals(w.env, here.row)[i]), said_all(said, w.env, read, got), general_row(fields, values, names, got)]
        values.len() == fields.len() && got.len() == names.len() && here.row == general_row(
            fields,
            values,
            names,
            got,
        ) && said_all(said, w.env, read, got) && 0 <= i < set.len() implies crate::told::worth(
        w,
        set[i].1,
        here,
        vals(w.env, here.row)[i],
    ) by {
        lemma_general_holds(fields, values, names, got, column);
        lemma_general_at(fields, values, names, got);
        assert(names[c] == scratch);
        assert(said[c](w.env, read, got[c]));
        assert(value_at(here.row, column) == got[c]);
    }
    assert forall|e: Env, read: Events, got: Seq<Value>|
        got.len() == names.len() && #[trigger] said_all(said, e, read, got) implies said_all(
        final_said,
        e,
        read,
        turned(e, got),
    ) by {
        assert forall|j: int| 0 <= j < final_said.len() implies (#[trigger] final_said[j])(
            e,
            read,
            turned(e, got)[j],
        ) by {
            assert(said[j](e, read, got[j]));
            if j == c {
                lemma_sum_shown(f, e, read, got[c]);
            }
        }
    }
    assert forall|e: Env, row: Record| (#[trigger] vals(e, row)).len() == set.len() by {}
    lemma_general_mapped_flows(
        grouped,
        placed,
        mapped,
        again,
        dropped,
        input,
        set,
        drop,
        names_p,
        s,
        may,
        t,
        fields,
        pairs,
        aggs,
        names,
        said,
        finals,
        final_said,
        vals,
        turned,
        limit,
        most,
        inner,
        reading,
    );
}

/// The columns of `groupBy()` with `sum()` are made as the two `map`s make them.
proof fn lemma_summed_remade(
    fields: Seq<Text>,
    names: Seq<Text>,
    finals: Seq<Text>,
    c: int,
    scratch: Text,
    name: Text,
    vals: spec_fn(Env, Record) -> Seq<Value>,
    turned: spec_fn(Env, Seq<Value>) -> Seq<Value>,
)
    requires
        0 <= c < finals.len(),
        names == finals.update(c, scratch),
        finals[c] == name,
        (fields + finals).no_duplicates(),
        (fields + names).no_duplicates(),
        column_of(scratch) != column_of(name),
        forall|e: Env, row: Record| #[trigger]
            vals(e, row) == seq![summed_shown(e, value_at(row, column_of(scratch)))],
        forall|e: Env, got: Seq<Value>| #[trigger]
            turned(e, got) == got.update(c, summed_shown(e, got[c])),
    ensures
        remade(
            fields,
            names,
            finals,
            seq![column_of(name)],
            seq![column_of(scratch)],
            vals,
            turned,
        ),
{
    reveal(remade);
    let of = seq![column_of(name)];
    let gone = seq![column_of(scratch)];
    let n = fields.len() as int;
    assert(of[0] == column_of(name));
    assert(gone[0] == column_of(scratch));
    assert forall|f: int| 0 <= f < fields.len() implies !gone.contains(
        column_of(#[trigger] fields[f]),
    ) && !of.contains(column_of(fields[f])) by {
        assert((fields + names)[f] == fields[f] && (fields + names)[n + c] == scratch);
        assert((fields + finals)[f] == fields[f] && (fields + finals)[n + c] == name);
        lemma_columns_apart(fields[f], scratch);
        lemma_columns_apart(fields[f], name);
    }
    assert forall|k: int| 0 <= k < finals.len() implies !gone.contains(
        column_of(#[trigger] finals[k]),
    ) && (of.contains(column_of(finals[k])) || names.contains(finals[k])) by {
        if k != c {
            assert((fields + names)[n + k] == finals[k] && (fields + names)[n + c] == scratch);
            lemma_columns_apart(finals[k], scratch);
            assert(names[k] == finals[k]);
        }
    }
    assert forall|j: int| 0 <= j < names.len() implies gone.contains(column_of(#[trigger] names[j]))
        || finals.contains(names[j]) by {
        if j != c {
            assert(finals[j] == names[j]);
        }
    }
    assert forall|i: int| 0 <= i < of.len() implies exists|k: int|
        0 <= k < finals.len() && column_of(#[trigger] finals[k]) == #[trigger] of[i] by {
        assert(column_of(finals[c]) == of[i]);
    }
    assert forall|e: Env, values: Seq<Value>, got: Seq<Value>, k: int|
        values.len() == fields.len() && got.len() == names.len() && 0 <= k
            < finals.len() implies #[trigger] turned(e, got)[k] == {
        let row = #[trigger] general_row(fields, values, names, got);
        let at = column_of(finals[k]);
        if of.contains(at) {
            vals(e, row)[crate::cql::flow::maps::last_of(of, at)]
        } else {
            value_at(row, at)
        }
    } by {
        let row = general_row(fields, values, names, got);
        let at = column_of(finals[k]);
        lemma_general_at(fields, values, names, got);
        assert(names[c] == scratch);
        if k == c {
            assert(of.contains(at));
            crate::cql::flow::layouts::lemma_last(of, at);
        } else {
            assert((fields + finals)[n + k] == finals[k] && (fields + finals)[n + c] == name);
            lemma_columns_apart(finals[k], name);
            assert(!of.contains(at));
            assert(names[k] == finals[k]);
        }
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// `sum()` of one field as a stage: a `group` of all rows that adds the casts of the
    /// values under a scratch column, a `map` that puts there what a sum of no number is and
    /// one that drops the column. Where the call is another, or the field holds a number, the
    /// flow is as it was.
    #[verus_spec(r =>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans()) && staged(*final(flow))
                && (one_field_read(OneField::Sum, aggregates::sum_as(), args_of(*call), call.stray) matches Some(reading)
                && final(flow).may() == flow::behind(old(flow).may(), alone(reading))
                && final(flow).cols.layout() == sets_in(gathered(), reading.columns)),
            !r ==> *final(flow) == *old(flow),
    )]
    #[expect(clippy::too_many_lines, reason = "most of its lines are its proof")]
    pub(in crate::cql) fn sum_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let Some((name, of)) = sum_asked(call) else {
            return false;
        };
        let column = Column {
            name: name.clone(),
            of: Function::Sum(of.clone()),
            at: call.at,
        };
        proof_decl! { let ghost one = column; }
        let columns = vec![column];
        proof! { assert(columns@[0] == one); }
        if !self.counts_texts(columns.as_slice(), &flow.cols, at) {
            return false;
        }
        proof! {
            assert(columns@[0].of matches Function::Sum(f) && f@ == of@);
            assert(!known_number(flow.cols.layout(), of@));
        }
        let scratch = self.name("sum");
        if scratch.is_empty() || scratch.as_str() == name.as_str() {
            return false;
        }
        proof_decl! {
            let ghost was = *flow;
            let ghost (query, plans) = (self.query@, self.plans());
            let ghost s = was.shape(query);
            let ghost names = seq![name@];
            let ghost under_names = seq![scratch@];
            let ghost w = Worth::Sum(of@);
            let ghost said: Seq<Said> = seq![says_summed(of@)];
        }
        proof_with! { Ghost(s) }
        let aggregate = self.sum_aggregate(scratch.as_str(), of.as_str(), &flow.cols, call.at);
        proof_decl! {
            let ghost counted = aggregate.formal();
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
        proof_decl! { let ghost placed_g = flow.plan.formal(); }
        let term = self.sum_shown(scratch.as_str(), call.at);
        let made = vec![(stored(name.as_str()), term)];
        proof_decl! { let ghost set_g = made@; }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        let mapped = input.map(made);
        proof_decl! { let ghost mapped_g = mapped.formal(); }
        let again = placed::plan(&self.s, mapped, at);
        proof_decl! { let ghost again_g = again.formal(); }
        let gone = vec![stored(scratch.as_str())];
        proof_decl! { let ghost gone_g = gone@; }
        let dropped = again.without(gone);
        proof_decl! { let ghost dropped_g = dropped.formal(); }
        flow.plan = placed::plan(&self.s, dropped, at);
        self.closes(&flow.cols);
        let mut cols = grouped_columns();
        cols.set(name.as_str(), true);
        flow.cols = cols;
        flow.aggregated = true;
        proof! {
            let of_call = one_field_read(OneField::Sum, aggregates::sum_as(), args_of(*call), call.stray);
            assert(of_call is Some);
            let reading = of_call->Some_0;
            assert(reads_as_column(reading, name@, w));
            assert forall|q: Asked, before: Events, after: Events| #[trigger]
                (reading.gives)(q, before, after) == gives_by(w, q, before, name@, after) by {}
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
            lemma_of_from_in(plans, s, counted, column_of(scratch@), said[0]);
            let under_cols = columns_named(under_names);
            assert(under_cols =~= seq![column_of(scratch@)]);
            lemma_group_folds(
                node,
                under,
                plans,
                s,
                was.said@,
                seq![counted],
                on,
                a_row_of_none(),
                under_cols,
                said,
            );
            assert(under_names =~= names.update(0, scratch@));
            assert(!names.contains(scratch@));
            assert(column_of(scratch@) != column_of(name@)) by {
                lemma_columns_apart(scratch@, name@);
            }
            assert(gone_g.map_values(|one: String| one@) =~= seq![column_of(scratch@)]);
            let after = summed_row(name@, w);
            assert(under_names.update(0, name@) =~= names);
                        assert forall|g: Ground, read: Events, values: Seq<Value>, row: Record|
                #![trigger said_hold(said, g.env, read, values), after(g, read, row)]
                said_hold(said, g.env, read, values) && row_has(
                    under_names.update(0, name@),
                    values.update(0, summed_shown(g.env, values[0])),
                    row,
                ) implies after(g, read, row) by {
                assert(said[0](g.env, read, values[0]));
                lemma_sum_shown(of@, g.env, read, values[0]);
                let v = summed_shown(g.env, values[0]);
                assert(row_has(seq![name@], seq![v], row)) by {
                    assert(under_names.update(0, name@) =~= seq![name@]);
                    assert(values.update(0, v) =~= seq![v] || values.len() == 1);
                    assert(values.len() == 1);
                    assert(values.update(0, v) =~= seq![v]);
                }
                assert(said_by(w)(g.env, read, v));
            }
            lemma_collected_folded(
                node,
                placed_g,
                mapped_g,
                again_g,
                dropped_g,
                set_g,
                gone_g,
                plans,
                s,
                was.said@,
                a_row_of_none(),
                after,
                under_names,
                said,
                0,
                scratch@,
                name@,
                |e: Env, v: Value| summed_shown(e, v),
                |v: Value| fine(v),
            );
            let t = flow.shape(query);
            assert(t.cols == set_in(gathered(), name@, true));
            assert(reading.columns =~= seq![(name@, true)]);
            assert(typed(names, seq![w]) =~= reading.columns) by {
                assert(numeric(w));
                assert(names[0] == name@);
            }
            assert(sets_in(gathered(), reading.columns) == t.cols) by {
                assert(reading.columns.drop_last() =~= Seq::empty());
                reveal_with_fuel(sets_in, 2);
            }
            assert(flow.cols.kept().1 =~= Seq::empty());
            assert(flow.cols.kept().0 =~= Set::empty());
            assert forall|g: Ground, row: Record| #[trigger] (t.also)(g, row) by {
                assert(flow.cols.kept().0.contains(name@) == false);
            }
            let behind = flow::behind(was.said@, alone(reading));
            lemma_summed_alone_flows(dropped_g, plans, s, was.said@, t, reading, name@, w);
            lemma_as_flows(flow.plan.formal(), dropped_g, plans, t, behind);
            flow.said@ = behind;
            lemma_behind_closed(was.said@, alone(reading));
            assert(flow.told(query, plans));
            assert(staged(*flow));
        }
        true
    }

    /// The aggregate of `sum()` of a field under `scratch`: it adds the real that each value
    /// casts to, and writes [`NOTHING`] where it read none. A value that is no number casts
    /// to nothing. A field that is known to hold a number is not asked this way: its whole
    /// numbers may be computed ones past 2^53 (a logged bug, #6033).
    #[verus_spec(r =>
        with
            Ghost(s): Ghost<flow::Shape>,
        requires
            s.cols == cols.layout(),
            s.query == self.query@,
            of@.len() > 0,
        ensures
            says_in(
                self.plans(),
                s,
                crate::form::Value::formal(r),
                column_of(scratch@),
                says_summed(of@),
            ),
    )]
    pub(super) fn sum_aggregate(
        &self,
        scratch: &str,
        of: &str,
        cols: &Columns,
        at: ByteSpan,
    ) -> Aggregate {
        let column = stored(scratch);
        proof_decl! {
            let ghost (query, names) = (self.query@, self.plans());
            let ghost cols_g = cols.layout();
            let ghost says = |q: Read| field(q, of@);
        }
        let (read, _) = self.field(of, cols, at);
        proof_decl! { let ghost given = read; }
        proof! {
            assert(flow::worth_there(names, query, cols_g, read, says));
            lemma_settled_field(names, query, cols_g, of@);
        }
        let args = vec![read];
        proof! {
            assert(args@ =~= seq![given]);
        }
        let double = Term::call("cast", args);
        proof_decl! { let ghost first = double; }
        let double = double.with("to", Cast::Real);
        proof_decl! { let ghost made = double; }
        let number = placed::term(&self.s, double, at);
        proof_decl! { let ghost number_g = number; }
        proof! {
            lemma_number_term(names, query, cols_g, given, says, first, made, number_g);
        }
        let aggregate = Aggregate::new(&column, Agg::Sum(number));
        proof_decl! { let ghost m1 = crate::form::Value::formal(aggregate); }
        let aggregate = aggregate.with("empty", "nothing");
        proof_decl! { let ghost m2 = crate::form::Value::formal(aggregate); }
        let aggregate = aggregate.at(self.s.place(at), self.s.via());
        proof! {
            reveal_strlit("nothing");
            assert(column@ == column_of(scratch@));
            lemma_in_sum(
                names,
                s,
                crate::form::Value::formal(aggregate),
                column@,
                of@,
                number_g,
                m2,
            );
        }
        aggregate
    }

    /// The column `scratch` of a sum, or what a sum of no number is where it says that it
    /// read none.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope|
                holds(here.row, column_of(scratch@)) && fine(value_at(here.row, column_of(scratch@)))
                    ==> #[trigger] worth(
                    w,
                    r,
                    here,
                    summed_shown(w.env, value_at(here.row, column_of(scratch@))),
                ),
    )]
    pub(super) fn sum_shown(&self, scratch: &str, at: ByteSpan) -> Term {
        let column = stored(scratch);
        let read = Term::field(&column, None);
        proof_decl! { let ghost read_made = read; }
        let read = placed::term(&self.s, read, at);
        proof_decl! { let ghost read_g = read; }
        let text = Term::text("nothing");
        proof_decl! { let ghost text_made = text; }
        let text = placed::term(&self.s, text, at);
        proof_decl! { let ghost text_g = text; }
        let none = self.holds(read, Op::Eq(None), text, at);
        proof_decl! { let ghost none_g = none; }
        let zero = self.whole(0, at);
        proof_decl! { let ghost zero_g = zero; }
        let missing = Term::constant(Constant::Missing);
        proof_decl! { let ghost missing_made = missing; }
        let missing = placed::term(&self.s, missing, at);
        proof_decl! { let ghost missing_g = missing; }
        let why = self.open_value("sum_empty");
        let open = Term::open(&why, zero, missing);
        proof_decl! { let ghost open_made = open; }
        let open = placed::term(&self.s, open, at);
        proof_decl! { let ghost open_g = open; }
        let other = Term::field(&column, None);
        proof_decl! { let ghost other_made = other; }
        let other = placed::term(&self.s, other, at);
        proof_decl! { let ghost other_g = other; }
        let cases = vec![(none, open)];
        proof_decl! { let ghost cases_g = cases@; }
        let value = Term::choose(cases, Some(other));
        proof_decl! { let ghost value_g = value; }
        let r = placed::term(&self.s, value, at);
        proof! {
            reveal_strlit("cql:");
            reveal_strlit("sum_empty");
            reveal_strlit("cql:sum_empty");
            reveal_strlit("nothing");
            assert("cql:"@ + "sum_empty"@ =~= "cql:sum_empty"@);
            let c = column@;
            assert(c == column_of(scratch@));
            assert forall|w: World, here: Scope|
                holds(here.row, c) && fine(value_at(here.row, c)) implies #[trigger] worth(
                w,
                r,
                here,
                summed_shown(w.env, value_at(here.row, c)),
            ) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies crate::told::gives(
                    w,
                    x,
                    here,
                    summed_shown(w.env, value_at(here.row, c)),
                ) by {
                    assert(says_term(value_g.formal(), x));
                    let ps = x->Choose_0;
                    let other_x = x->Choose_1;
                    assert(cases_g.len() == 1 && cases_g[0] == (none_g, open_g));
                    assert(crate::made::cases_say(cases_g, ps));
                    assert(crate::made::says(cases_g[0].0.formal(), ps[0].0));
                    assert(says_term(cases_g[0].1.formal(), ps[0].1));
                    let last = *other_x->0;
                    assert(says_term(other_g.formal(), last));
                    assert(says_term(other_made.formal(), last));
                    assert(says_term(open_made.formal(), ps[0].1));
                    let open_x = ps[0].1->Open_0;
                    let candidates = open_x.candidates->0;
                    assert(says_term(zero_g.formal(), candidates[0]));
                    assert(says_term(missing_g.formal(), candidates[1]));
                    assert(says_term(missing_made.formal(), candidates[1]));
                    assert forall|y: means::Term| #[trigger] says_term(read_g.formal(), y) implies y
                        == means::Term::Field(c, None) by {
                        assert(says_term(read_made.formal(), y));
                    }
                    assert forall|y: means::Term| #[trigger] says_term(text_g.formal(), y) implies y
                        == means::Term::Const(Value::Str("nothing"@)) by {
                        assert(says_term(text_made.formal(), y));
                    }
                    lemma_sum_taken(
                        w,
                        here,
                        ps,
                        other_x,
                        read_g,
                        text_g,
                        zero_g,
                        missing_g,
                        c,
                    );
                }
            }
        }
        r
    }
}

verus! {

/// What the term of [`Lowerer::sum_shown`] gives, of the parts it is read as.
proof fn lemma_sum_taken(
    w: World,
    here: Scope,
    ps: Seq<(means::Predicate, means::Term)>,
    other: Option<Box<means::Term>>,
    read: Term,
    text: Term,
    zero: Term,
    missing: Term,
    c: Text,
)
    requires
        ps.len() == 1,
        holds(here.row, c),
        fine(value_at(here.row, c)),
        forall|y: means::Term| #[trigger]
            says_term(read.formal(), y) ==> y == means::Term::Field(c, None),
        forall|y: means::Term| #[trigger]
            says_term(text.formal(), y) ==> y == means::Term::Const(Value::Str("nothing"@)),
        worth(w, zero, here, Value::Int(0)),
        crate::told::tests(ps[0].0, read, Op::Eq(None), seq![text]),
        other matches Some(x) && *x == means::Term::Field(c, None),
        ps[0].1 matches means::Term::Open(of) && of.id == "cql:sum_empty"@ && (
        of.candidates matches Some(xs) && xs.len() == 2 && says_term(zero.formal(), xs[0])
            && says_term(missing.formal(), xs[1])),
        forall|x: means::Term| #[trigger]
            says_term(missing.formal(), x) ==> (x matches means::Term::Const(v)
                && crate::made::constant_says(Constant::Missing.says(), v)),
    ensures
        crate::told::gives(
            w,
            means::Term::Choose(ps, other),
            here,
            summed_shown(w.env, value_at(here.row, c)),
        ),
{
    let held = value_at(here.row, c);
    let is_none = held == Value::Str("nothing"@);
    let shown = summed_shown(w.env, held);
    reveal(opentide_semantics::value::column);
    assert(opentide_semantics::value::column(Value::Map(here.row), c) == held);
    reveal_with_fuel(one, 2);
    assert forall|y: means::Term| #[trigger] says_term(read.formal(), y) implies crate::told::gives(
        w,
        y,
        here,
        held,
    ) by {
        crate::told::lemma_plain_gives(w, y, here, held);
    }
    assert(worth(w, read, here, held));
    crate::told::lemma_text_worth(w, text, here, "nothing"@);
    crate::told::lemma_tests_tell(
        w,
        ps[0].0,
        read,
        Op::Eq(None),
        seq![text],
        here,
        held,
        seq![Value::Str("nothing"@)],
    );
    let test = ps[0].0->Test_0;
    let case = opentide_semantics::env::taken(w.env, test.case);
    lemma_meets_nothing(w.env, w.module.tokenizers, test.op, case, held);
    assert(crate::told::tells(w, ps[0].0, here, is_none));
    if is_none {
        let open = ps[0].1->Open_0;
        let candidates = open.candidates->0;
        if second(w.env, open.id) {
            crate::told::lemma_constant_worth(w, Constant::Missing, missing, here);
            assert(crate::told::gives(w, candidates[1], here, Value::Missing));
        } else {
            assert(crate::told::gives(w, candidates[0], here, Value::Int(0)));
        }
        crate::told::fields::lemma_open_term_taken(w, open, here, shown);
        crate::told::algebra::lemma_choose_gives(w, ps, other, here, 0, seq![is_none], shown);
    } else {
        crate::told::lemma_plain_gives(w, *other->0, here, held);
        crate::told::algebra::lemma_choose_gives(w, ps, other, here, 1, seq![is_none], shown);
    }
}

/// Of what the scratch column of a sum may hold, the text that says "none" alone is equal
/// to it.
proof fn lemma_meets_nothing(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: opentide_semantics::words::Case,
    v: Value,
)
    requires
        op is Eq,
        fine(v),
        case is Exact,
    ensures
        crate::told::one_meets(e, own, op, case, v, seq![Value::Str("nothing"@)]) == (v
            == Value::Str("nothing"@)),
{
    reveal_with_fuel(one, 2);
    let of = opentide_semantics::value::listed(one(v));
    let texts = seq![Value::Str("nothing"@)];
    let said = crate::told::plain(op, case);
    assert(opentide_semantics::test::conversion(said.op, None) is None);
    assert(opentide_semantics::env::taken_if(e, said.convert) is None);
    assert(of =~= seq![v]);
    let t = opentide_semantics::test::compare(e, own, said, of[0], texts[0]);
    assert(t is True == (v == texts[0]));
    if v == texts[0] {
        assert(crate::told::one_meets(e, own, op, case, v, texts));
    }
}

/// The one row of `sum()` of one field: its column holds what the function says.
spec fn summed_row(name: Text, w: Worth) -> Holds {
    |g: Ground, read: Events, row: Record|
        exists|v: Value| #[trigger] said_by(w)(g.env, read, v) && row_has(seq![name], seq![v], row)
}

/// A flow whose one row has what `sum()` says is a flow of the function's stage.
proof fn lemma_summed_alone_flows(
    j: formal::Json,
    plans: Names,
    s: flow::Shape,
    may: flow::May,
    t: flow::Shape,
    reading: Reading,
    name: Text,
    w: Worth,
)
    requires
        folded(j, plans, s, may, a_row_of_none(), summed_row(name, w)),
        name.len() > 0,
        w is Sum,
        reads_as_column(reading, name, w),
        t.cols == sets_in(gathered(), typed(seq![name], seq![w])),
        t.by == by_keys(Seq::empty(), false),
        forall|g: Ground, row: Record| #[trigger] (t.also)(g, row),
    ensures
        flow::flows(j, plans, t, flow::behind(may, alone(reading))),
{
    let of_none = a_row_of_none();
    let names = seq![name];
    let worths = seq![w];
    let holds = summed_row(name, w);
    let to = typed(names, worths);
    assert(names[0] == name && worths[0] == w);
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
        let v = choose|v: Value| #[trigger]
            said_by(w)(g.env, read, v) && row_has(seq![name], seq![v], row);
        let values = seq![v];
        let q = rows_asked(g);
        assert(values[0] == v);
        lemma_column_gives(w, name, q, read, v);
        assert(!none_rows(g.env, read));
        let made = values;
        assert(stands(names, made, row)) by {
            assert forall|i: int| 0 <= i < names.len() implies value_at(
                row,
                column_of(#[trigger] names[i]),
            ) == made[i] by {
                assert(seq![name][i] == name);
            }
        }
        assert(headed(to, names));
        assert(own_names(names));
        lemma_list_row(g, t, names, to, made, row);
        let event = row_event(g, t, row);
        assert(event(names[0]) == v);
        assert(event =~= only_field(name, v)) by {
            assert forall|n: Text| #[trigger] event(n) == only_field(name, v)(n) by {
                if n != name {
                    assert(!names.contains(n));
                }
            }
        }
        assert(part(q.env, read, name, v) =~= seq![event]);
        assert((t.also)(g, row));
    }
    assert forall|g: Ground| !of_none(g.env) implies #[trigger] (reading.gives)(
        rows_asked(g),
        Seq::empty(),
        Seq::empty(),
    ) by {
        let q = rows_asked(g);
        let none = Seq::<Event>::empty();
        let v = nothing_sum(g.env);
        assert(numbers_of(none, w->Sum_0) =~= Seq::<Value>::empty());
        assert(said_by(w)(g.env, none, v));
        lemma_column_gives(w, name, q, none, v);
    }
    lemma_folds_flows(j, plans, s, may, of_none, holds, t, reading);
}

} // verus!
