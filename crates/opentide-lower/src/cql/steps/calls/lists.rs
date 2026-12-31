//! A list of functions, `[min(a), max(b)]`, as a stage: a `group` of all rows with an
//! aggregate for each function, and one row of no event too, as the page of `stats()`
//! says. It is proved for two functions at least, each `min()` or `max()` under a name
//! of its own, also as `stats([…])`. What the row of such a list is, is
//! `flow::folds_list`.
//!
//! Every other list goes to `stats_entry`, which is not proved yet.
use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Call, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Aggregate, Keys, Plan};
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
use crate::placed;
#[cfg(verus_keep_ghost)]
use crate::told::plans::has_all;
use crate::words::OnEmpty;

#[cfg(verus_keep_ghost)]
use super::super::super::flow;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds::{Said, grouped_row, lemma_group_folds, on_none};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_list::{
    Worth, all_read_as, columns_named, lemma_list_columns, lemma_list_flows, lemma_list_layout,
    numbered, own_names, reads_as_column, said_by, shown_all,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::sets_in;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sort_terms::{lemma_picks_word, picks};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Layout, args_of, argument, column_of, items_of};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::{
    Reading, alone, called_reading, columns_of, function_read, gathered, item_reading,
    list_reading, one_field_of, stats_of,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::calls::{aggregate_means, is_box, stats_means};
use super::super::super::{DEPTH, Flow, Lowerer};
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
use super::super::folds::{extreme_asked, grouped_columns};
use super::super::written::{each_once, given, items_in};

/// One function of a list: the column that it writes, the field that it reads and
/// whether it is `max()`.
#[verus_verify]
struct Column {
    name: String,
    field: String,
    greatest: bool,
    at: ByteSpan,
}

verus! {

/// What the column of each function of a list is worth.
spec fn worth_of(column: Column) -> Worth {
    Worth::Furthest(column.field@, column.greatest)
}

/// Whether an item of a list is read as the function that a column is of.
spec fn written_as(item: Arg, column: Column) -> bool {
    &&& column.name@.len() > 0
    &&& column.field@.len() > 0
    &&& forall|cols: Layout, depth: nat|
        depth < DEPTH ==> (#[trigger] item_reading(cols, item, depth) matches Some(reading)
            && reads_as_column(reading, column.name@, worth_of(column)))
}

spec fn names_of(columns: Seq<Column>) -> Seq<Text> {
    columns.map_values(|one: Column| one.name@)
}

spec fn worths_of(columns: Seq<Column>) -> Seq<Worth> {
    columns.map_values(|one: Column| worth_of(one))
}

/// Whether the items of a list are the functions that these columns are of.
spec fn all_written(items: Seq<Arg>, columns: Seq<Column>) -> bool {
    &&& columns.len() == items.len()
    &&& own_names(names_of(columns))
    &&& forall|i: int| 0 <= i < columns.len() ==> written_as(items[i], #[trigger] columns[i])
}

/// The readings of the items of a list.
spec fn readings(cols: Layout, items: Seq<Arg>, depth: nat) -> Seq<Reading> {
    Seq::new(items.len(), |i: int| item_reading(cols, items[i], depth)->0)
}

/// The readings of the items of a list are those of its columns.
proof fn lemma_read_items(cols: Layout, items: Seq<Arg>, depth: nat, columns: Seq<Column>)
    requires
        depth < DEPTH,
        all_written(items, columns),
    ensures
        forall|i: int|
            #![trigger items[i]]
            0 <= i < items.len() ==> item_reading(cols, items[i], depth) is Some,
        all_read_as(readings(cols, items, depth), names_of(columns), worths_of(columns)),
{
    let of = readings(cols, items, depth);
    assert forall|i: int| #![trigger items[i]] 0 <= i < items.len() implies item_reading(
        cols,
        items[i],
        depth,
    ) is Some by {
        assert(written_as(items[i], columns[i]));
    }
    assert forall|i: int| 0 <= i < names_of(columns).len() implies reads_as_column(
        #[trigger] of[i],
        names_of(columns)[i],
        worths_of(columns)[i],
    ) by {
        assert(written_as(items[i], columns[i]));
        assert(item_reading(cols, items[i], depth) is Some);
    }
}

/// A list whose items are all read is read as `stats()` of them.
proof fn lemma_read_list(cols: Layout, items: Seq<Arg>, depth: nat)
    requires
        forall|i: int|
            #![trigger items[i]]
            0 <= i < items.len() ==> item_reading(cols, items[i], depth) is Some,
    ensures
        list_reading(cols, items, depth) == Some(stats_of(readings(cols, items, depth))),
{
    hide(called_reading);
    hide(stats_of);
    let of = readings(cols, items, depth);
    // `list_reading` builds its list from a closure of its own, which is this one.
    assert forall|s: Seq<Reading>|
        s.len() == of.len() && (forall|i: int|
            0 <= i < s.len() ==> #[trigger] s[i] == of[i]) implies #[trigger] stats_of(s)
        == stats_of(of) by {
        assert(s =~= of);
    }
    reveal_with_fuel(list_reading, 2);
}

/// `stats([…])` is read as the list that its `function` is.
proof fn lemma_called_stats(cols: Layout, args: Seq<(Text, Arg)>, depth: nat, function: Arg)
    requires
        argument(args, "function"@) == Some(function),
        crate::cql::stages::read::columns::of_parameters(args, seq!["function"@]),
        crate::cql::stages::read::columns::once_each(args),
    ensures
        called_reading(cols, "stats"@, args, false, depth) == list_reading(
            cols,
            items_of(function),
            depth,
        ),
{
    reveal_strlit("stats");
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
    reveal_strlit("array:union");
    reveal_strlit("array:intersection");
    reveal_strlit("head");
    reveal_strlit("tail");
    reveal_strlit("sort");
    reveal_strlit("table");
    assert("stats"@[0] == 's' && "stats"@[1] == 't');
    assert("count"@[0] == 'c' && "range"@[0] == 'r' && "table"@[0] == 't');
    assert(one_field_of("stats"@) is None);
    reveal_with_fuel(called_reading, 2);
    reveal_with_fuel(function_read, 2);
}

} // verus!

/// The function that an item of a list is, where it is one that is proved here.
#[verus_spec(r =>
    ensures
        r matches Some(column) ==> written_as(*item, column),
)]
fn column_asked(item: &Arg) -> Option<Column> {
    let Given::Expr(x) = &item.is else {
        return None;
    };
    let Kind::Call(call) = &x.is else {
        return None;
    };
    let greatest = call.name.as_str() == "max";
    if call.negated || !greatest && call.name.as_str() != "min" {
        return None;
    }
    let (name, field) = extreme_asked(call, greatest)?;
    let column = Column {
        name,
        field,
        greatest,
        at: call.at,
    };
    proof! {
        reveal_strlit("count");
        reveal_strlit("sum");
        reveal_strlit("avg");
        reveal_strlit("min");
        reveal_strlit("max");
        assert(call.name@ == if greatest { "max"@ } else { "min"@ });
        assert("count"@.len() == 5);
        assert(call.name@ != "count"@);
        assert("sum"@[0] == 's' && "avg"@[0] == 'a' && "min"@[0] == 'm' && "max"@[0] == 'm');
        assert("min"@[1] == 'i' && "max"@[1] == 'a');
        assert forall|cols: Layout, depth: nat| depth < DEPTH implies (#[trigger] item_reading(
            cols,
            *item,
            depth,
        ) matches Some(reading) && reads_as_column(reading, column.name@, worth_of(column))) by {
            reveal_with_fuel(item_reading, 2);
            reveal_with_fuel(called_reading, 2);
        }
    }
    Some(column)
}

/// Whether a column of the list has this name.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == names_of(columns@).contains(name@),
)]
fn named_already(columns: &[Column], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] columns@[k]).name@ != name@,
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        if columns[i].name.as_str() == name {
            proof! { assert(names_of(columns@)[i as int] == name@); }
            return true;
        }
        i += 1;
    }
    proof! {
        if names_of(columns@).contains(name@) {
            let k = choose|k: int| 0 <= k < names_of(columns@).len() && names_of(columns@)[k] == name@;
            assert(columns@[k].name@ != name@);
        }
    }
    false
}

/// The columns of a list that is proved here: two functions at least, under names that
/// differ.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r matches Some(columns) ==> columns@.len() >= 2 && all_written(items@, columns@),
)]
fn columns_asked(items: &[Arg]) -> Option<Vec<Column>> {
    if items.len() < 2 {
        return None;
    }
    let mut columns: Vec<Column> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            columns@.len() == i,
            own_names(names_of(columns@)),
            forall|k: int| 0 <= k < i ==> written_as(items@[k], #[trigger] columns@[k]),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        let column = column_asked(&items[i])?;
        if named_already(columns.as_slice(), column.name.as_str()) {
            return None;
        }
        proof_decl! { let ghost (was, one) = (columns@, column); }
        columns.push(column);
        proof! {
            assert(names_of(columns@) =~= names_of(was).push(one.name@));
            assert forall|k: int| 0 <= k < i + 1 implies written_as(
                items@[k],
                #[trigger] columns@[k],
            ) by {
                if k < i {
                    assert(columns@[k] == was[k]);
                }
            }
            assert forall|k: int| 0 <= k < names_of(columns@).len() implies (#[trigger] names_of(
                columns@,
            )[k]).len() > 0 by {
                assert(written_as(items@[k], columns@[k]));
            }
        }
        i += 1;
    }
    Some(columns)
}

#[verus_verify]
impl Lowerer<'_> {
    /// `[f(), g()]` as a stage, where it is one that is proved here. Else the flow is as it
    /// was.
    #[verus_spec(r =>
        requires
            old(flow).told(self.query@, self.plans()),
        ensures
            r ==> final(flow).told(self.query@, self.plans()) && staged(*final(flow))
                && self.depth < DEPTH && (list_reading(
                old(flow).cols.layout(),
                items@,
                self.depth as nat,
            ) matches Some(reading) && final(flow).may() == flow::behind(
                old(flow).may(),
                alone(reading),
            ) && final(flow).cols.layout() == sets_in(gathered(), reading.columns)),
            !r ==> *final(flow) == *old(flow),
    )]
    #[expect(clippy::too_many_lines, reason = "most of its lines are its proof")]
    fn list_step(&self, items: &[Arg], flow: &mut Flow, at: ByteSpan) -> bool {
        if self.depth >= DEPTH {
            return false;
        }
        let Some(columns) = columns_asked(items) else {
            return false;
        };
        proof_decl! {
            let ghost was = *flow;
            let ghost (query, plans) = (self.query@, self.plans());
            let ghost s = was.shape(query);
            let ghost cols_g = flow.cols.layout();
            let ghost names = names_of(columns@);
            let ghost worths = worths_of(columns@);
        }
        let mut aggs: Vec<Aggregate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= columns@.len(),
                aggs@.len() == i,
                *flow == was,
                s == was.shape(query),
                s.cols == cols_g,
                cols_g == flow.cols.layout(),
                s.query == query,
                query == self.query@,
                plans == self.plans(),
                all_written(items@, columns@),
                forall|k: int|
                    0 <= k < i ==> flow::folds::says_of(
                        plans,
                        s,
                        (#[trigger] aggs@[k]).formal(),
                        column_of(columns@[k].name@),
                        said_by(worth_of(columns@[k])),
                    ),
            decreases columns@.len() - i,
        ))]
        while i < columns.len() {
            let column = &columns[i];
            proof! { assert(written_as(items@[i as int], columns@[i as int])); }
            proof_with! { Ghost(s) }
            let aggregate = self.extreme_aggregate(
                column.name.as_str(),
                column.field.as_str(),
                column.greatest,
                &flow.cols,
                column.at,
            );
            aggs.push(aggregate);
            i += 1;
        }
        proof_decl! {
            let ghost listed = aggs@.map_values(|one: Aggregate| crate::form::Value::formal(one));
            let ghost on = OnEmpty::Row.formal();
        }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        proof_decl! { let ghost aggs_g = aggs@; }
        let group = input.group(Keys::None, aggs, OnEmpty::Row);
        proof_decl! { let ghost node = group.formal(); }
        proof! {
            assert(Keys::<(String, crate::form::Term)>::None.of() =~= Seq::empty());
            assert(crate::made::each_pair(Seq::<(String, crate::form::Term)>::empty())->List_0 =~= Seq::empty());
            lemma_list_node(node, under, listed, on);
        }
        flow.plan = placed::plan(&self.s, group, at);
        self.closes(&flow.cols);
        let mut cols = grouped_columns();
        let mut i = 0;
        proof! { assert(numbered(names.take(0)) =~= Seq::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= columns@.len(),
                names == names_of(columns@),
                cols.layout() == sets_in(gathered(), numbered(names.take(i as int))),
                cols.kept().0 == Set::<Text>::empty(),
                cols.kept().1.len() == 0,
            decreases columns@.len() - i,
        ))]
        while i < columns.len() {
            cols.set(columns[i].name.as_str(), true);
            proof! {
                assert(numbered(names.take(i + 1)).drop_last() =~= numbered(names.take(i as int)));
                assert(numbered(names.take(i + 1)).last() == (names[i as int], true));
                reveal_with_fuel(sets_in, 2);
                assert(cols.kept().0 =~= Set::<Text>::empty());
            }
            i += 1;
        }
        flow.cols = cols;
        flow.aggregated = true;
        proof! {
            assert(names.take(columns@.len() as int) =~= names);
            let cols = columns_named(names);
            let said: Seq<Said> = worths.map_values(|w: Worth| said_by(w));
            let of_none = |e: Env| true;
            lemma_read_items(cols_g, items@, self.depth as nat, columns@);
            lemma_read_list(cols_g, items@, self.depth as nat);
            lemma_list_columns(
                readings(cols_g, items@, self.depth as nat),
                names,
                worths,
            );
            let of = readings(cols_g, items@, self.depth as nat);
            OnEmpty::Row.lemma_reads();
            lemma_picks_word::<OnEmpty>(OnEmpty::Row);
            assert forall|e: Env| #[trigger] picks::<OnEmpty>(on, e, on_none(of_none(e))) by {
                assert(picks::<OnEmpty>(on, e, OnEmpty::Row));
            }
            assert forall|k: int| 0 <= k < listed.len() implies flow::folds::says_of(
                plans,
                s,
                #[trigger] listed[k],
                cols[k],
                said[k],
            ) by {
                assert(listed[k] == aggs_g[k].formal());
            }
            lemma_group_folds(node, under, plans, s, was.said@, listed, on, of_none, cols, said);
            let t = flow.shape(query);
            assert(t.cols == sets_in(gathered(), numbered(names)));
            assert(flow.cols.kept().1 =~= Seq::empty());
            assert forall|g: crate::told::plans::Ground, row: opentide_semantics::value::Record|
                #[trigger] (t.also)(g, row) by {
                assert(flow.cols.kept().0 =~= Set::<Text>::empty());
            }
            lemma_extreme_list_flows(node, plans, s, was.said@, t, of, names, worths);
            let reading = stats_of(of);
            let behind = flow::behind(was.said@, alone(reading));
            lemma_as_flows(flow.plan.formal(), node, plans, t, behind);
            flow.said@ = behind;
            lemma_behind_closed(was.said@, alone(reading));
            assert(flow.told(query, plans));
            lemma_list_layout(names);
            assert(staged(*flow));
        }
        true
    }

    /// `[f(), g()]` as a stage: the lists that a step here proves, and whatever else is one
    /// that `stats_entry` has until its proof.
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
                (stats_means(old(self).query@, old(flow).cols.layout(), functions@, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] flow::behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn list_entry(&mut self, functions: &[Arg], flow: &mut Flow, at: ByteSpan) {
        proof_decl! {
            let ghost (query, depth, layout) = (self.query@, self.depth as nat, flow.cols.layout());
            let ghost was = flow.may();
        }
        if self.list_step(functions, flow, at) {
            proof! {
                let reading = list_reading(layout, functions@, depth)->0;
                let s = alone(reading);
                assert(stats_means(query, layout, functions@, depth, s, flow.cols.layout()));
                assert(flow.may() == flow::behind(was, s));
                assert(has_all(self.plans(), self.plans()));
            }
            return;
        }
        self.stats_entry(functions, flow, at);
    }

    /// `stats([f(), g()])`, where its list is one that is proved here.
    #[verus_spec(r =>
        requires
            old(flow).told(self.query@, self.plans()),
        ensures
            r ==> final(flow).told(self.query@, self.plans()) && staged(*final(flow)) && (exists|s: Stage|
                aggregate_means(self.query@, old(flow).cols.layout(), *call, self.depth as nat, s, final(flow).cols.layout())
                    && final(flow).may() == #[trigger] flow::behind(old(flow).may(), s)),
            !r ==> *final(flow) == *old(flow),
    )]
    pub(in crate::cql) fn stats_list_step(&self, call: &Call, flow: &mut Flow) -> bool {
        proof_decl! {
            let ghost (query, depth, layout) = (self.query@, self.depth as nat, flow.cols.layout());
            let ghost was = flow.may();
        }
        proof! { reveal_strlit("function"); }
        let parameters = ["function"];
        if call.name.as_str() != "stats" || call.stray || !each_once(call, &parameters) {
            return false;
        }
        proof! { assert(parameters@.map_values(|one: &str| one@) =~= seq!["function"@]); }
        let Some(function) = given(call, "function") else {
            return false;
        };
        let Some(items) = items_in(function) else {
            return false;
        };
        if !self.list_step(items.as_slice(), flow, call.at) {
            return false;
        }
        proof! {
            lemma_called_stats(layout, args_of(*call), depth, *function);
            reveal_strlit("stats");
            reveal_strlit("appendAggregation");
            assert(call.name@ != "appendAggregation"@);
            let reading = list_reading(layout, items@, depth)->0;
            let s = alone(reading);
            assert(aggregate_means(query, layout, *call, depth, s, flow.cols.layout()));
            assert(flow.may() == flow::behind(was, s));
        }
        true
    }
}

verus! {

/// The row of functions that give the least or the greatest is as the module makes it: what
/// they give of no event is no value already.
proof fn lemma_extremes_shown(
    worths: Seq<Worth>,
    columns: Seq<Text>,
    e: Env,
    read: crate::cql::stages::Events,
    row: opentide_semantics::value::Record,
)
    requires
        worths.len() == columns.len(),
        forall|i: int| 0 <= i < worths.len() ==> (#[trigger] worths[i]) is Furthest,
        exists|values: Seq<opentide_semantics::value::Value>|
            #![trigger flow::folds::row_of(columns, values)]
            values.len() == columns.len() && row == flow::folds::row_of(columns, values) && forall|
                k: int,
            |
                0 <= k < columns.len() ==> said_by(#[trigger] worths[k])(e, read, values[k]),
    ensures
        exists|values: Seq<opentide_semantics::value::Value>|
            #![trigger shown_all(e, read, values)]
            values.len() == columns.len() && row == flow::folds::row_of(
                columns,
                shown_all(e, read, values),
            ) && forall|i: int|
                0 <= i < columns.len() ==> said_by(#[trigger] worths[i])(e, read, values[i]),
{
    let values = choose|values: Seq<opentide_semantics::value::Value>|
        #![trigger flow::folds::row_of(columns, values)]
        values.len() == columns.len() && row == flow::folds::row_of(columns, values) && forall|
            k: int,
        |
            0 <= k < columns.len() ==> said_by(#[trigger] worths[k])(e, read, values[k]);
    assert(shown_all(e, read, values) =~= values) by {
        assert forall|i: int| 0 <= i < values.len() implies #[trigger] shown_all(e, read, values)[i]
            == values[i] by {
            assert(said_by(worths[i])(e, read, values[i]));
            if read.len() == 0 {
                assert(crate::cql::flow::folds_extreme::says_extreme(
                    worths[i]->Furthest_0,
                    worths[i]->Furthest_1,
                )(e, read, values[i]));
                let f = worths[i]->Furthest_0;
                reveal(Seq::filter);
                assert(crate::cql::stages::aggregates::numbers_of(read, f) =~= Seq::empty());
                reveal_with_fuel(opentide_semantics::function::extreme, 1);
                assert(crate::cql::stages::read::aggregates::plain_in(read, f));
                assert(opentide_semantics::value::key(values[i])
                    == opentide_semantics::value::Key::Missing);
            }
        }
    }
}

/// A `group` whose one row has the least or the greatest of each function is a flow of
/// `stats()` of them.
proof fn lemma_extreme_list_flows(
    node: formal::Json,
    plans: crate::told::plans::Names,
    s: flow::Shape,
    may: flow::May,
    t: flow::Shape,
    of: Seq<Reading>,
    names: Seq<Text>,
    worths: Seq<Worth>,
)
    requires
        flow::folds::folded(
            node,
            plans,
            s,
            may,
            |e: Env| true,
            grouped_row(columns_named(names), worths.map_values(|w: Worth| said_by(w))),
        ),
        own_names(names),
        all_read_as(of, names, worths),
        forall|i: int| 0 <= i < worths.len() ==> (#[trigger] worths[i]) is Furthest,
        t.cols == sets_in(gathered(), numbered(names)),
        t.by == flow::ways::by_keys(Seq::empty(), false),
        forall|g: crate::told::plans::Ground, row: opentide_semantics::value::Record| #[trigger]
            (t.also)(g, row),
    ensures
        flow::flows(node, plans, t, flow::behind(may, alone(stats_of(of)))),
{
    let cols = columns_named(names);
    let said: Seq<Said> = worths.map_values(|w: Worth| said_by(w));
    let holds = grouped_row(cols, said);
    let of_none = |e: Env| true;
    assert forall|
        g: crate::told::plans::Ground,
        read: crate::cql::stages::Events,
        row: opentide_semantics::value::Record,
    |
        #![trigger holds(g, read, row)]
        holds(g, read, row) implies exists|values: Seq<opentide_semantics::value::Value>|
        #![trigger shown_all(g.env, read, values)]
        values.len() == names.len() && row == flow::folds::row_of(
            columns_named(names),
            shown_all(g.env, read, values),
        ) && forall|i: int|
            0 <= i < names.len() ==> said_by(#[trigger] worths[i])(g.env, read, values[i]) by {
        let values = choose|values: Seq<opentide_semantics::value::Value>|
            #![trigger flow::folds::row_of(cols, values)]
            values.len() == cols.len() && row == flow::folds::row_of(cols, values) && forall|k: int|

                0 <= k < cols.len() ==> (#[trigger] said[k])(g.env, read, values[k]);
        assert forall|k: int| 0 <= k < cols.len() implies said_by(#[trigger] worths[k])(
            g.env,
            read,
            values[k],
        ) by {
            assert(said[k] == said_by(worths[k]));
        }
        lemma_extremes_shown(worths, cols, g.env, read, row);
    }
    lemma_list_flows(node, plans, s, may, of_none, holds, t, of, names, worths);
}

/// The node of a `group` of all rows with the aggregates of a list.
proof fn lemma_list_node(
    node: formal::Json,
    under: formal::Json,
    aggs: Seq<formal::Json>,
    on: formal::Json,
)
    requires
        ({
            let pairs = crate::made::each_pair(Seq::<(String, crate::form::Term)>::empty());
            crate::made::nodes::is_node(
                node,
                "group"@,
                seq![("input"@, under), ("keys"@, pairs)] + Seq::empty() + seq![
                    ("aggs"@, formal::Json::List(aggs)),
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
                ("aggs"@, formal::Json::List(aggs)),
                ("on_empty"@, on),
            ],
        ),
{
    let pairs = crate::made::each_pair(Seq::<(String, crate::form::Term)>::empty());
    assert(pairs->List_0 =~= Seq::empty());
    assert(seq![("input"@, under), ("keys"@, pairs)] + Seq::empty() + seq![
        ("aggs"@, formal::Json::List(aggs)),
    ] + seq![("on_empty"@, on)] =~= seq![
        ("input"@, under),
        ("keys"@, formal::Json::List(Seq::empty())),
        ("aggs"@, formal::Json::List(aggs)),
        ("on_empty"@, on),
    ]);
}

} // verus!
