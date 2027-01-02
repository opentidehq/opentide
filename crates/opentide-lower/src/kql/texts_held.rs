//! The texts of a table's first column as one list: what its set is worth.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::aggregate::{aggregate, aggregated, exact, own_scope};
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Fate, Scope, Site, Stop, as_map, is_order, picked, shuffled};
use opentide_semantics::equation::group_is;
use opentide_semantics::form;
use opentide_semantics::function::{different, present};
use opentide_semantics::json as formal;
use opentide_semantics::keys;
use opentide_semantics::keys::{those, with_ints};
use opentide_semantics::meaning::{World, sets, table, term};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes::aggregates;
use opentide_semantics::test::{compared_with, stands_for};
use opentide_semantics::value::{Record, Text, Value, column, in_order, one, over, with};
use opentide_semantics::words::{Elements, OnEmpty};
use vstd::prelude::*;

use super::Kql;
use super::frame::{holds_texts, known, plans_said, plans_there};
use super::meaning::values::asks;
use super::meaning::{Asked, Tabled};
use super::rows::no_constant;
use super::scalars::{names_it, reads_texts, stands_for_texts, text_at, texts_listed};
use super::staged::{
    all_fit, bare, bare_rows, fits_row, gives, gives_so, lemma_gives, lemma_named_plan, runs, sees,
};
use super::types::Table;
use crate::cql::flow::folds_distinct::lemma_different_texts;
use crate::esql::value::doubled;
use crate::form::{Agg, Term, Value as _};
use crate::made::nodes::{
    aggregate_json, is_node, lemma_aggregate_says, lemma_group_says, says_aggregate,
};
use crate::made::{
    Reads as _, lemma_absent, lemma_there, plainly, says_plan, says_some, says_term,
};
use crate::told::alike;
use crate::told::applied::{lemma_column_there, lemma_over_in_order, lemma_with_map};
use crate::told::folded::members::lemma_values_of_members;
use crate::told::folded::read_in;
use crate::told::outcomes::{comes, worth_any};
use crate::told::rows::within;
use crate::told::{self, lemma_is_order, lemma_plain_gives};

verus! {

/// The members of the `group` that reads a column as a set, with no key.
pub(in crate::kql) open spec fn set_of(input: formal::Json, agg: formal::Json) -> Seq<
    (Seq<char>, formal::Json),
> {
    seq![
        ("input"@, input),
        ("keys"@, formal::Json::List(Seq::empty())),
        ("aggs"@, formal::Json::List(seq![agg])),
        ("on_empty"@, OnEmpty::Row.formal()),
    ]
}

/// What that node is read as.
proof fn lemma_group_read(
    j: formal::Json,
    input: formal::Json,
    column: Text,
    of: Term,
    p: means_as::Plan,
)
    requires
        is_node(j, "group"@, set_of(input, aggregate_json(column, Agg::Set(of)))),
        forall|y: means_as::Term| #[trigger]
            says_term(of.formal(), y) ==> y == means_as::Term::Field(column, None),
        says_plan(j, p),
    ensures
        p matches means_as::Plan::Group {
            input: from,
            names,
            keys,
            aggs,
            max_groups,
            past,
            on_empty,
        } && says_plan(input, *from) && names.len() == 0 && keys.terms.len() == 0
            && keys.missing is None && max_groups is None && on_empty == Some(
            means_as::Choice::Set(OnEmpty::Row),
        ) && aggs.len() == 1 && aggs[0].name == column && aggs[0].agg is Distincts && !aggs[0].each
            && aggs[0].order is None && aggs[0].condition is None && aggs[0].of == Some(
            means_as::Term::Field(column, None),
        ) && aggs[0].max is None && aggs[0].empty is None && aggs[0].estimate is None,
{
    reveal_strlit("node");
    reveal_strlit("group");
    reveal_strlit("input");
    reveal_strlit("keys");
    reveal_strlit("aggs");
    reveal_strlit("on_empty");
    reveal_strlit("missing_key");
    reveal_strlit("max_groups");
    reveal_strlit("past");
    let agg = aggregate_json(column, Agg::Set(of));
    let all = seq![("node"@, formal::Json::Str("group"@))] + set_of(input, agg);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_there(all, 4);
    assert(get(j, "node"@) == Some(formal::Json::Str("group"@)));
    assert(get(j, "input"@) == Some(input));
    assert(get(j, "keys"@) == Some(formal::Json::List(Seq::empty())));
    assert(get(j, "aggs"@) == Some(formal::Json::List(seq![agg])));
    assert(get(j, "on_empty"@) == Some(OnEmpty::Row.formal()));
    assert(get(j, "missing_key"@) is None);
    assert(get(j, "max_groups"@) is None);
    assert(get(j, "past"@) is None);
    lemma_group_says(j, p);
    OnEmpty::Row.lemma_reads();
    if let means_as::Plan::Group { names, keys, aggs, .. } = p {
        assert(names.zip_with(keys.terms).len() == 0);
        let one_agg = aggs[0];
        assert(seq![agg][0] == agg);
        lemma_set_read(agg, column, of, one_agg);
    }
}

/// What the aggregate of that node is read as.
proof fn lemma_set_read(j: formal::Json, column: Text, of: Term, a: means_as::Aggregate)
    requires
        says_aggregate(j, a),
        j == aggregate_json(column, Agg::Set(of)),
        forall|y: means_as::Term| #[trigger]
            says_term(of.formal(), y) ==> y == means_as::Term::Field(column, None),
    ensures
        a.name == column,
        a.agg is Distincts,
        !a.each,
        a.order is None,
        a.condition is None,
        a.of == Some(means_as::Term::Field(column, None)),
        a.max is None,
        a.empty is None,
        a.estimate is None,
{
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("where");
    reveal_strlit("elements");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("empty");
    reveal_strlit("estimate");
    reveal_strlit("set");
    let all = seq![
        ("name"@, formal::Json::Str(column)),
        ("agg"@, formal::Json::Str("set"@)),
        ("of"@, of.formal()),
    ];
    assert(j->Object_0 =~= all);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    assert(get(j, "where"@) is None);
    assert(get(j, "elements"@) is None);
    assert(get(j, "order"@) is None);
    assert(get(j, "max"@) is None);
    assert(get(j, "empty"@) is None);
    assert(get(j, "estimate"@) is None);
    lemma_aggregate_says(j, a);
    reveal(form::agg);
}

/// With no key the first rows are one group, in their order.
proof fn lemma_one_group(by: keys::KeyedBy, rows: opentide_semantics::env::Table, at: Scope, n: nat)
    requires
        by.terms.len() == 0,
        by.missing is Same,
        n <= rows.len(),
    ensures
        keys::grouped_by(by, rows, at, n) == Ok::<keys::Groups, Stop>(
            keys::Groups {
                groups: if n == 0 {
                    Seq::empty()
                } else {
                    seq![keys::Group { values: Seq::empty(), rows: Seq::new(n, |i: int| i) }]
                },
                alone: Seq::empty(),
            },
        ),
    decreases n,
{
    reveal_with_fuel(keys::grouped_by, 1);
    if n > 0 {
        let i = (n - 1) as nat;
        lemma_one_group(by, rows, at, i);
        let there = at.on(i, rows[i as int].row);
        let none = Seq::<Value>::empty();
        assert(keys::read_all(by.terms, there) =~= Ok::<Seq<Value>, Stop>(none)) by {
            reveal_with_fuel(opentide_semantics::env::each, 1);
        }
        assert(none.map_values(|v: Value| keys::choices(v, by.list)) =~= Seq::<
            Seq<Value>,
        >::empty());
        let ways = seq![none];
        assert(keys::different_keys(ways) =~= ways) by {
            reveal_with_fuel(keys::different_keys, 2);
            assert(ways.drop_last() =~= Seq::<Seq<Value>>::empty());
            assert(ways.last() == none);
        }
        let found = seq![Some(none)];
        assert(keys::keys_of(by, none) =~= found);
        let g = keys::grouped_by(by, rows, at, i)->Ok_0;
        assert(found.drop_last() =~= Seq::<keys::RowKey>::empty());
        assert(found.last() == Some(none));
        assert(keys::with_row(g, found.drop_last(), i as int) == g) by {
            reveal_with_fuel(keys::with_row, 1);
        }
        assert(keys::with_row(g, found, i as int) == keys::Groups {
            groups: keys::joined_by(g.groups, none, i as int),
            ..g
        }) by {
            reveal_with_fuel(keys::with_row, 2);
        }
        reveal_with_fuel(keys::joined_by, 2);
        if i == 0 {
            assert(Seq::new(n, |k: int| k) =~= seq![i as int]);
        } else {
            let first = keys::Group { values: none, rows: Seq::new(i, |k: int| k) };
            assert(g.groups =~= seq![first]);
            assert(Seq::new(i, |k: int| k).push(i as int) =~= Seq::new(n, |k: int| k));
            assert(seq![first].drop_last() =~= Seq::<keys::Group>::empty());
        }
    }
}

/// A value taken out of its list of one is taken out for good.
proof fn lemma_one_once(v: Value)
    ensures
        one(one(v)) == one(v),
    decreases v,
{
    if v is List && v->List_0.len() == 1 {
        lemma_one_once(v->List_0[0]);
    }
}

/// None of some texts is missing.
proof fn lemma_texts_present(items: Seq<Value>)
    requires
        forall|i: int| 0 <= i < items.len() ==> #[trigger] items[i] is Str,
    ensures
        present(items) == items,
    decreases items.len(),
{
    reveal_with_fuel(Seq::filter, 1);
    if items.len() > 0 {
        let less = items.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies #[trigger] less[i] is Str by {
            assert(less[i] == items[i]);
        }
        lemma_texts_present(less);
        assert(items.last() is Str);
        assert(less.push(items.last()) =~= items);
    }
}

/// What `set` makes of the texts of a column stands for the rows' texts.
proof fn lemma_set_stands(
    v: Value,
    rows: Seq<Record>,
    name: Text,
    order: Seq<int>,
    items: Seq<Value>,
)
    requires
        is_order(order, rows.len()),
        items.len() == rows.len(),
        forall|k: int|
            0 <= k < items.len() ==> #[trigger] items[k] == text_at(rows[order[k]], name),
        forall|i: int| 0 <= i < rows.len() ==> text_at(#[trigger] rows[i], name) is Str,
        v == if rows.len() == 0 {
            Value::List(Seq::empty())
        } else {
            Value::List(different(items))
        },
    ensures
        stands_for_texts(one(v), rows, name),
{
    let held = compared_with(seq![one(v)], Elements::Any);
    lemma_one_once(v);
    assert(seq![one(v)].map_values(|x: Value| stands_for(x)) =~= seq![stands_for(one(v))]);
    seq![stands_for(one(v))].lemma_flatten_one_element();
    assert(held == stands_for(one(v)));
    if rows.len() == 0 {
        assert(one(v) == v);
    } else {
        assert forall|k: int| 0 <= k < items.len() implies #[trigger] items[k] is Str by {
            assert(items[k] == text_at(rows[order[k]], name));
        }
        lemma_different_texts(items);
        let d = different(items);
        assert(items.contains(items[0]));
        assert(d.contains(items[0]));
        assert forall|i: int| 0 <= i < d.len() implies #[trigger] d[i] is Str && one(d[i]) == d[i]
            && items.contains(d[i]) by {
            assert(d.contains(d[i]));
        }
        if d.len() == 1 {
            assert(one(v) == d[0]);
            assert(stands_for(d[0]) == seq![d[0]]);
            assert(held =~= d);
        } else {
            assert(one(v) == v);
            assert(held =~= d);
        }
        lemma_is_order(order, rows.len());
        assert forall|i: int| 0 <= i < rows.len() implies held.contains(
            #[trigger] text_at(rows[i], name),
        ) by {
            assert(order.contains(i));
            let k = choose|k: int| 0 <= k < order.len() && order[k] == i;
            assert(items[k] == text_at(rows[i], name));
            assert(items.contains(items[k]));
        }
        assert forall|h: int| 0 <= h < held.len() implies exists|k: int|
            0 <= k < rows.len() && text_at(#[trigger] rows[k], name) == #[trigger] held[h] by {
            assert(items.contains(d[h]));
            let m = choose|m: int| 0 <= m < items.len() && items[m] == d[h];
            assert(0 <= order[m] < rows.len());
            assert(text_at(rows[order[m]], name) == held[h]);
        }
    }
}

/// The table of that node: one row, whose column stands for the input's texts.
proof fn lemma_set_table(
    w: World,
    p: means_as::Plan,
    at: Scope,
    j: formal::Json,
    input: formal::Json,
    column_name: Text,
    of: Term,
)
    requires
        is_node(j, "group"@, set_of(input, aggregate_json(column_name, Agg::Set(of)))),
        forall|y: means_as::Term| #[trigger]
            says_term(of.formal(), y) ==> y == means_as::Term::Field(column_name, None),
        says_plan(j, p),
    ensures
        p matches means_as::Plan::Group { input: from, .. } && says_plan(input, *from)
            && match table(w, *from, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<opentide_semantics::env::Table, Stop>(stop),
            Ok(rows) => (forall|i: int|
                0 <= i < rows.len() ==> text_at(#[trigger] rows[i].row, column_name) is Str) ==> (
            table(w, p, at) matches Ok(out) && out.len() == 1 && in_order(out[0].row)
                && stands_for_texts(
                text_at(out[0].row, column_name),
                bare_rows(rows),
                column_name,
            )),
        },
{
    lemma_group_read(j, input, column_name, of, p);
    group_is(w, p, at);
    if let means_as::Plan::Group {
        input: from,
        names,
        keys: keyed_by,
        aggs: of_aggs,
        max_groups,
        past,
        on_empty,
    } = p {
        if let Ok(rows) = table(w, *from, at.part(0)) {
            if forall|i: int|
                0 <= i < rows.len() ==> text_at(#[trigger] rows[i].row, column_name) is Str {
                lemma_set_row(w, p, at, rows, column_name);
            }
        }
    }
}

/// What `set` gives over all rows of a column of texts.
proof fn lemma_set_value(
    w: World,
    a: means_as::Aggregate,
    rows: opentide_semantics::env::Table,
    column_name: Text,
    turn: Site,
    at: Scope,
)
    requires
        a.name == column_name && a.agg is Distincts && !a.each && a.order is None
            && a.condition is None && a.of == Some(means_as::Term::Field(column_name, None))
            && a.max is None && a.empty is None && a.estimate is None,
        forall|i: int| 0 <= i < rows.len() ==> text_at(#[trigger] rows[i].row, column_name) is Str,
    ensures
        aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, a),
            rows,
            Seq::new(rows.len(), |i: int| i),
            turn,
            at,
        ) matches Ok(v) && stands_for_texts(one(v), bare_rows(rows), column_name),
{
    let n = rows.len();
    let members = Seq::new(n, |i: int| i);
    let value = |r: Record| text_at(r, column_name);
    let good = |r: Record| text_at(r, column_name) is Str;
    let x = means_as::Term::Field(column_name, None);
    assert forall|there: Scope|
        #![trigger within(there, own_scope(a, at))]
        within(there, own_scope(a, at)) && good(there.row) implies told::gives(
        w,
        x,
        there,
        value(there.row),
    ) by {
        lemma_plain_gives(w, x, there, value(there.row));
    }
    assert forall|k: int| 0 <= k < members.len() implies good(#[trigger] rows[members[k]].row) by {}
    lemma_values_of_members(w, a, rows, members, turn, own_scope(a, at), value, good);
    reveal(opentide_semantics::meaning::agg);
    let said = opentide_semantics::meaning::agg(w, a);
    assert(said.agg == a);
    let v = exact(w.env, said, rows, members, turn, own_scope(a, at))->Ok_0.0;
    assert(those(rows, members) =~= rows);
    let order = choose|order: Seq<int>|
        #![trigger read_in(those(rows, members), value, order)]
        is_order(order, members.len()) && v == aggregated(
            w.env,
            a,
            read_in(those(rows, members), value, order),
            present(read_in(those(rows, members), value, order)),
        );
    let items = read_in(those(rows, members), value, order);
    assert(items.len() == n);
    assert forall|k: int| 0 <= k < n implies #[trigger] items[k] == text_at(
        bare_rows(rows)[order[k]],
        column_name,
    ) && items[k] is Str by {
        assert(0 <= order[k] < n);
        assert(text_at(rows[order[k]].row, column_name) is Str);
        lemma_one_once(column(Value::Map(rows[order[k]].row), column_name));
    }
    lemma_set_read_out(w.env, a, items);
    assert forall|i: int| 0 <= i < bare_rows(rows).len() implies text_at(
        #[trigger] bare_rows(rows)[i],
        column_name,
    ) is Str by {
        assert(text_at(rows[i].row, column_name) is Str);
    }
    lemma_set_stands(v, bare_rows(rows), column_name, order, items);
}

/// `set` of texts is the different ones.
proof fn lemma_set_read_out(
    e: opentide_semantics::env::Env,
    a: means_as::Aggregate,
    items: Seq<Value>,
)
    requires
        a.agg is Distincts,
        a.max is None,
        a.empty is None,
        forall|k: int| 0 <= k < items.len() ==> #[trigger] items[k] is Str,
    ensures
        aggregated(e, a, items, present(items)) == if items.len() == 0 {
            Value::List(Seq::empty())
        } else {
            Value::List(different(items))
        },
{
    lemma_texts_present(items);
    if items.len() > 0 {
        lemma_different_texts(items);
        assert(items.contains(items[0]));
        assert(different(items).contains(items[0]));
    } else {
        assert(different(items) =~= Seq::<Value>::empty()) by {
            reveal_with_fuel(different, 1);
        }
    }
    reveal_with_fuel(aggregated, 1);
}

/// The same once the input gives rows of texts.
proof fn lemma_set_row(
    w: World,
    p: means_as::Plan,
    at: Scope,
    rows: opentide_semantics::env::Table,
    column_name: Text,
)
    requires
        p matches means_as::Plan::Group {
            input: from,
            names,
            keys,
            aggs,
            max_groups,
            past,
            on_empty,
        } && table(w, p, at) == opentide_semantics::nodes::group(
            w.env,
            rows,
            names,
            opentide_semantics::meaning::keyed(w, keys),
            opentide_semantics::meaning::aggs(w, aggs),
            opentide_semantics::env::taken_if(w.env, max_groups),
            opentide_semantics::env::taken_if(w.env, past),
            opentide_semantics::env::taken_if(w.env, on_empty),
            at.part(9),
        ) && names.len() == 0 && keys.terms.len() == 0 && keys.missing is None && max_groups is None
            && on_empty == Some(means_as::Choice::Set(OnEmpty::Row)) && aggs.len() == 1
            && aggs[0].name == column_name && aggs[0].agg is Distincts && !aggs[0].each
            && aggs[0].order is None && aggs[0].condition is None && aggs[0].of == Some(
            means_as::Term::Field(column_name, None),
        ) && aggs[0].max is None && aggs[0].empty is None && aggs[0].estimate is None,
        forall|i: int| 0 <= i < rows.len() ==> text_at(#[trigger] rows[i].row, column_name) is Str,
    ensures
        table(w, p, at) matches Ok(out) && out.len() == 1 && in_order(out[0].row)
            && stands_for_texts(text_at(out[0].row, column_name), bare_rows(rows), column_name),
{
    hide(stands_for_texts);
    if let means_as::Plan::Group { names, keys: keyed_by, aggs: of_aggs, past, .. } = p {
        let by = opentide_semantics::meaning::keyed(w, keyed_by);
        assert(by.terms.len() == 0 && by.missing is Same) by {
            reveal(opentide_semantics::meaning::keyed);
            reveal(opentide_semantics::meaning::reads);
            reveal(opentide_semantics::meaning::missing_key);
        }
        let own = at.part(9);
        let turn = own.part(3).site;
        let within_at = own.part(3).part(0);
        let members = Seq::new(rows.len(), |i: int| i);
        lemma_set_aggregates(w, of_aggs, rows, column_name, turn, within_at);
        let aggs_of = opentide_semantics::meaning::aggs(w, of_aggs);
        let more = aggregates(w.env, aggs_of, rows, members, turn, within_at)->Ok_0;
        let past_taken = opentide_semantics::env::taken_if(w.env, past);
        lemma_group_one_row(w.env, rows, by, aggs_of, past_taken, own, more);
        assert(opentide_semantics::env::taken_if(w.env, Some(means_as::Choice::Set(OnEmpty::Row)))
            == Some(OnEmpty::Row));
        assert(names =~= Seq::<Text>::empty());
        lemma_one_column(column_name, more);
    }
}

/// The one aggregate of that node, as the column it is.
proof fn lemma_set_aggregates(
    w: World,
    of: Seq<means_as::Aggregate>,
    rows: opentide_semantics::env::Table,
    column_name: Text,
    turn: Site,
    at: Scope,
)
    requires
        of.len() == 1,
        of[0].name == column_name && of[0].agg is Distincts && !of[0].each && of[0].order is None
            && of[0].condition is None && of[0].of == Some(means_as::Term::Field(column_name, None))
            && of[0].max is None && of[0].empty is None && of[0].estimate is None,
        forall|i: int| 0 <= i < rows.len() ==> text_at(#[trigger] rows[i].row, column_name) is Str,
    ensures
        aggregates(
            w.env,
            opentide_semantics::meaning::aggs(w, of),
            rows,
            Seq::new(rows.len(), |i: int| i),
            turn,
            at,
        ) matches Ok(more) && more.len() == 1 && more[0].0 == column_name && stands_for_texts(
            one(more[0].1),
            bare_rows(rows),
            column_name,
        ),
{
    hide(stands_for_texts);
    hide(aggregate);
    let a = of[0];
    lemma_set_value(w, a, rows, column_name, turn, at);
    let members = Seq::new(rows.len(), |i: int| i);
    let said = opentide_semantics::meaning::agg(w, a);
    assert(said.agg == a) by {
        reveal(opentide_semantics::meaning::agg);
    }
    let aggs_of = opentide_semantics::meaning::aggs(w, of);
    assert(aggs_of.len() == 1 && aggs_of[0] == said) by {
        reveal(opentide_semantics::meaning::aggs);
        reveal(opentide_semantics::meaning::agg);
        reveal(opentide_semantics::meaning::says);
        assert(aggs_of[0] == opentide_semantics::meaning::agg(w, of[0]));
    }
    let v = aggregate(w.env, said, rows, members, turn, at)->Ok_0;
    let f = |i: int| aggregate(w.env, aggs_of[i], rows, members, turn, at);
    assert(f(0) == Ok::<Value, Stop>(v));
    reveal_with_fuel(opentide_semantics::env::each, 2);
    assert(opentide_semantics::env::each(1, f) matches Ok(all) && all =~= seq![v]);
}

/// A row of one column is read by its name.
proof fn lemma_one_column(name: Text, more: Record)
    requires
        more.len() == 1,
        more[0].0 == name,
    ensures
        in_order(over(Seq::empty(), more)),
        text_at(over(Seq::empty(), more), name) == one(more[0].1),
{
    let none = Seq::<(Text, Value)>::empty();
    let row = over(none, more);
    assert(in_order(none));
    lemma_over_in_order(none, more);
    assert(row == with(none, name, more[0].1)) by {
        reveal_with_fuel(over, 2);
        assert(more.drop_last() =~= none);
    }
    lemma_with_map(none, name, more[0].1);
    lemma_column_there(row, name);
}

/// A `group` with no key and `on_empty: row` is one row of its aggregates over all rows.
proof fn lemma_group_one_row(
    e: opentide_semantics::env::Env,
    rows: opentide_semantics::env::Table,
    by: keys::KeyedBy,
    aggs_of: Seq<opentide_semantics::aggregate::AggregateOf>,
    past: Option<opentide_semantics::words::PastGroups>,
    at: Scope,
    more: Record,
)
    requires
        by.terms.len() == 0,
        by.missing is Same,
        aggregates(
            e,
            aggs_of,
            rows,
            Seq::new(rows.len(), |i: int| i),
            at.part(3).site,
            at.part(3).part(0),
        ) == Ok::<Record, Stop>(more),
    ensures
        opentide_semantics::nodes::group(
            e,
            rows,
            Seq::empty(),
            by,
            aggs_of,
            None,
            past,
            Some(OnEmpty::Row),
            at,
        ) matches Ok(out) && out.len() == 1 && out[0].row == over(Seq::empty(), more),
{
    lemma_one_group(by, rows, at.part(0), rows.len());
    reveal(opentide_semantics::nodes::group);
    assert(Seq::new(rows.len(), |i: int| i) =~= Seq::<int>::empty() || rows.len() > 0);
    let none = Seq::<(Text, Value)>::empty();
    let keys_row = Seq::new(0, |c: int| (Seq::<Text>::empty()[c], with_ints(Value::Missing)));
    assert(keys_row =~= none);
    assert(over(none, none) == none) by {
        reveal_with_fuel(over, 1);
    }
    reveal_with_fuel(opentide_semantics::env::each_row, 2);
}

/// The table of the input as its texts: one row, whose first column stands for them.
spec fn read_as_set(q: Asked, t: Tabled, name: Text) -> Tabled {
    Tabled {
        columns: Seq::empty(),
        may: |f: Fate<Seq<Record>>|
            match f {
                Err(stop) => (t.may)(Err(stop)),
                Ok(out) => out.len() == 1 && exists|input: Seq<Record>| #[trigger]
                    (t.may)(Ok(input)) && all_fit(q, t, input) && stands_for_texts(
                        text_at(out[0], name),
                        input,
                        name,
                    ),
            },
        ..t
    }
}

/// The `group` node gives what the input's table says.
proof fn lemma_set_gives(
    j: formal::Json,
    input: formal::Json,
    column_name: Text,
    of: Term,
    named: Seq<(Text, formal::Json)>,
    q: Asked,
    t: Tabled,
)
    requires
        is_node(j, "group"@, set_of(input, aggregate_json(column_name, Agg::Set(of)))),
        forall|y: means_as::Term| #[trigger]
            says_term(of.formal(), y) ==> y == means_as::Term::Field(column_name, None),
        gives(input, named, q, t),
        holds_texts(q, t),
        t.columns.len() > 0,
        t.columns[0].0 == column_name,
    ensures
        gives(j, named, q, read_as_set(q, t, column_name)),
{
    let t2 = read_as_set(q, t, column_name);
    reveal(gives);
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(j, p) && runs(q, w, named) && bare(at) implies #[trigger] gives_so(
        q,
        t2,
        w,
        p,
        at,
    ) by {
        lemma_set_table(w, p, at, j, input, column_name, of);
        if let means_as::Plan::Group { input: from, .. } = p {
            assert(bare(at.part(0)));
            assert(gives_so(q, t, w, *from, at.part(0)));
            if let Ok(rows) = table(w, *from, at.part(0)) {
                let read = bare_rows(rows);
                assert((t.may)(Ok(read)));
                assert forall|i: int| 0 <= i < rows.len() implies text_at(
                    #[trigger] rows[i].row,
                    column_name,
                ) is Str by {
                    assert(read[i] == rows[i].row);
                }
                let out = table(w, p, at)->Ok_0;
                let bare_out = bare_rows(out);
                assert(bare_out[0] == out[0].row);
                assert(all_fit(q, t2, bare_out)) by {
                    assert forall|i: int| 0 <= i < bare_out.len() implies fits_row(
                        q,
                        t2,
                        #[trigger] bare_out[i],
                    ) by {}
                }
            }
        }
    }
}

/// A run that has what the plans say has each plan that says something.
proof fn lemma_plans_all_there(named: Seq<(Text, formal::Json)>, w: World)
    requires
        plans_said(named, w),
        forall|i: int| 0 <= i < named.len() ==> says_some((#[trigger] named[i]).1),
    ensures
        plans_there(named, w),
{
    reveal(plans_said);
    assert forall|i: int| 0 <= i < named.len() implies w.module.plans.contains_key(
        (#[trigger] named[i]).0,
    ) && says_plan(named[i].1, w.module.plans[named[i].0]) by {
        assert(says_some(named[i].1));
        let p = choose|p: means_as::Plan| says_plan(named[i].1, p);
        assert(says_plan(named[i].1, p));
        assert(super::frame::says_some(named[i].1));
    }
}

/// The term that reads the one row gives the list of the input's texts.
proof fn lemma_set_term(
    w: World,
    y: means_as::Term,
    here: Scope,
    plan: formal::Json,
    named: Seq<(Text, formal::Json)>,
    q: Asked,
    t: Tabled,
    column_name: Text,
)
    requires
        gives(plan, named, q, read_as_set(q, t, column_name)),
        runs(q, w, named),
        bare(here),
        y matches means_as::Term::Scalar(p, c, params) && says_plan(plan, *p) && c == column_name
            && params.len() == 0,
    ensures
        texts_listed(q, t, column_name)(term(w, y, here)),
{
    let t2 = read_as_set(q, t, column_name);
    reveal(term);
    reveal(sets);
    if let means_as::Term::Scalar(p, c, params) = y {
        let none = Record::empty();
        assert(keys::set(Seq::empty(), sets(w, params), here.part(0)) =~= Ok::<Record, Stop>(none))
            by {
            assert(sets(w, params).len() == 0);
            assert(over(Record::empty(), Seq::empty()) == Record::empty());
        }
        let sc = Scope { row: Seq::empty(), ..here.part(1).given(none) };
        assert(sc.params =~= Map::empty()) by {
            reveal_with_fuel(as_map, 2);
        }
        assert(bare(sc));
        lemma_gives(plan, named, q, t2, w, *p, sc);
        match table(w, *p, sc) {
            Ok(rows) => {
                let out = bare_rows(rows);
                assert((t2.may)(Ok::<Seq<Record>, Stop>(out)));
                assert(out.len() == 1 && rows.len() == 1);
                let input = choose|input: Seq<Record>| #[trigger]
                    (t.may)(Ok(input)) && all_fit(q, t, input) && stands_for_texts(
                        text_at(out[0], column_name),
                        input,
                        column_name,
                    );
                let site = here.site.at(opentide_semantics::env::Crumb::Part(2));
                let mixed = shuffled(w.env, site, rows);
                assert(mixed[0] == rows[0]) by {
                    let turns = picked(w.env, site, rows.len());
                    assert(is_order(turns, rows.len()));
                    lemma_is_order(turns, rows.len());
                    assert(turns.contains(turns[0]));
                }
                assert(out[0] == rows[0].row);
                assert((t.may)(Ok::<Seq<Record>, Stop>(input)));
                assert(term(w, y, here) == Ok::<Value, Stop>(text_at(rows[0].row, column_name)));
            },
            Err(stop) => {
                assert((t.may)(Err::<Seq<Record>, Stop>(stop)));
            },
        }
    }
}

/// The set of a table's first column, read by its name, is the list of its texts.
pub(in crate::kql) proof fn lemma_reads_texts(
    before: Kql,
    after: Kql,
    table: Table,
    grouped: formal::Json,
    by_name: formal::Json,
    of: Term,
    x: Term,
)
    requires
        table.columns@.len() > 0,
        names_it(before, after, grouped, by_name),
        is_node(
            grouped,
            "group"@,
            set_of(table.plan.formal(), aggregate_json(table.columns@[0].0@, Agg::Set(of))),
        ),
        forall|y: means_as::Term| #[trigger]
            says_term(of.formal(), y) ==> y == means_as::Term::Field(table.columns@[0].0@, None),
        plainly(x.formal()),
        no_constant(x.formal()),
        forall|y: means_as::Term| #[trigger]
            says_term(x.formal(), y) ==> (y matches means_as::Term::Scalar(p, c, params)
                && says_plan(by_name, *p) && c == table.columns@[0].0@ && params.len() == 0),
    ensures
        reads_texts(before, after, table, x),
{
    let column_name = table.columns@[0].0@;
    assert forall|q: Asked, t: Tabled, w: World, at: Scope|
        #![trigger gives(table.plan.formal(), before.s.named(), q, t), sees(q, w), bare(at)]
        gives(table.plan.formal(), before.s.named(), q, t) && sees(q, w) && bare(at) && plans_said(
            after.s.named(),
            w,
        ) && t.columns == known(table.columns@) && t.stored == Map::<Text, Text>::empty()
            && doubled(t.columns[0].0) == t.columns[0].0 && q.names.contains(t.columns[0].0)
            && holds_texts(q, t) implies worth_any(
        w,
        x,
        at,
        texts_listed(q, t, t.columns[0].0),
    ) by {
        assert(t.columns[0].0 == column_name);
        lemma_set_gives(grouped, table.plan.formal(), column_name, of, before.s.named(), q, t);
        let t2 = read_as_set(q, t, column_name);
        let name_of_plan = after.s.named().last().0;
        lemma_named_plan(by_name, grouped, name_of_plan, before.s.named(), q, t2);
        assert(after.s.named().last() == (name_of_plan, grouped));
        lemma_plans_all_there(after.s.named(), w);
        assert(runs(q, w, after.s.named()));
        reveal(comes);
        assert forall|y: means_as::Term| #[trigger] says_term(x.formal(), y) implies comes(
            w,
            y,
            at,
            texts_listed(q, t, column_name),
        ) by {
            assert forall|here: Scope| #[trigger] alike(here, at) implies texts_listed(
                q,
                t,
                column_name,
            )(term(w, y, here)) by {
                lemma_set_term(w, y, here, by_name, after.s.named(), q, t, column_name);
            }
        }
        assert(worth_any(w, x, at, texts_listed(q, t, t.columns[0].0)));
    }
}

} // verus!
