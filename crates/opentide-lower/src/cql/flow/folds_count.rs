//! `count()`: an aggregate that counts the rows, or those with a value in a field, says
//! how many events there are, or how many of them have the field.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::meaning::{column_of, field};
#[cfg(verus_keep_ghost)]
use super::super::stages::aggregates::{
    count, counted, given_values, gives_one, held_by, shows, values,
};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::aggregates::{Reading, alone};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Asked as Stated, Event};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Events, there};
#[cfg(verus_keep_ghost)]
use super::columns::{lemma_field_settled, settled};
#[cfg(verus_keep_ghost)]
use super::folds::{Said, folded, grouped_row, read_from, says_at, says_of};
#[cfg(verus_keep_ghost)]
use super::folds_row::{lemma_value_flows, one_column};
#[cfg(verus_keep_ghost)]
use super::ways::by_keys;
#[cfg(verus_keep_ghost)]
use super::worth_there;
#[cfg(verus_keep_ghost)]
use super::{May, Shape, arranged, asked, behind, events, fit, flows};
#[cfg(verus_keep_ghost)]
use crate::form::{Agg, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{aggregate_json, lemma_aggregate_says, says_aggregate};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_absent, lemma_there, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::folded::{every, group_at, lemma_exact_of_all, lemma_read_order, read_order};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
#[cfg(verus_keep_ghost)]
use crate::told::second;

verus! {

/// `count()`: as many as the events.
pub open spec fn says_all() -> Said {
    |e: Env, read: Events, v: Value| v == Value::Int(read.len() as int)
}

/// `count(f)`: as many as the events that have the field.
pub open spec fn says_values(f: Text) -> Said {
    |e: Env, read: Events, v: Value| v == Value::Int(values(read, f).len() as int)
}

/// What an aggregate that counts, with no options, is read as.
pub(in crate::cql) proof fn lemma_counting(
    j: formal::Json,
    column: Text,
    of: Option<Term>,
    a: means::Aggregate,
)
    requires
        says_aggregate(j, a),
        dressed(
            j,
            aggregate_json(
                column,
                match of {
                    Some(of) => Agg::Count(of),
                    None => Agg::Rows,
                },
            ),
        ),
    ensures
        a.name == column,
        a.agg is Count,
        !a.each,
        a.order is None,
        a.condition is None,
        a.estimate is None,
        match (of, a.of) {
            (Some(of), Some(x)) => says_term(of.formal(), x),
            (None, None) => true,
            _ => false,
        },
{
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("where");
    reveal_strlit("elements");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("estimate");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    reveal_strlit("count");
    let base = aggregate_json(
        column,
        match of {
            Some(of) => Agg::Count(of),
            None => Agg::Rows,
        },
    );
    let head = seq![("name"@, formal::Json::Str(column)), ("agg"@, formal::Json::Str("count"@))];
    let all = match of {
        Some(of) => head.push(("of"@, of.formal())),
        None => head,
    };
    assert(base->Object_0 =~= all);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    if of is Some {
        lemma_there(all, 2);
    }
    assert(get(base, "where"@) is None);
    assert(get(base, "elements"@) is None);
    assert(get(base, "order"@) is None);
    assert(get(base, "max"@) is None);
    assert(get(base, "estimate"@) is None);
    lemma_aggregate_says(j, a);
    assert(get(j, "name"@) == get(base, "name"@));
    assert(get(j, "agg"@) == get(base, "agg"@));
    assert(get(j, "of"@) == get(base, "of"@));
    assert(get(j, "where"@) == get(base, "where"@));
    assert(get(j, "elements"@) == get(base, "elements"@));
    assert(get(j, "order"@) == get(base, "order"@));
    assert(get(j, "max"@) == get(base, "max"@));
    assert(get(j, "estimate"@) == get(base, "estimate"@));
    reveal(form::agg);
}

/// An aggregate of all rows says how many events there are.
pub proof fn lemma_says_all(names: Names, s: Shape, j: formal::Json, column: Text)
    requires
        dressed(j, aggregate_json(column, Agg::Rows)),
    ensures
        says_of(names, s, j, column, says_all()),
{
    assert forall|w: World, a: means::Aggregate, rows: Table, at: Scope| #[trigger]
        says_at(names, s, j, column, says_all(), w, a, rows, at) by {
        if says_aggregate(j, a) {
            reveal(opentide_semantics::meaning::agg);
            lemma_counting(j, column, None, a);
            let good = |row: Record| true;
            lemma_exact_of_all(w, a, rows, at, None, good);
            lemma_read_order(w.env, rows, at);
        }
    }
}

/// How many of some events have a field, one by one.
spec fn having(read: Events, name: Text) -> nat
    decreases read.len(),
{
    if read.len() == 0 {
        0
    } else {
        having(read.drop_last(), name) + if there(read.last()(name)) {
            1nat
        } else {
            0nat
        }
    }
}

/// As many values as events that have the field.
proof fn lemma_values_len(read: Events, name: Text)
    ensures
        values(read, name).len() == having(read, name),
    decreases read.len(),
{
    reveal(Seq::filter);
    let of = read.map_values(held_by(name));
    if read.len() > 0 {
        lemma_values_len(read.drop_last(), name);
        assert(of.drop_last() =~= read.drop_last().map_values(held_by(name)));
        assert(of.last() == read.last()(name));
        assert(given_values()(of.last()) == there(read.last()(name)));
    }
}

/// As many values are present as events have the field, where each is the field's.
proof fn lemma_having(items: Seq<Value>, read: Events, name: Text)
    requires
        read.len() == items.len(),
        forall|i: int| 0 <= i < items.len() ==> #[trigger] items[i] == read[i](name),
    ensures
        present(items).len() == having(read, name),
    decreases items.len(),
{
    reveal(Seq::filter);
    if items.len() > 0 {
        let (fewer, front) = (read.drop_last(), items.drop_last());
        assert forall|i: int| 0 <= i < front.len() implies #[trigger] front[i] == fewer[i](
            name,
        ) by {
            assert(front[i] == items[i] && fewer[i] == read[i]);
        }
        lemma_having(front, fewer, name);
        assert(items[items.len() - 1] == read[items.len() - 1](name));
    }
}

/// The term of a field gives, at every place of a row that fits, what the field holds.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_term_gives(
    names: Names,
    s: Shape,
    term: Term,
    name: Text,
    w: World,
    x: means::Term,
    at: Scope,
)
    requires
        has_plans(w, names),
        says_term(term.formal(), x),
        worth_there(names, s.query, s.cols, term, |q: crate::cql::meaning::Asked| field(q, name)),
    ensures
        forall|here: Scope|
            #![trigger within(here, at)]
            within(here, at) && fit(ground(w), s, here.row) ==> crate::told::gives(
                w,
                x,
                here,
                field(asked(ground(w), s.query, s.cols, here.row), name),
            ),
{
    let says = |q: crate::cql::meaning::Asked| field(q, name);
    assert forall|here: Scope|
        #![trigger within(here, at)]
        within(here, at) && fit(ground(w), s, here.row) implies crate::told::gives(
        w,
        x,
        here,
        field(asked(ground(w), s.query, s.cols, here.row), name),
    ) by {
        lemma_one_gives(names, s, term, says, w, x, here);
    }
}

/// The same at one place.
#[verifier::spinoff_prover]
proof fn lemma_one_gives(
    names: Names,
    s: Shape,
    term: Term,
    says: spec_fn(crate::cql::meaning::Asked) -> Value,
    w: World,
    x: means::Term,
    here: Scope,
)
    requires
        has_plans(w, names),
        says_term(term.formal(), x),
        worth_there(names, s.query, s.cols, term, says),
        fit(ground(w), s, here.row),
    ensures
        crate::told::gives(w, x, here, says(asked(ground(w), s.query, s.cols, here.row))),
{
    hide(crate::told::plans::has_plans);
    hide(crate::cql::flow::sound);
    hide(crate::cql::flow::asked);
    assert(crate::cql::flow::sound(ground(w), s.query, s.cols, here.row));
    assert(crate::told::worth(w, term, here, says(asked(ground(w), s.query, s.cols, here.row))));
}

/// An aggregate that counts the values of a field says how many events have it.
#[verifier::spinoff_prover]
pub proof fn lemma_says_values(
    names: Names,
    s: Shape,
    j: formal::Json,
    column: Text,
    name: Text,
    term: Term,
)
    requires
        dressed(j, aggregate_json(column, Agg::Count(term))),
        name.len() > 0,
        worth_there(names, s.query, s.cols, term, |q: crate::cql::meaning::Asked| field(q, name)),
    ensures
        says_of(names, s, j, column, says_values(name)),
{
    hide(crate::cql::flow::sound);
    hide(crate::cql::meaning::field);
    assert forall|w: World, a: means::Aggregate, rows: Table, at: Scope| #[trigger]
        says_at(names, s, j, column, says_values(name), w, a, rows, at) by {
        if has_plans(w, names) && says_aggregate(j, a) && (forall|i: int|
            0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row)) {
            let g = ground(w);
            lemma_counting(j, column, Some(term), a);
            reveal(opentide_semantics::meaning::agg);
            let good = |row: Record| fit(g, s, row);
            let value = |row: Record| field(asked(g, s.query, s.cols, row), name);
            lemma_term_gives(names, s, term, name, w, a.of->Some_0, group_at(at));
            lemma_exact_of_all(w, a, rows, at, Some(value), good);
            lemma_read_order(w.env, rows, at);
            lemma_read_values(g, s, rows, read_order(w.env, rows, at), name, value);
        }
    }
}

/// The values that the node reads are present as often as the events have the field.
pub(super) proof fn lemma_read_values(
    g: Ground,
    s: Shape,
    rows: Table,
    turn: Seq<int>,
    name: Text,
    value: spec_fn(Record) -> Value,
)
    requires
        name.len() > 0,
        forall|i: int| 0 <= i < turn.len() ==> 0 <= #[trigger] turn[i] < rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> fit(g, s, (#[trigger] rows[i]).row),
        forall|row: Record| #[trigger] value(row) == field(asked(g, s.query, s.cols, row), name),
    ensures
        present(turn.map_values(|i: int| one(value(rows[i].row)))).len() == values(
            arranged(events(g, s, rows), turn),
            name,
        ).len(),
{
    let read = arranged(events(g, s, rows), turn);
    let items = turn.map_values(|i: int| one(value(rows[i].row)));
    assert forall|i: int| 0 <= i < items.len() implies #[trigger] items[i] == read[i](name) by {
        assert(0 <= turn[i] < rows.len());
        assert(read[i] == events(g, s, rows)[turn[i]]);
        let row = rows[turn[i]].row;
        assert(fit(g, s, row));
        lemma_field_settled(g, s.query, s.cols, row, name);
    }
    lemma_having(items, read, name);
    lemma_values_len(read, name);
}

/// What `count()` says, of all events or of those with a field.
pub open spec fn count_said(of: Option<Text>) -> Said {
    match of {
        None => says_all(),
        Some(f) => says_values(f),
    }
}

/// A count of no events gives a row unless the open value says none.
pub open spec fn a_row_of_none() -> spec_fn(Env) -> bool {
    |e: Env| !second(e, "cql:empty_aggregate"@)
}

/// A grouping of all rows that counts is a flow of `count()`.
pub(in crate::cql) proof fn lemma_count_flows(
    j: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    t: Shape,
    reading: Reading,
    of: Option<Text>,
    name: Text,
)
    requires
        folded(
            j,
            names,
            s,
            may,
            a_row_of_none(),
            grouped_row(seq![column_of(name)], seq![count_said(of)]),
        ),
        name.len() > 0,
        t.cols == one_column(name, true),
        t.by == by_keys(Seq::empty(), false),
        forall|g: Ground, row: Record| #[trigger]
            (t.also)(g, row) == !(value_at(row, column_of(name)) is Missing),
        forall|q: Stated, before: Events, after: Events|
            count(q, before, of, false, name, after) ==> #[trigger] (reading.gives)(
                q,
                before,
                after,
            ),
    ensures
        flows(j, names, t, behind(may, alone(reading))),
{
    let said = count_said(of);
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
        &&& forall|e: Event| #[trigger]
            shows(e, name, v) && e(name) == v ==> (reading.gives)(rows_asked(g), read, seq![e])
    } by {
        let q = rows_asked(g);
        assert(counted(q, read, of, false, v));
        assert(settled(v)) by {
            reveal_with_fuel(one, 2);
        }
        assert forall|e: Event| #[trigger] shows(e, name, v) && e(name) == v implies (
        reading.gives)(q, read, seq![e]) by {
            assert(seq![e][0] == e);
            assert(gives_one(q, read, name, v, seq![e]));
            assert(count(q, read, of, false, name, seq![e]));
        }
    }
    assert forall|g: Ground| !of_none(g.env) implies #[trigger] (reading.gives)(
        rows_asked(g),
        Seq::empty(),
        Seq::empty(),
    ) by {
        let q = rows_asked(g);
        let none = Seq::<Event>::empty();
        let zero = Value::Int(0);
        assert(values(none, of->Some_0).len() == 0) by {
            reveal(Seq::filter);
            assert(none.map_values(held_by(of->Some_0)) =~= Seq::<Value>::empty());
        }
        assert(counted(q, none, of, false, zero));
        assert(gives_one(q, none, name, zero, Seq::empty()));
        assert(count(q, none, of, false, name, Seq::empty()));
    }
    lemma_value_flows(j, names, s, may, of_none, said, t, reading, name, true, true);
}

} // verus!
