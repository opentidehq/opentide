//! A grouping without keys: what its plan gives of the rows before it, and when that
//! is what an aggregate function of the query gives.
//!
//! A proof goes in two parts. [`folded`] says of a plan that it gives one row, or
//! none, made of the rows before it, and what holds of that row; each node on top of
//! the `group` keeps this and changes what holds. [`lemma_folds_flows`] then says
//! that such a plan is a flow of the stage that the function is.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_mir::json as _;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Stop, Table, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::OnEmpty;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::stages::read::aggregates::{Reading, alone};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Events, in_any_order};
#[cfg(verus_keep_ghost)]
use super::sort_terms::picks;
#[cfg(verus_keep_ghost)]
use super::ways::by_keys;
#[cfg(verus_keep_ghost)]
use super::{May, Shape, arranged, behind, event_of, events, fit, flows, in_turn, sits};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{lemma_group_says, says_aggregate};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::folded::{
    every, group_at, group_own, lemma_one_row, lemma_read_order, read_order, row_said,
};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_node, lemma_table_of, table_of};

verus! {

/// What an aggregate may say of the rows it reads, in the order it reads them.
pub type Said = spec_fn(Env, Events, Value) -> bool;

/// Whether an aggregate of a node gives a column that says `said` of the rows.
pub open spec fn says_of(
    names: Names,
    s: Shape,
    j: formal::Json,
    column: Text,
    said: Said,
) -> bool {
    forall|w: World, a: means::Aggregate, rows: Table, at: Scope| #[trigger]
        says_at(names, s, j, column, said, w, a, rows, at)
}

/// The same in one run, of one reading of the aggregate, at one place.
pub open spec fn says_at(
    names: Names,
    s: Shape,
    j: formal::Json,
    column: Text,
    said: Said,
    w: World,
    a: means::Aggregate,
    rows: Table,
    at: Scope,
) -> bool {
    has_plans(w, names) && says_aggregate(j, a) && (forall|i: int|
        0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row)) ==> a.name == column
        && (opentide_semantics::aggregate::aggregate(
        w.env,
        opentide_semantics::meaning::agg(w, a),
        rows,
        every(rows.len()),
        group_at(at).site,
        group_own(at),
    ) matches Ok(v) && said(
        w.env,
        arranged(events(ground(w), s, rows), read_order(w.env, rows, at)),
        v,
    ))
}

/// What holds of the one row, of the events that its aggregates read.
pub type Holds = spec_fn(Ground, Events, Record) -> bool;

/// Whether a table is one row made of these rows, or none of no rows where none is
/// asked for.
pub open spec fn made_of(
    g: Ground,
    s: Shape,
    rows: Table,
    of_none: spec_fn(Env) -> bool,
    holds: Holds,
    out: Table,
) -> bool {
    if rows.len() == 0 && !of_none(g.env) {
        out.len() == 0
    } else {
        out.len() == 1 && exists|read: Events| #[trigger]
            in_any_order(events(g, s, rows), read) && holds(g, read, out[0].row)
    }
}

/// Whether a plan gives, in every run, what [`made_of`] says of the rows of a flow.
pub open spec fn folded(
    j: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    of_none: spec_fn(Env) -> bool,
    holds: Holds,
) -> bool {
    table_of(
        j,
        names,
        |g: Ground, out: Table|
            exists|rows: Table| #[trigger]
                sits(g, s, may, rows) && made_of(g, s, rows, of_none, holds, out),
    )
}

/// The row of the columns that the aggregates give.
pub open spec fn row_of(columns: Seq<Text>, values: Seq<Value>) -> Record {
    over(Seq::empty(), Seq::new(columns.len(), |k: int| (columns[k], values[k])))
}

/// What holds of the row of a `group` without keys: each column holds what its
/// aggregate says.
pub open spec fn grouped_row(columns: Seq<Text>, said: Seq<Said>) -> Holds {
    |g: Ground, read: Events, row: Record|
        exists|values: Seq<Value>|
            #![trigger row_of(columns, values)]
            values.len() == columns.len() && row == row_of(columns, values) && forall|k: int|
                0 <= k < columns.len() ==> (#[trigger] said[k])(g.env, read, values[k])
}

/// What a `group` does with no rows.
pub open spec fn on_none(a_row: bool) -> OnEmpty {
    if a_row {
        OnEmpty::Row
    } else {
        OnEmpty::None
    }
}

/// A `group` without keys over a flow is folded from its rows.
pub proof fn lemma_group_folds(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    aggs: Seq<formal::Json>,
    on: formal::Json,
    of_none: spec_fn(Env) -> bool,
    columns: Seq<Text>,
    said: Seq<Said>,
)
    requires
        is_node(
            j,
            "group"@,
            seq![
                ("input"@, input),
                ("keys"@, formal::Json::List(Seq::empty())),
                ("aggs"@, formal::Json::List(aggs)),
                ("on_empty"@, on),
            ],
        ),
        flows(input, names, s, may),
        columns.len() == aggs.len(),
        said.len() == aggs.len(),
        forall|k: int|
            0 <= k < aggs.len() ==> says_of(names, s, #[trigger] aggs[k], columns[k], said[k]),
        forall|e: Env| #[trigger] picks::<OnEmpty>(on, e, on_none(of_none(e))),
    ensures
        folded(j, names, s, may, of_none, grouped_row(columns, said)),
{
    let holds = grouped_row(columns, said);
    let first = |g: Ground, rows: Table| sits(g, s, may, rows);
    let last = |g: Ground, out: Table|
        exists|rows: Table| #[trigger]
            sits(g, s, may, rows) && made_of(g, s, rows, of_none, holds, out);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(out) && last(ground(w), out)) by {
        let g = ground(w);
        lemma_group_node(j, input, aggs, on, p);
        if let means::Plan::Group {
            input: q,
            names: keyed,
            keys,
            aggs: of,
            max_groups,
            on_empty,
            ..
        } = p {
            lemma_table_of(w, input, *q, at.part(0), names, first);
            let rows = table(w, *q, at.part(0))->Ok_0;
            assert(sits(g, s, may, rows));
            let turn = read_order(w.env, rows, at);
            let read = arranged(events(g, s, rows), turn);
            let values = Seq::new(
                of.len(),
                |k: int|
                    opentide_semantics::aggregate::aggregate(
                        w.env,
                        opentide_semantics::meaning::agg(w, of[k]),
                        rows,
                        every(rows.len()),
                        group_at(at).site,
                        group_own(at),
                    )->Ok_0,
            );
            assert forall|k: int| 0 <= k < of.len() implies (#[trigger] of[k]).name == columns[k]
                && opentide_semantics::aggregate::aggregate(
                w.env,
                opentide_semantics::meaning::agg(w, of[k]),
                rows,
                every(rows.len()),
                group_at(at).site,
                group_own(at),
            ) == Ok::<Value, Stop>(values[k]) && said[k](w.env, read, values[k]) by {
                assert(says_of(names, s, aggs[k], columns[k], said[k]));
                assert(says_at(names, s, aggs[k], columns[k], said[k], w, of[k], rows, at));
                assert(says_aggregate(aggs[k], of[k]));
            }
            lemma_one_row(w, p, at, rows, values);
            let out = table(w, p, at)->Ok_0;
            assert(on_empty is Some);
            assert(picks::<OnEmpty>(on, w.env, on_none(of_none(w.env))));
            if !(rows.len() == 0 && !of_none(g.env)) {
                assert(out.len() == 1);
                assert(out[0].row =~= row_of(columns, values)) by {
                    assert(Seq::new(of.len(), |k: int| (of[k].name, values[k])) =~= Seq::new(
                        columns.len(),
                        |k: int| (columns[k], values[k]),
                    ));
                }
                lemma_read_order(w.env, rows, at);
                assert(events(g, s, rows).len() == rows.len());
                assert(is_order(turn, rows.len()));
                assert(read =~= turn.map_values(|i: int| events(g, s, rows)[i]));
                assert(in_any_order(events(g, s, rows), read));
                assert(holds(g, read, out[0].row));
            }
            assert(made_of(g, s, rows, of_none, holds, out));
        }
    }
    assert(folded(j, names, s, may, of_none, holds)) by {
        reveal(table_of);
    }
}

/// What a `group` without keys is read as.
pub proof fn lemma_group_node(
    j: formal::Json,
    input: formal::Json,
    aggs: Seq<formal::Json>,
    on: formal::Json,
    p: means::Plan,
)
    requires
        is_node(
            j,
            "group"@,
            seq![
                ("input"@, input),
                ("keys"@, formal::Json::List(Seq::empty())),
                ("aggs"@, formal::Json::List(aggs)),
                ("on_empty"@, on),
            ],
        ),
        says_plan(j, p),
    ensures
        p matches means::Plan::Group { input: q, names, keys, aggs: of, max_groups, on_empty, .. }
            && crate::made::says_plan(input, *q) && names.len() == 0 && keys.terms.len() == 0
            && of.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> says_aggregate(aggs[k], #[trigger] of[k])) && max_groups is None
            && (on_empty matches Some(c) && opentide_semantics::form::option::<OnEmpty>(on) == Some(
            c,
        )),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("keys");
    reveal_strlit("aggs");
    reveal_strlit("on_empty");
    reveal_strlit("max_groups");
    let members = seq![
        ("input"@, input),
        ("keys"@, formal::Json::List(Seq::empty())),
        ("aggs"@, formal::Json::List(aggs)),
        ("on_empty"@, on),
    ];
    lemma_node(j, "group"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "keys"@ && members[2].0 == "aggs"@
        && members[3].0 == "on_empty"@);
    assert(get(j, "max_groups"@) is None);
    lemma_group_says(j, p);
    if let means::Plan::Group { names, keys, aggs: of, .. } = p {
        assert(names.zip_with(keys.terms).len() == 0);
        assert forall|k: int| 0 <= k < aggs.len() implies says_aggregate(
            aggs[k],
            #[trigger] of[k],
        ) by {}
    }
}

/// Whether an event is that of a row of the flow.
pub open spec fn genuine(g: Ground, s: Shape, e: super::super::stages::Event) -> bool {
    exists|row: Record| #[trigger] fit(g, s, row) && e == event_of(g, s.query, s.cols, row)
}

/// Whether every event that was read is that of a row of the flow.
pub open spec fn read_from(g: Ground, s: Shape, read: Events) -> bool {
    forall|i: int| 0 <= i < read.len() ==> genuine(g, s, #[trigger] read[i])
}

/// The event of a row without the whole of it, which no field is.
pub open spec fn row_event(g: Ground, t: Shape, row: Record) -> super::super::stages::Event {
    |name: Text|
        if name.len() == 0 {
            Value::Missing
        } else {
            event_of(g, t.query, t.cols, row)(name)
        }
}

/// What is read of the rows of a table is read of them in any order they stand in.
pub(in crate::cql) proof fn lemma_read_of_arranged(of: Events, order: Seq<int>, read: Events)
    requires
        is_order(order, of.len()),
        in_any_order(of, read),
    ensures
        in_any_order(arranged(of, order), read),
{
    let before = arranged(of, order);
    let n = of.len();
    let turn = choose|turn: Seq<int>|
        #![trigger is_order(turn, n)]
        is_order(turn, n) && read =~= turn.map_values(|i: int| of[i]);
    lemma_order_hits(order, n);
    let back = Seq::new(n, |i: int| order.index_of(turn[i]));
    assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] back[i] < n && order[back[i]]
        == turn[i] by {
        assert(order.contains(turn[i]));
    }
    assert forall|i: int, j: int| 0 <= i < j < n implies #[trigger] back[i]
        != #[trigger] back[j] by {
        assert(turn[i] != turn[j]);
    }
    assert(is_order(back, before.len()));
    assert(read =~= back.map_values(|i: int| before[i]));
}

/// An order names every number below its length.
pub(in crate::cql) proof fn lemma_order_hits(order: Seq<int>, n: nat)
    requires
        is_order(order, n),
    ensures
        forall|x: int| 0 <= x < n ==> #[trigger] order.contains(x),
{
    assert(order.no_duplicates());
    order.unique_seq_to_set();
    let below = vstd::set_lib::set_int_range(0, n as int);
    vstd::set_lib::lemma_int_range(0, n as int);
    assert(order.to_set().subset_of(below)) by {
        assert forall|x: int| #[trigger] order.to_set().contains(x) implies below.contains(x) by {
            let i = choose|i: int| 0 <= i < order.len() && order[i] == x;
        }
    }
    vstd::set_lib::lemma_subset_equality(order.to_set(), below);
    assert forall|x: int| 0 <= x < n implies #[trigger] order.contains(x) by {
        assert(below.contains(x));
    }
}

/// A plan that is folded from the rows of a flow is a flow of the stage that the
/// function is, where every row that may come of it is one that the function gives.
pub(in crate::cql) proof fn lemma_folds_flows(
    j: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    of_none: spec_fn(Env) -> bool,
    holds: Holds,
    t: Shape,
    reading: Reading,
)
    requires
        folded(j, names, s, may, of_none, holds),
        t.by == by_keys(Seq::empty(), false),
        forall|g: Ground, read: Events, row: Record|
            #![trigger read_from(g, s, read), holds(g, read, row)]
            (read.len() > 0 || of_none(g.env)) && read_from(g, s, read) && holds(g, read, row)
                ==> fit(g, t, row) && (reading.gives)(
                rows_asked(g),
                read,
                seq![row_event(g, t, row)],
            ),
        forall|g: Ground|
            !of_none(g.env) ==> #[trigger] (reading.gives)(
                rows_asked(g),
                Seq::empty(),
                Seq::empty(),
            ),
    ensures
        flows(j, names, t, behind(may, alone(reading))),
{
    let stage = alone(reading);
    let said = behind(may, stage);
    let last = |g: Ground, out: Table| sits(g, t, said, out);
    let first = |g: Ground, out: Table|
        exists|rows: Table| #[trigger]
            sits(g, s, may, rows) && made_of(g, s, rows, of_none, holds, out);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(out) && last(ground(w), out)) by {
        let g = ground(w);
        lemma_table_of(w, j, p, at, names, first);
        let out = table(w, p, at)->Ok_0;
        let rows = choose|rows: Table| #[trigger]
            sits(g, s, may, rows) && made_of(g, s, rows, of_none, holds, out);
        let order = choose|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order);
        let before = arranged(events(g, s, rows), order);
        assert(may(g, before));
        assert(events(g, s, rows).len() == rows.len());
        let none = rows.len() == 0 && !of_none(g.env);
        let read = if none {
            Seq::<super::super::stages::Event>::empty()
        } else {
            choose|read: Events| #[trigger]
                in_any_order(events(g, s, rows), read) && holds(g, read, out[0].row)
        };
        let made = if none {
            Seq::<super::super::stages::Event>::empty()
        } else {
            seq![row_event(g, t, out[0].row)]
        };
        if none {
            assert(in_any_order(before, read)) by {
                let nothing = Seq::<int>::empty();
                assert(before.len() == 0);
                assert(is_order(nothing, before.len()));
                assert(read =~= nothing.map_values(|i: int| before[i]));
            }
            assert((reading.gives)(rows_asked(g), read, made));
        } else {
            assert(in_any_order(events(g, s, rows), read) && holds(g, read, out[0].row));
            assert(read_from(g, s, read)) by {
                let turn = choose|turn: Seq<int>|
                    #![trigger is_order(turn, rows.len())]
                    is_order(turn, rows.len()) && read =~= turn.map_values(
                        |i: int| events(g, s, rows)[i],
                    );
                assert forall|i: int| 0 <= i < read.len() implies genuine(
                    g,
                    s,
                    #[trigger] read[i],
                ) by {
                    assert(0 <= turn[i] < rows.len());
                    let row = rows[turn[i]].row;
                    assert(fit(g, s, row));
                    assert(read[i] == events(g, s, rows)[turn[i]]);
                }
            }
            lemma_read_of_arranged(events(g, s, rows), order, read);
            assert(read.len() == rows.len());
        }
        assert(stage(g, before, made));
        let after = events(g, t, out);
        assert(crate::cql::flow::all_alike(made, after)) by {
            assert forall|i: int| 0 <= i < made.len() implies crate::cql::flow::alike(
                #[trigger] made[i],
                #[trigger] after[i],
            ) by {}
        }
        assert forall|o: Seq<int>| #[trigger] in_turn(g, t.by, out, o) implies said(
            g,
            arranged(after, o),
        ) by {
            assert(arranged(after, o) =~= after);
            assert(may(g, before) && stage(g, before, made));
        }
        assert(sits(g, t, said, out)) by {
            let same = Seq::new(out.len(), |i: int| i);
            assert(in_turn(g, t.by, out, same));
        }
    }
    assert(flows(j, names, t, said)) by {
        reveal(table_of);
    }
}

} // verus!
