//! The chain of stages: what stays of a flow from one stage to the next.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table, Tuple, is_order, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::source_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::lemma_with;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, reached, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{event_row, stored};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, holds, own, place, value_at, with};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Clock;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::session::refers;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_all, has_plans, lemma_named_table, table_of};

#[cfg(verus_keep_ghost)]
use super::super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::chain::*;
#[cfg(verus_keep_ghost)]
use super::boxes::lemma_place_of;
#[cfg(verus_keep_ghost)]
use super::layouts::lemma_seen;
#[cfg(verus_keep_ghost)]
use super::orders::lemma_is_order;
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// A plan that has been given a name is the same flow by that name.
pub proof fn lemma_named_flow(
    j: formal::Json,
    r: formal::Json,
    name: Text,
    of: Names,
    more: Names,
    s: Shape,
    may: May,
)
    requires
        flows(j, of, s, may),
        refers(r, name),
        has_all(more, of),
        more.plans.len() == of.plans.len() + 1,
        more.plans.last() == (name, j),
    ensures
        flows(r, more, s, may),
{
    let sat = |g: Ground, rows: Table| sits(g, s, may, rows);
    assert(table_of(j, of, sat)) by {
        reveal(table_of);
    }
    lemma_named_table(j, r, name, of, more, sat);
    assert(flows(r, more, s, may)) by {
        reveal(table_of);
    }
}

// ---- The first flow
/// The columns of a search: none written.
pub open spec fn first_layout() -> Layout {
    Layout {
        made: Set::empty(),
        numbers: Set::empty(),
        lists: Set::empty(),
        changed: false,
        no_time: false,
        event: super::super::meaning::Event::Row,
        elements: Map::empty(),
        around: Seq::empty(),
    }
}

/// The row of an event of a run is sound where nothing is written yet.
proof fn lemma_event_row(g: Ground, query: Text, v: opentide_semantics::env::Event)
    requires
        a_row(v.fields),
    ensures
        sound(g, query, first_layout(), event_row(v)),
{
    let row = event_row(v);
    let fields = stored(v.fields);
    lemma_own_names();
    assert forall|c: Text| !own(c) implies flat(#[trigger] value_at(row, c)) by {
        let a = with(fields, "$time"@, Value::Time(v.time));
        let b = with(a, "$arrived"@, Value::Time(v.arrived));
        let d = with(b, "$id"@, Value::Str(v.id));
        lemma_with(fields, "$time"@, Value::Time(v.time), c);
        lemma_with(a, "$arrived"@, Value::Time(v.arrived), c);
        lemma_with(b, "$id"@, Value::Str(v.id), c);
        lemma_with(d, "$source"@, Value::Str(v.source), c);
        assert(value_at(row, c) == value_at(fields, c));
        if holds(fields, c) {
            lemma_place_of(fields, c);
            let at = place(fields, c);
            assert(fields.contains(fields[at]));
            let is = |c: (Text, Value)| !(c.1 is Missing);
            v.fields.lemma_filter_contains_rev(is, fields[at]);
            let i = choose|i: int| 0 <= i < v.fields.len() && v.fields[i] == fields[at];
            assert(flat(v.fields[i].1));
        }
    }
    let a = with(fields, "$time"@, Value::Time(v.time));
    let b = with(a, "$arrived"@, Value::Time(v.arrived));
    let d = with(b, "$id"@, Value::Str(v.id));
    lemma_with(b, "$id"@, Value::Str(v.id), "$id"@);
    lemma_with(d, "$source"@, Value::Str(v.source), "$id"@);
    assert(value_at(row, "$id"@) == Value::Str(v.id));
    lemma_seen(g, query, first_layout(), row);
}

/// The module's own columns of an event are its own, and apart.
proof fn lemma_own_names()
    ensures
        own("$time"@),
        own("$arrived"@),
        own("$id"@),
        own("$source"@),
        "$id"@ != "$source"@,
{
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    reveal_strlit("$source");
}

/// The plan of a search's source is a flow of the events the search reads.
pub proof fn lemma_source_flows(j: formal::Json, names: Names, s: Shape)
    requires
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> (p matches means::Plan::Source { names: of, clock, window } && of
                == seq!["events"@] && clock == means::Choice::Set(Clock::Time) && window is Run),
        s.cols == first_layout(),
        forall|g: Ground, a: Record, b: Record| #[trigger] (s.by)(g, a, b),
        forall|g: Ground, row: Record| #[trigger] (s.also)(g, row),
        forall|g: Ground| #[trigger] (names.given)(g) ==> logged_fields(g),
    ensures
        flows(j, names, s, searched(s.query, s.cols)),
{
    reveal(table_of);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && sits(ground(w), s, searched(s.query, s.cols), rows)) by {
        let g = ground(w);
        assert(logged_fields(g));
        source_is(w, p, at);
        let rows = searched_rows(g);
        assert(table(w, p, at) matches Ok(given) && given =~= rows) by {
            assert(taken(w.env, means::Choice::Set(Clock::Time)) == Clock::Time);
            assert forall|read: spec_fn(opentide_semantics::env::Event) -> bool|
                (forall|v: opentide_semantics::env::Event| #[trigger]
                    read(v) == searched_event(g)(v)) implies #[trigger] g.run.events.filter(read)
                == searched_events(g) by {
                assert(read =~= searched_event(g));
            }
            reveal(reached);
        }
        let rows = table(w, p, at)->Ok_0;
        assert(rows =~= searched_rows(g));
        let read = searched_events(g);
        assert forall|i: int| 0 <= i < rows.len() implies fit(g, s, (#[trigger] rows[i]).row) by {
            let v = read[i];
            assert(rows[i].row == event_row(v));
            assert(read.contains(v));
            g.run.events.lemma_filter_contains_rev(searched_event(g), v);
            let k = choose|k: int| 0 <= k < g.run.events.len() && g.run.events[k] == v;
            assert(a_row(g.run.events[k].fields));
            lemma_event_row(g, s.query, v);
        }
        let same = Seq::new(rows.len(), |i: int| i);
        assert forall|x: int| #[trigger] same.contains(x) <==> 0 <= x < rows.len() by {
            if 0 <= x < rows.len() {
                assert(same[x] == x);
            }
        }
        lemma_is_order(same, rows.len());
        assert(in_turn(g, s.by, rows, same)) by {
            assert forall|i: int, k: int| 0 <= i < k < same.len() implies (s.by)(
                g,
                rows[#[trigger] same[i]].row,
                rows[#[trigger] same[k]].row,
            ) by {}
        }
        assert forall|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order) implies searched(
            s.query,
            s.cols,
        )(g, arranged(events(g, s, rows), order)) by {
            let after = arranged(events(g, s, rows), order);
            let here = rows.map_values(|t: Tuple| event_of(g, s.query, s.cols, t.row));
            assert(here =~= events(g, s, rows));
            assert(is_order(order, rows.len()));
            assert(all_alike(arranged(here, order), after));
        }
    }
}

} // verus!
