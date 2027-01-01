//! The chain of stages: what stays of a flow from one stage to the next.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Step;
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
use opentide_semantics::value::{Record, Text, Value, holds, leaves, own, place, value_at, with};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Clock;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;

#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::session::refers;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_all, has_plans, lemma_named_table, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::{alike as told_alike, gives, worth};

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Layout, field};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::chain::*;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::boxes::lemma_place_of;
#[cfg(verus_keep_ghost)]
use super::fields::nth;
#[cfg(verus_keep_ghost)]
use super::layouts::{array_of, lemma_seen, seems};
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
pub proof fn lemma_event_row(g: Ground, query: Text, v: opentide_semantics::env::Event)
    requires
        logged(v),
    ensures
        sound(g, query, first_layout(), event_row(v)),
{
    let row = event_row(v);
    let fields = stored(v.fields);
    lemma_own_names();
    assert forall|c: Text| !own(c) implies flat(#[trigger] value_at(row, c)) && one_string(
        value_at(row, c),
    ) by {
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
            assert(flat(v.fields[i].1) && one_string(v.fields[i].1));
        }
    }
    assert forall|c: Text| !own(c) && !first_layout().lists.contains(c) implies one_string(
        #[trigger] value_at(row, c),
    ) by {}
    let a = with(fields, "$time"@, Value::Time(v.time));
    let b = with(a, "$arrived"@, Value::Time(v.arrived));
    let d = with(b, "$id"@, Value::Str(v.id));
    lemma_with(b, "$id"@, Value::Str(v.id), "$id"@);
    lemma_with(d, "$source"@, Value::Str(v.source), "$id"@);
    assert(value_at(row, "$id"@) == Value::Str(v.id));
    assert forall|c: Text| c == "$time"@ || c == "$arrived"@ implies value_at(row, c)
        == Value::Time(
        if c == "$time"@ {
            v.time
        } else {
            v.arrived
        },
    ) by {
        lemma_with(fields, "$time"@, Value::Time(v.time), c);
        lemma_with(a, "$arrived"@, Value::Time(v.arrived), c);
        lemma_with(b, "$id"@, Value::Str(v.id), c);
        lemma_with(d, "$source"@, Value::Str(v.source), c);
    }
    assert(value_at(row, "$time"@) is Time && value_at(row, "$arrived"@) is Time);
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
        "$time"@ != "$source"@,
        "$time"@ != "$id"@,
        "$time"@ != "$arrived"@,
        "$arrived"@ != "$source"@,
        "$arrived"@ != "$id"@,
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
            assert(logged(g.run.events[k]));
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

// ---- From one stage to the next
/// Whether events that are alike field by field are held or not together.
pub open spec fn closed(may: May) -> bool {
    forall|g: Ground, a: Events, b: Events| #[trigger]
        may(g, a) && #[trigger] all_alike(a, b) ==> may(g, b)
}

/// What is behind a stage is closed, and so is what a search reads.
pub proof fn lemma_behind_closed(may: May, stage: Stage)
    ensures
        closed(behind(may, stage)),
{
    assert forall|g: Ground, a: Events, b: Events| #[trigger]
        behind(may, stage)(g, a) && #[trigger] all_alike(a, b) implies behind(may, stage)(g, b) by {
        let (before, made) = choose|before: Events, made: Events| #[trigger]
            may(g, before) && #[trigger] stage(g, before, made) && all_alike(made, a);
        lemma_alike_on(made, a, b);
        assert(may(g, before) && stage(g, before, made) && all_alike(made, b));
    }
}

proof fn lemma_alike_on(a: Events, b: Events, c: Events)
    requires
        all_alike(a, b),
        all_alike(b, c),
    ensures
        all_alike(a, c),
{
    assert forall|i: int| 0 <= i < a.len() implies alike(#[trigger] a[i], c[i]) by {
        assert(alike(a[i], b[i]));
        assert(alike(b[i], c[i]));
        let (x, y, z) = (a[i], b[i], c[i]);
        assert forall|name: Text| name.len() > 0 implies #[trigger] x(name) == z(name) by {
            assert(x(name) == y(name));
            assert(y(name) == z(name));
        }
    }
}

/// Where a search may read some events, it may read any that are alike with them field by field.
pub proof fn lemma_searched_closed(query: Text, cols: Layout)
    ensures
        closed(searched(query, cols)),
{
    assert forall|g: Ground, a: Events, b: Events| #[trigger]
        searched(query, cols)(g, a) && #[trigger] all_alike(a, b) implies searched(query, cols)(
        g,
        b,
    ) by {
        let here = searched_rows(g).map_values(|t: Tuple| event_of(g, query, cols, t.row));
        let order = choose|order: Seq<int>| #[trigger]
            is_order(order, searched_rows(g).len()) && all_alike(arranged(here, order), a);
        lemma_alike_on(arranged(here, order), a, b);
    }
}

/// A stage that leaves each event as it is leaves what there may be.
pub proof fn lemma_unchanged(may: May, does: Does)
    requires
        closed(may),
        forall|g: Ground, x: Event, y: Event| #[trigger] does(g, x, y) <==> y == x,
    ensures
        behind(may, each_by(does)) == may,
{
    let made = behind(may, each_by(does));
    assert forall|g: Ground, after: Events| #[trigger] made(g, after) == may(g, after) by {
        if made(g, after) {
            let (before, some) = choose|before: Events, some: Events| #[trigger]
                may(g, before) && #[trigger] each_by(does)(g, before, some) && all_alike(
                    some,
                    after,
                );
            assert forall|i: int| 0 <= i < before.len() implies #[trigger] some[i] == before[i] by {
                let each = |x: Event, y: Event| does(g, x, y);
                assert(each(before[i], some[i]));
            }
            assert(some =~= before);
        }
        if may(g, after) {
            let each = |x: Event, y: Event| does(g, x, y);
            assert forall|i: int| 0 <= i < after.len() implies each(
                after[i],
                #[trigger] after[i],
            ) by {
                assert(does(g, after[i], after[i]));
            }
            assert(each_by(does)(g, after, after));
            assert(may(g, after) && each_by(does)(g, after, after) && all_alike(after, after));
        }
    }
    assert(made =~= may);
}

/// Where the event is kept changes no field of a row.
pub proof fn lemma_event_moved(j: formal::Json, names: Names, s: Shape, t: Shape, may: May)
    requires
        flows(j, names, s, may),
        t.query == s.query,
        t.by == s.by,
        t.also == s.also,
        same_columns(t.cols, s.cols),
    ensures
        flows(j, names, t, may),
{
    assert forall|g: Ground, row: Record| #[trigger] fit(g, s, row) implies fit(g, t, row)
        && event_of(g, t.query, t.cols, row) == event_of(g, s.query, s.cols, row) by {
        lemma_seen(g, s.query, s.cols, row);
        lemma_seen(g, t.query, t.cols, row);
        assert(seems(s.cols, row));
        assert(seems(t.cols, row)) by {
            assert(t.cols.numbers == s.cols.numbers);
            assert(t.cols.made == s.cols.made);
            assert(t.cols.lists == s.cols.lists);
            assert(t.cols.elements == s.cols.elements);
            assert(t.cols.changed == s.cols.changed);
        }
        let (a, b) = (event_of(g, t.query, t.cols, row), event_of(g, s.query, s.cols, row));
        assert forall|name: Text| #[trigger] a(name) == b(name) by {
            if name.len() > 0 {
                assert(array_of(t.cols, name) == array_of(s.cols, name));
                assert(field(asked(g, t.query, t.cols, row), name) == field(
                    asked(g, s.query, s.cols, row),
                    name,
                ));
            }
        }
        assert(a =~= b);
    }
    reveal(table_of);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && sits(ground(w), t, may, rows)) by {
        let g = ground(w);
        assert(table(w, p, at) matches Ok(found) && sits(g, s, may, found));
        let rows = table(w, p, at)->Ok_0;
        assert forall|i: int| 0 <= i < rows.len() implies fit(g, t, (#[trigger] rows[i]).row) by {
            assert(fit(g, s, rows[i].row));
        }
        assert forall|i: int| 0 <= i < rows.len() implies events(g, t, rows)[i]
            == #[trigger] events(g, s, rows)[i] by {
            assert(fit(g, s, rows[i].row));
        }
        assert(events(g, t, rows) =~= events(g, s, rows));
        let was = choose|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order);
        assert(in_turn(g, t.by, rows, was));
        assert forall|order: Seq<int>| #[trigger] in_turn(g, t.by, rows, order) implies may(
            g,
            arranged(events(g, t, rows), order),
        ) by {
            assert(in_turn(g, s.by, rows, order));
        }
    }
}

/// Stages read up to some columns are read up to the same with the event kept elsewhere.
pub proof fn lemma_chain_moved(
    means: Means,
    start: Layout,
    steps: Seq<Step>,
    stages: Seq<Stage>,
    end: Layout,
    moved: Layout,
)
    requires
        reads_chain(means, start, steps, stages, end),
        same_columns(moved, end),
    ensures
        reads_chain(means, start, steps, stages, moved),
{
    if steps.len() > 0 {
        let (before, after) = choose|before: Layout, after: Layout| #[trigger]
            means_at(means, before, steps.last(), stages.last(), after) && reads_chain(
                means,
                start,
                steps.drop_last(),
                stages.drop_last(),
                before,
            ) && same_columns(end, after);
        assert(means_at(means, before, steps.last(), stages.last(), after));
        assert(same_columns(moved, after));
    }
}

/// A session that has all of another's plans has all that that one has all of.
pub proof fn lemma_has_all_then(a: Names, b: Names, c: Names)
    requires
        has_all(b, a),
        has_all(c, b),
    ensures
        has_all(c, a),
{
    assert forall|i: int| 0 <= i < a.plans.len() implies #[trigger] a.plans[i] == c.plans[i] by {
        assert(a.plans[i] == b.plans[i]);
        assert(b.plans[i] == c.plans[i]);
    }
}

/// What `{"row": "values"}` gives of a row: its values, without the module's own.
pub open spec fn row_values(row: Record) -> Value {
    Value::List(leaves(Value::Map(row.filter(|c: (Text, Value)| !own(c.0)))))
}

/// The term of a whole row has the values of the row.
pub proof fn lemma_row_worth(names: Names, query: Text, cols: Layout, term: Term, values: Each)
    requires
        forall|x: means::Term| #[trigger] says_term(term.formal(), x) ==> x == means::Term::Row,
        forall|q: Asked| (#[trigger] values(q))[0] == row_values(q.row),
    ensures
        worth_there(names, query, cols, term, nth(values, 0)),
{
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(
            ground(w),
            query,
            cols,
            here.row,
        ) implies #[trigger] worth(
        w,
        term,
        here,
        nth(values, 0)(asked(ground(w), query, cols, here.row)),
    ) by {
        let v = nth(values, 0)(asked(ground(w), query, cols, here.row));
        assert(v == row_values(here.row));
        assert forall|x: means::Term| #[trigger] says_term(term.formal(), x) implies gives(
            w,
            x,
            here,
            v,
        ) by {
            assert forall|there: Scope| #[trigger] told_alike(there, here) implies (
            opentide_semantics::meaning::term(w, x, there) matches Ok(u) && u == v) by {
                let is = |c: (Text, Value)| !own(c.0);
                assert forall|f: spec_fn((Text, Value)) -> bool|
                    (forall|c: (Text, Value)| #[trigger]
                        f(c) == is(c)) implies #[trigger] there.row.filter(f) == there.row.filter(
                    is,
                ) by {
                    assert(f =~= is);
                }
                reveal(opentide_semantics::meaning::term);
            }
            reveal(gives);
        }
    }
}

} // verus!
