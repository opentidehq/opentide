//! The events of a window that `start` and `end` give: what a plan that reads them is.
//!
//! The vendor gives the window as times "before the end of the main query"
//! (functions-join), which a plan writes as `subtract(end, duration)`. A time of a module
//! that no 64 bits hold is missing, and a source reads no bound there. So the meaning says
//! which events are read only of a run that ends at a time from 1970 on that 64 bits of
//! nanoseconds hold ([`ends_in_range`]). Of every other run it is proved that the plan
//! gives a table of rows that fit.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Fate;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table, Tuple, is_order, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::source_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, reached, table, term, time_or_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{self, event_row};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Clock;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Edges;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::{alike as told_alike, gives, lemma_moved_gives, lemma_plain_gives};

#[cfg(verus_keep_ghost)]
use super::super::stages::Events;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::joins::{
    edge_of, ends_in_range, windowed_event, windowed_events, windowed_rows,
};
#[cfg(verus_keep_ghost)]
use super::chain::{closed, first_layout, lemma_event_row};
#[cfg(verus_keep_ghost)]
use super::orders::lemma_is_order;
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// The run's own edge of the window, its start or its end.
pub open spec fn own_edge(w: World, start: bool) -> Option<int> {
    if start {
        w.run.start
    } else {
        w.run.end
    }
}

/// Whether a term of a window's edge is the time of that edge, or nothing where there is
/// none, in every run that ends in range.
pub open spec fn bounds(x: means::Term, before: Option<int>, start: bool) -> bool {
    forall|w: World, at: Scope|
        ends_in_range(ground(w)) ==> #[trigger] gives(
            w,
            x,
            at,
            time_or_missing(edge_of(ground(w), before, own_edge(w, start))),
        )
}

/// Whether a term has a value where it is read.
pub open spec fn has_value(w: World, x: means::Term, at: Scope) -> bool {
    exists|v: Value| #[trigger] gives(w, x, at, v)
}

/// Whether a term of a window's edge has some value in every run.
pub open spec fn has_edge(x: means::Term) -> bool {
    forall|w: World, at: Scope| #[trigger] has_value(w, x, at)
}

/// Where no time is written, the edge is the run's own.
pub proof fn lemma_own_bound(x: means::Term, start: bool)
    requires
        x == (if start {
            means::Term::Start
        } else {
            means::Term::End
        }),
    ensures
        bounds(x, None, start),
        has_edge(x),
{
    assert forall|w: World, at: Scope| #[trigger] has_value(w, x, at) by {
        assert(gives(w, x, at, time_or_missing(own_edge(w, start)))) by {
            reveal(gives);
            reveal(opentide_semantics::meaning::term);
        }
    }
    assert forall|w: World, at: Scope| ends_in_range(ground(w)) implies #[trigger] gives(
        w,
        x,
        at,
        time_or_missing(edge_of(ground(w), None, own_edge(w, start))),
    ) by {
        reveal(gives);
        reveal(opentide_semantics::meaning::term);
    }
}

/// Where a time is written, the edge is so long before the end of the run.
pub proof fn lemma_span_bound(xs: Seq<means::Term>, n: int, start: bool)
    requires
        0 < n,
        fits(n * 1_000_000),
        xs =~= seq![means::Term::End, means::Term::Const(Value::Duration(n * 1_000_000))],
    ensures
        bounds(means::Term::Call(means::Function::Subtract, xs, false), Some(n), start),
        has_edge(means::Term::Call(means::Function::Subtract, xs, false)),
{
    let x = means::Term::Call(means::Function::Subtract, xs, false);
    let by = Value::Duration(n * 1_000_000);
    assert forall|w: World, at: Scope| ends_in_range(ground(w)) implies #[trigger] gives(
        w,
        x,
        at,
        time_or_missing(edge_of(ground(w), Some(n), own_edge(w, start))),
    ) by {
        lemma_span_moves(w, xs, at, n * 1_000_000);
        lemma_span_value(w.run.end, n * 1_000_000);
    }
    assert forall|w: World, at: Scope| #[trigger] has_value(w, x, at) by {
        lemma_span_moves(w, xs, at, n * 1_000_000);
    }
}

/// A span before the run's end is that end moved back, whatever the end is.
proof fn lemma_span_moves(w: World, xs: Seq<means::Term>, at: Scope, by: int)
    requires
        xs =~= seq![means::Term::End, means::Term::Const(Value::Duration(by))],
    ensures
        gives(
            w,
            means::Term::Call(means::Function::Subtract, xs, false),
            at,
            crate::told::moves(false, time_or_missing(w.run.end), Value::Duration(by)),
        ),
{
    let end = time_or_missing(w.run.end);
    assert(gives(w, xs[0], at, end)) by {
        reveal(gives);
        reveal(opentide_semantics::meaning::term);
    }
    lemma_plain_gives(w, xs[1], at, Value::Duration(by));
    lemma_moved_gives(w, false, xs, at, end, Value::Duration(by));
}

/// So long before an end in range is a time that 64 bits hold.
proof fn lemma_span_value(end: Option<int>, by: int)
    requires
        end matches Some(t) ==> 0 <= t && fits(t),
        0 < by,
        fits(by),
    ensures
        crate::told::moves(false, time_or_missing(end), Value::Duration(by)) == time_or_missing(
            match end {
                Some(t) => Some(t - by),
                None => None,
            },
        ),
{
}

/// Events alike field by field are in a window or not together.
pub proof fn lemma_windowed_closed(query: Text, start: Option<int>, end: Option<int>)
    ensures
        closed(windowed_events(query, start, end)),
{
    let may = windowed_events(query, start, end);
    assert forall|g: Ground, a: Events, b: Events| #[trigger]
        may(g, a) && #[trigger] all_alike(a, b) implies may(g, b) by {
        if ends_in_range(g) {
            lemma_windowed_alike(query, start, end, g, a, b);
        }
    }
}

/// The same for one run that ends in range.
proof fn lemma_windowed_alike(
    query: Text,
    start: Option<int>,
    end: Option<int>,
    g: Ground,
    a: Events,
    b: Events,
)
    requires
        ends_in_range(g),
        windowed_events(query, start, end)(g, a),
        all_alike(a, b),
    ensures
        windowed_events(query, start, end)(g, b),
{
    let (edges, order) = choose|edges: Edges, order: Seq<int>|
        #![trigger is_order(order, windowed_rows(g, start, end, edges).len())]
        is_order(order, windowed_rows(g, start, end, edges).len()) && all_alike(
            arranged(
                windowed_rows(g, start, end, edges).map_values(
                    |t: Tuple| event_of(g, query, first_layout(), t.row),
                ),
                order,
            ),
            a,
        );
    let here = windowed_rows(g, start, end, edges).map_values(
        |t: Tuple| event_of(g, query, first_layout(), t.row),
    );
    lemma_alike_twice(arranged(here, order), a, b);
    assert(is_order(order, windowed_rows(g, start, end, edges).len()));
}

/// What is alike to what is alike is alike.
proof fn lemma_alike_twice(a: Events, b: Events, c: Events)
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

/// Whether a plan is a source of the search's events between two edges.
pub open spec fn reads_between(p: means::Plan, start: Option<int>, end: Option<int>) -> bool {
    &&& p matches means::Plan::Source { names: of, clock, window } && of == seq!["events"@] && clock
        == means::Choice::Set(Clock::Time) && (window matches means::Reach::Between(x, y) && bounds(
        x,
        start,
        true,
    ) && bounds(y, end, false) && has_edge(x) && has_edge(y))
}

/// In every run such a source gives the events between two values.
proof fn lemma_window_read(
    w: World,
    p: means::Plan,
    at: Scope,
    start: Option<int>,
    end: Option<int>,
) -> (r: (Value, Value))
    requires
        reads_between(p, start, end),
    ensures
        table(w, p, at) == Fate::<Table>::Ok(
            nodes::source(w.run.events, seq!["events"@], Clock::Time, r.0, r.1, Edges::RightOpen),
        ),
{
    let (x, y) = match p {
        means::Plan::Source { window: means::Reach::Between(x, y), .. } => (x, y),
        _ => arbitrary(),
    };
    assert(has_value(w, x, at.part(9).part(0)));
    assert(has_value(w, y, at.part(9).part(1)));
    let from = choose|v: Value| #[trigger] gives(w, x, at.part(9).part(0), v);
    let to = choose|v: Value| #[trigger] gives(w, y, at.part(9).part(1), v);
    lemma_given(w, x, at.part(9).part(0), from);
    lemma_given(w, y, at.part(9).part(1), to);
    source_is(w, p, at);
    assert(taken(w.env, means::Choice::Set(Clock::Time)) == Clock::Time);
    lemma_reached_between(
        w,
        seq!["events"@],
        means::Choice::Set(Clock::Time),
        x,
        y,
        at.part(9),
        from,
        to,
    );
    (from, to)
}

/// The table of such a source is the rows of the events in the window, each end excluded
/// after it and included before it.
proof fn lemma_window_table(
    w: World,
    p: means::Plan,
    at: Scope,
    start: Option<int>,
    end: Option<int>,
)
    requires
        reads_between(p, start, end),
        ends_in_range(ground(w)),
    ensures
        table(w, p, at) matches Ok(rows) && rows =~= windowed_rows(
            ground(w),
            start,
            end,
            Edges::RightOpen,
        ),
{
    let g = ground(w);
    let (x, y) = match p {
        means::Plan::Source { window: means::Reach::Between(x, y), .. } => (x, y),
        _ => arbitrary(),
    };
    let from = time_or_missing(edge_of(g, start, own_edge(w, true)));
    let to = time_or_missing(edge_of(g, end, own_edge(w, false)));
    assert(term(w, x, at.part(9).part(0)) == Fate::<Value>::Ok(from)) by {
        assert(gives(w, x, at.part(9).part(0), from));
        lemma_given(w, x, at.part(9).part(0), from);
    }
    assert(term(w, y, at.part(9).part(1)) == Fate::<Value>::Ok(to)) by {
        assert(gives(w, y, at.part(9).part(1), to));
        lemma_given(w, y, at.part(9).part(1), to);
    }
    source_is(w, p, at);
    assert(taken(w.env, means::Choice::Set(Clock::Time)) == Clock::Time);
    assert(from == time_or_missing(edge_of(g, start, g.run.start)));
    lemma_one_time(edge_of(g, start, g.run.start));
    lemma_one_time(edge_of(g, end, g.run.end));
    let inside = windowed_event(g, start, end, Edges::RightOpen);
    assert forall|read: spec_fn(opentide_semantics::env::Event) -> bool|
        (forall|v: opentide_semantics::env::Event| #[trigger]
            read(v) == inside(v)) implies #[trigger] g.run.events.filter(read)
        == g.run.events.filter(inside) by {
        assert(read =~= inside);
    }
    let rows = table(w, p, at)->Ok_0;
    lemma_reached_between(
        w,
        seq!["events"@],
        means::Choice::Set(Clock::Time),
        x,
        y,
        at.part(9),
        from,
        to,
    );
    assert(rows == nodes::source(
        w.run.events,
        seq!["events"@],
        Clock::Time,
        from,
        to,
        Edges::RightOpen,
    ));
    assert(rows.len() == g.run.events.filter(inside).len());
    assert(rows =~= windowed_rows(g, start, end, Edges::RightOpen));
}

/// What a source between two times reaches: the events from the first included to the
/// second excluded.
proof fn lemma_reached_between(
    w: World,
    names: Seq<Text>,
    clock: means::Choice<Clock>,
    x: means::Term,
    y: means::Term,
    at: Scope,
    from: Value,
    to: Value,
)
    requires
        term(w, x, at.part(0)) == Fate::<Value>::Ok(from),
        term(w, y, at.part(1)) == Fate::<Value>::Ok(to),
    ensures
        reached(w, names, clock, means::Reach::Between(x, y), at) == Fate::<Table>::Ok(
            nodes::source(w.run.events, names, taken(w.env, clock), from, to, Edges::RightOpen),
        ),
{
    reveal(reached);
    reveal(opentide_semantics::meaning::term);
}

/// A time, or nothing, is no list of one.
proof fn lemma_one_time(at: Option<int>)
    ensures
        opentide_semantics::value::one(time_or_missing(at)) == time_or_missing(at),
{
    reveal_with_fuel(opentide_semantics::value::one, 2);
}

/// What a term always has, it has where it is read.
proof fn lemma_given(w: World, x: means::Term, at: Scope, v: Value)
    requires
        gives(w, x, at, v),
    ensures
        term(w, x, at) == Fate::<Value>::Ok(v),
{
    reveal(gives);
    assert(told_alike(at, at));
}

/// A plan of the events between two edges is a flow of the events in the window, where
/// every run that the names are told of ends in range.
pub proof fn lemma_window_flows(
    j: formal::Json,
    names: Names,
    s: Shape,
    start: Option<int>,
    end: Option<int>,
)
    requires
        forall|p: means::Plan| #[trigger] says_plan(j, p) ==> reads_between(p, start, end),
        s.cols == first_layout(),
        forall|g: Ground, a: Record, b: Record| #[trigger] (s.by)(g, a, b),
        forall|g: Ground, row: Record| #[trigger] (s.also)(g, row),
        forall|g: Ground| #[trigger] (names.given)(g) ==> logged_fields(g),
    ensures
        flows(j, names, s, windowed_events(s.query, start, end)),
{
    reveal(table_of);
    let may = windowed_events(s.query, start, end);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && sits(ground(w), s, may, rows)) by {
        let g = ground(w);
        assert(logged_fields(g));
        let (from, to) = lemma_window_read(w, p, at, start, end);
        if ends_in_range(g) {
            lemma_window_table(w, p, at, start, end);
        }
        lemma_window_sits(g, s, start, end, from, to);
    }
}

/// The rows that a source gives of a run's events, between any two values, fit.
proof fn lemma_source_fits(g: Ground, s: Shape, from: Value, to: Value)
    requires
        logged_fields(g),
        s.cols == first_layout(),
        forall|h: Ground, row: Record| #[trigger] (s.also)(h, row),
    ensures
        ({
            let rows = nodes::source(
                g.run.events,
                seq!["events"@],
                Clock::Time,
                from,
                to,
                Edges::RightOpen,
            );
            forall|i: int| 0 <= i < rows.len() ==> fit(g, s, (#[trigger] rows[i]).row)
        }),
{
    let rows = nodes::source(
        g.run.events,
        seq!["events"@],
        Clock::Time,
        from,
        to,
        Edges::RightOpen,
    );
    let inside = |v: opentide_semantics::env::Event|
        {
            &&& nodes::named(seq!["events"@], v.source)
            &&& match opentide_semantics::value::one(from) {
                Value::Time(t) => t < v.time || (t == v.time && opentide_semantics::keys::first_in(
                    Edges::RightOpen,
                )),
                _ => true,
            }
            &&& match opentide_semantics::value::one(to) {
                Value::Time(t) => v.time < t || (t == v.time && opentide_semantics::keys::last_in(
                    Edges::RightOpen,
                )),
                _ => true,
            }
        };
    assert forall|read: spec_fn(opentide_semantics::env::Event) -> bool|
        (forall|v: opentide_semantics::env::Event| #[trigger]
            read(v) == inside(v)) implies #[trigger] g.run.events.filter(read)
        == g.run.events.filter(inside) by {
        assert(read =~= inside);
    }
    let read = g.run.events.filter(inside);
    assert(rows.len() == read.len());
    assert forall|i: int| 0 <= i < rows.len() implies fit(g, s, (#[trigger] rows[i]).row) by {
        let v = read[i];
        assert(rows[i].row == event_row(v));
        assert(read.contains(v));
        g.run.events.lemma_filter_contains_rev(inside, v);
        let k = choose|k: int| 0 <= k < g.run.events.len() && g.run.events[k] == v;
        assert(logged(g.run.events[k]));
        lemma_event_row(g, s.query, v);
    }
}

/// The rows that such a source gives are sound, and in any order are what may be.
proof fn lemma_window_sits(
    g: Ground,
    s: Shape,
    start: Option<int>,
    end: Option<int>,
    from: Value,
    to: Value,
)
    requires
        logged_fields(g),
        s.cols == first_layout(),
        forall|h: Ground, a: Record, b: Record| #[trigger] (s.by)(h, a, b),
        forall|h: Ground, row: Record| #[trigger] (s.also)(h, row),
        ends_in_range(g) ==> nodes::source(
            g.run.events,
            seq!["events"@],
            Clock::Time,
            from,
            to,
            Edges::RightOpen,
        ) =~= windowed_rows(g, start, end, Edges::RightOpen),
    ensures
        sits(
            g,
            s,
            windowed_events(s.query, start, end),
            nodes::source(g.run.events, seq!["events"@], Clock::Time, from, to, Edges::RightOpen),
        ),
{
    let rows = nodes::source(
        g.run.events,
        seq!["events"@],
        Clock::Time,
        from,
        to,
        Edges::RightOpen,
    );
    lemma_source_fits(g, s, from, to);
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
    assert forall|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order) implies windowed_events(
        s.query,
        start,
        end,
    )(g, arranged(events(g, s, rows), order)) by {
        if ends_in_range(g) {
            let after = arranged(events(g, s, rows), order);
            let there = windowed_rows(g, start, end, Edges::RightOpen);
            assert(rows =~= there);
            let here = there.map_values(|t: Tuple| event_of(g, s.query, first_layout(), t.row));
            assert(here =~= events(g, s, rows));
            assert(is_order(order, there.len()));
            assert(all_alike(arranged(here, order), after));
        }
    }
}

} // verus!
