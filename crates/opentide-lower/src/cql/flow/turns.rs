//! A chain of `map`s, each of which changes every row by itself, as one stage over the
//! events.
//!
//! The rows behind such a chain are those of the plan it starts at, each turned, in the
//! same places. So a chain may hold what it knows of a row in columns of the module's own,
//! which no event has: [`turns_from`] speaks of rows, and [`lemma_turns_flows`] says at the
//! end of the chain which stage the events went through. That is what a statement needs
//! whose `map`s ask which branch a row has taken.
//!
//! [`lemma_turns_start`] begins a chain, [`lemma_turns_map`] adds a `map` to it, and
//! [`lemma_turns_flows`] ends it.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table, Tuple, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_map_on, set_on, within};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};

#[cfg(verus_keep_ghost)]
use super::super::stages::Event;
#[cfg(verus_keep_ghost)]
use super::maps::{is_behind, lemma_then_holds, says_map, then_holds};
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// What may become of a row.
pub type Turns = spec_fn(Ground, Record, Record) -> bool;

/// Whether these rows are those, each turned, in the same places.
pub open spec fn turned(g: Ground, was: Table, rows: Table, turns: Turns) -> bool {
    &&& was.len() == rows.len()
    &&& forall|i: int| 0 <= i < was.len() ==> turns(g, (#[trigger] was[i]).row, rows[i].row)
}

/// Whether these are the rows that a plan of the draft `start` gives somewhere in the
/// world, each turned.
pub open spec fn from_start(w: World, start: formal::Json, rows: Table, turns: Turns) -> bool {
    exists|q: means::Plan, there: Scope|
        says_plan(start, q) && #[trigger] starts_at(w, q, there, rows, turns)
}

/// The same of one place.
pub open spec fn starts_at(
    w: World,
    q: means::Plan,
    there: Scope,
    rows: Table,
    turns: Turns,
) -> bool {
    table(w, q, there) matches Ok(was) && turned(ground(w), was, rows, turns)
}

/// Whether a plan gives, in every run and place, the rows that `start` gives in some
/// place of the same run, each turned.
pub open spec fn turns_from(
    j: formal::Json,
    start: formal::Json,
    names: Names,
    turns: Turns,
) -> bool {
    forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) ==> (#[trigger] table(
            w,
            p,
            at,
        ) matches Ok(rows) && from_start(w, start, rows, turns))
}

/// A flow is a chain of no `map`, of which each row is as it was and fits.
pub proof fn lemma_turns_start(start: formal::Json, names: Names, s: Shape, may: May)
    requires
        flows(start, names, s, may),
    ensures
        turns_from(start, start, names, |g: Ground, a: Record, b: Record| a == b && fit(g, s, a)),
{
    let turns = |g: Ground, a: Record, b: Record| a == b && fit(g, s, a);
    reveal(table_of);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(start, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && from_start(w, start, rows, turns)) by {
        assert(table(w, p, at) matches Ok(rows) && sits(ground(w), s, may, rows));
        let rows = table(w, p, at)->Ok_0;
        assert(turned(ground(w), rows, rows, turns)) by {
            assert forall|i: int| 0 <= i < rows.len() implies turns(
                ground(w),
                (#[trigger] rows[i]).row,
                rows[i].row,
            ) by {}
        }
        assert(starts_at(w, p, at, rows, turns));
    }
}

/// One more `map`: its terms have `values` on every row of which `good` holds, as it does
/// of each row that the chain before it gives, and `more` says what has become of a row
/// of the start behind it.
#[verifier::spinoff_prover]
pub proof fn lemma_turns_map(
    j: formal::Json,
    input: formal::Json,
    start: formal::Json,
    names: Names,
    of: Seq<(String, Term)>,
    turns: Turns,
    good: spec_fn(Ground, Record) -> bool,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    more: Turns,
)
    requires
        turns_from(input, start, names, turns),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> says_map(p, input, of, None, Seq::empty()),
        forall|g: Ground, a: Record, b: Record| #[trigger] turns(g, a, b) ==> good(g, b),
        forall|g: Ground, row: Record| (#[trigger] values(g, row)).len() == of.len(),
        forall|w: World, here: Scope, k: int|
            has_plans(w, names) && good(ground(w), here.row) && 0 <= k < of.len()
                ==> #[trigger] worth(w, of[k].1, here, values(ground(w), here.row)[k]),
        forall|w: World, a: Record, b: Record, new: Record|
            #![trigger turns(ground(w), a, b), is_behind(b, new, of, values(ground(w), b), None, Seq::empty())]
            has_plans(w, names) && turns(ground(w), a, b) && is_behind(
                b,
                new,
                of,
                values(ground(w), b),
                None,
                Seq::empty(),
            ) ==> more(ground(w), a, new),
    ensures
        turns_from(j, start, names, more),
{
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && from_start(w, start, rows, more)) by {
        let g = ground(w);
        assert(says_map(p, input, of, None, Seq::empty()));
        if let means::Plan::Map { input: q, set, keep, drop } = p {
            assert(says_plan(input, *q));
            assert(table(w, *q, at.part(0)) matches Ok(inner) && from_start(
                w,
                start,
                inner,
                turns,
            ));
            let inner = table(w, *q, at.part(0))->Ok_0;
            let (before, there) = choose|before: means::Plan, there: Scope|
                says_plan(start, before) && #[trigger] starts_at(w, before, there, inner, turns);
            let was = table(w, before, there)->Ok_0;
            let of_row = |row: Record| values(g, row);
            let holds = |row: Record| good(g, row);
            assert forall|i: int| 0 <= i < inner.len() implies holds(#[trigger] inner[i].row) by {
                assert(turns(g, was[i].row, inner[i].row));
            }
            assert forall|here: Scope, k: int|
                within(here, at) && holds(here.row) && 0 <= k < set.len() implies #[trigger] gives(
                w,
                set[k].1,
                here,
                of_row(here.row)[k],
            ) by {
                assert(worth(w, of[k].1, here, values(g, here.row)[k]));
                assert(says_term(of[k].1.formal(), set[k].1));
            }
            lemma_map_on(w, p, at, of_row, holds);
            let to = |row: Record| set_on(row, set, keep, drop, values(g, row));
            let out = inner.map_values(|x: Tuple| Tuple { row: to(x.row), ..x });
            assert(table(w, p, at)->Ok_0 =~= out);
            let columns = of.map_values(|one: (String, Term)| one.0@);
            assert(turned(g, was, out, more)) by {
                assert forall|i: int| 0 <= i < was.len() implies more(
                    g,
                    (#[trigger] was[i]).row,
                    out[i].row,
                ) by {
                    let (a, b) = (was[i].row, inner[i].row);
                    let new = to(b);
                    assert(turns(g, a, b));
                    assert(is_behind(b, new, of, values(g, b), None, Seq::empty())) by {
                        assert forall|c: Text| #[trigger]
                            value_at(new, c) == then_holds(
                                b,
                                columns,
                                values(g, b),
                                None,
                                Seq::empty(),
                                c,
                            ) by {
                            assert(values(g, b).len() == of.len());
                            lemma_then_holds(b, set, columns, values(g, b), None, Seq::empty(), c);
                        }
                    }
                }
            }
            assert(starts_at(w, before, there, out, more));
        }
    }
}

/// Rows that are those of a flow, each turned as one stage turns its event, and in the
/// order they were in, are those of the flow behind that stage.
proof fn lemma_turned_sits(
    g: Ground,
    s: Shape,
    t: Shape,
    may: May,
    does: spec_fn(Ground, Event, Event) -> bool,
    rows: Table,
    out: Table,
)
    requires
        sits(g, s, may, rows),
        rows.len() == out.len(),
        forall|i: int|
            0 <= i < rows.len() ==> fit(g, t, (#[trigger] out[i]).row) && changes(
                g,
                does,
                event_of(g, s.query, s.cols, rows[i].row),
                event_of(g, t.query, t.cols, out[i].row),
            ),
        forall|i: int, k: int|
            0 <= i < rows.len() && 0 <= k < rows.len() ==> #[trigger] (t.by)(
                g,
                out[i].row,
                out[k].row,
            ) == (s.by)(g, rows[i].row, rows[k].row),
    ensures
        sits(g, t, behind(may, each_by(does)), out),
{
    let stage = each_by(does);
    let (old, new) = (events(g, s, rows), events(g, t, out));
    assert forall|order: Seq<int>| #[trigger] in_turn(g, t.by, out, order) implies behind(
        may,
        stage,
    )(g, arranged(new, order)) by {
        assert forall|i: int, k: int| 0 <= i < k < order.len() implies (s.by)(
            g,
            rows[#[trigger] order[i]].row,
            rows[#[trigger] order[k]].row,
        ) by {
            assert(0 <= order[i] < rows.len() && 0 <= order[k] < rows.len());
            assert((t.by)(g, out[order[i]].row, out[order[k]].row));
        }
        let (before, after) = (arranged(old, order), arranged(new, order));
        assert(in_turn(g, s.by, rows, order));
        assert(may(g, before));
        let made = Seq::new(
            before.len(),
            |i: int| choose|e: Event| #[trigger] does(g, before[i], e) && alike(e, after[i]),
        );
        assert forall|i: int| 0 <= i < before.len() implies does(g, before[i], #[trigger] made[i])
            && alike(made[i], after[i]) by {
            assert(0 <= order[i] < rows.len());
            assert(fit(g, t, out[order[i]].row));
        }
        assert(may(g, before) && stage(g, before, made) && all_alike(made, after));
    }
    let was = choose|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order);
    assert(in_turn(g, t.by, out, was)) by {
        assert forall|i: int, k: int| 0 <= i < k < was.len() implies (t.by)(
            g,
            out[#[trigger] was[i]].row,
            out[#[trigger] was[k]].row,
        ) by {
            assert(0 <= was[i] < rows.len() && 0 <= was[k] < rows.len());
        }
    }
}

/// A chain that turns every row of a flow as one stage turns its event, and keeps the
/// rows in their order, is that stage.
pub proof fn lemma_turns_flows(
    j: formal::Json,
    start: formal::Json,
    names: Names,
    s: Shape,
    t: Shape,
    may: May,
    turns: Turns,
    does: spec_fn(Ground, Event, Event) -> bool,
)
    requires
        flows(start, names, s, may),
        turns_from(j, start, names, turns),
        forall|g: Ground, a: Record, b: Record|
            #![trigger turns(g, a, b)]
            fit(g, s, a) && turns(g, a, b) ==> fit(g, t, b) && changes(
                g,
                does,
                event_of(g, s.query, s.cols, a),
                event_of(g, t.query, t.cols, b),
            ),
        forall|g: Ground, a: Record, b: Record, x: Record, y: Record|
            #![trigger turns(g, a, x), turns(g, b, y)]
            fit(g, s, a) && fit(g, s, b) && turns(g, a, x) && turns(g, b, y) ==> (t.by)(g, x, y)
                == (s.by)(g, a, b),
    ensures
        flows(j, names, t, behind(may, each_by(does))),
{
    let last = |g: Ground, rows: Table| sits(g, t, behind(may, each_by(does)), rows);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && last(ground(w), rows)) by {
        let g = ground(w);
        assert(table(w, p, at) matches Ok(out) && from_start(w, start, out, turns));
        let out = table(w, p, at)->Ok_0;
        let (q, there) = choose|q: means::Plan, there: Scope|
            says_plan(start, q) && #[trigger] starts_at(w, q, there, out, turns);
        let rows = table(w, q, there)->Ok_0;
        assert(sits(g, s, may, rows)) by {
            reveal(table_of);
        }
        assert forall|i: int| 0 <= i < rows.len() implies fit(g, t, (#[trigger] out[i]).row)
            && changes(
            g,
            does,
            event_of(g, s.query, s.cols, rows[i].row),
            event_of(g, t.query, t.cols, out[i].row),
        ) by {
            assert(fit(g, s, rows[i].row));
            assert(turns(g, rows[i].row, out[i].row));
        }
        assert forall|i: int, k: int|
            0 <= i < rows.len() && 0 <= k < rows.len() implies #[trigger] (t.by)(
            g,
            out[i].row,
            out[k].row,
        ) == (s.by)(g, rows[i].row, rows[k].row) by {
            assert(fit(g, s, rows[i].row) && fit(g, s, rows[k].row));
            assert(turns(g, rows[i].row, out[i].row));
            assert(turns(g, rows[k].row, out[k].row));
        }
        lemma_turned_sits(g, s, t, may, does, rows, out);
    }
    reveal(table_of);
}

} // verus!
