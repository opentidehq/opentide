//! A `map` whose terms may give, at each place, another of several values: what a sort
//! of texts gives for two that are one without regard to case, which each place that
//! reads may order as it likes.
//!
//! [`lemma_mapped_by`] is [`lemma_map_flows`](super::lemma_map_flows) for such a node.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table, Tuple};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{
    May, Shape, all_alike, arranged, behind, changes, each_by, event_of, events, fit, flows,
    in_turn, sits,
};
#[cfg(verus_keep_ghost)]
use crate::cql::stages::Event;
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_table_of, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_map_some, set_on, some_of_row, with_some_values};

verus! {

/// Values for each term of a `map`, each allowed for the row.
pub open spec fn allowed(
    g: Ground,
    may_be: spec_fn(Ground, Record, int, Value) -> bool,
    row: Record,
    values: Seq<Value>,
    n: nat,
) -> bool {
    values.len() == n && forall|k: int| 0 <= k < n ==> may_be(g, row, k, #[trigger] values[k])
}

/// Whether a plan is a `map` over `input` whose terms give allowed values on a sound
/// row, each of which makes of it what the stage does; and whether the events stand to
/// each other as they did, whatever is chosen.
pub open spec fn maps_some(
    w: World,
    p: means::Plan,
    input: formal::Json,
    s: Shape,
    t: Shape,
    does: spec_fn(Ground, Event, Event) -> bool,
    may_be: spec_fn(Ground, Record, int, Value) -> bool,
) -> bool {
    let g = ground(w);
    p matches means::Plan::Map { input: q, set, keep, drop } && {
        &&& says_plan(input, *q)
        &&& forall|here: Scope, k: int|
            fit(g, s, here.row) && 0 <= k < set.len() ==> (#[trigger] term(
                w,
                set[k].1,
                here,
            ) matches Ok(v) && may_be(g, here.row, k, v))
        &&& forall|row: Record, values: Seq<Value>|
            #![trigger set_on(row, set, keep, drop, values)]
            fit(g, s, row) && allowed(g, may_be, row, values, set.len()) ==> {
                &&& fit(g, t, set_on(row, set, keep, drop, values))
                &&& changes(
                    g,
                    does,
                    event_of(g, s.query, s.cols, row),
                    event_of(g, t.query, t.cols, set_on(row, set, keep, drop, values)),
                )
            }
        &&& forall|a: Record, b: Record, x: Seq<Value>, y: Seq<Value>|
            #![trigger (t.by)(g, set_on(a, set, keep, drop, x), set_on(b, set, keep, drop, y))]
            fit(g, s, a) && fit(g, s, b) && allowed(g, may_be, a, x, set.len()) && allowed(
                g,
                may_be,
                b,
                y,
                set.len(),
            ) ==> (t.by)(g, set_on(a, set, keep, drop, x), set_on(b, set, keep, drop, y)) == (s.by)(
                g,
                a,
                b,
            )
    }
}

/// What a node makes of the rows of a node under it, where it gives a row for each, in
/// turn: of each it says `rel`.
pub open spec fn row_for_row(
    w: World,
    p: means::Plan,
    under: means::Plan,
    at: Scope,
    below: Scope,
    s: Shape,
    rel: spec_fn(World, means::Plan, Record, Record) -> bool,
) -> bool {
    table(w, under, below) matches Ok(rows) ==> (forall|i: int|
        0 <= i < rows.len() ==> fit(ground(w), s, #[trigger] rows[i].row)) ==> (table(w, p, at)
        matches Ok(out) && out.len() == rows.len() && forall|i: int|
        #![trigger out[i]]
        0 <= i < rows.len() ==> rel(w, p, rows[i].row, out[i].row))
}

/// Nodes that give a row for each row under them, in turn, are a stage where what they say
/// of a row and of the one read is what the stage does, and leaves the order.
pub proof fn lemma_rows_flow(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    t: Shape,
    may: May,
    does: spec_fn(Ground, Event, Event) -> bool,
    under: spec_fn(means::Plan) -> means::Plan,
    below: spec_fn(Scope) -> Scope,
    rel: spec_fn(World, means::Plan, Record, Record) -> bool,
)
    requires
        flows(input, names, s, may),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(j, p) && #[trigger] has_plans(w, names) ==> {
                &&& says_plan(input, under(p))
                &&& forall|at: Scope|
                    #[trigger] row_for_row(w, p, under(p), at, below(at), s, rel)
                &&& forall|row: Record, new: Record| #[trigger]
                    rel(w, p, row, new) && fit(ground(w), s, row) ==> {
                        &&& fit(ground(w), t, new)
                        &&& changes(
                            ground(w),
                            does,
                            event_of(ground(w), s.query, s.cols, row),
                            event_of(ground(w), t.query, t.cols, new),
                        )
                    }
                &&& forall|a: Record, b: Record, x: Record, y: Record|
                    #![trigger rel(w, p, a, x), rel(w, p, b, y)]
                    fit(ground(w), s, a) && fit(ground(w), s, b) && rel(w, p, a, x) && rel(
                        w,
                        p,
                        b,
                        y,
                    ) ==> (t.by)(ground(w), x, y) == (s.by)(ground(w), a, b)
            },
    ensures
        flows(j, names, t, behind(may, each_by(does))),
{
    let stage = each_by(does);
    let last = |g: Ground, rows: Table| sits(g, t, behind(may, stage), rows);
    let first = |g: Ground, rows: Table| sits(g, s, may, rows);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && last(ground(w), rows)) by {
        let g = ground(w);
        assert(says_plan(input, under(p)));
        lemma_table_of(w, input, under(p), below(at), names, first);
        let rows = table(w, under(p), below(at))->Ok_0;
        assert(row_for_row(w, p, under(p), at, below(at), s, rel));
        assert forall|i: int| 0 <= i < rows.len() implies fit(g, s, #[trigger] rows[i].row) by {}
        let out = table(w, p, at)->Ok_0;
        let (old, new) = (events(g, s, rows), events(g, t, out));
        assert forall|i: int| 0 <= i < rows.len() implies {
            &&& rel(w, p, rows[i].row, out[i].row)
            &&& fit(g, t, (#[trigger] out[i]).row)
            &&& changes(g, does, old[i], new[i])
        } by {
            assert(fit(g, s, rows[i].row));
            assert(rel(w, p, rows[i].row, out[i].row));
        }
        assert forall|i: int, k: int|
            0 <= i < rows.len() && 0 <= k < rows.len() implies #[trigger] (t.by)(
            g,
            out[i].row,
            out[k].row,
        ) == (s.by)(g, rows[i].row, rows[k].row) by {
            assert(fit(g, s, rows[i].row) && fit(g, s, rows[k].row));
            assert(rel(w, p, rows[i].row, out[i].row));
            assert(rel(w, p, rows[k].row, out[k].row));
        }
        assert forall|order: Seq<int>| #[trigger] in_turn(g, t.by, out, order) implies in_turn(
            g,
            s.by,
            rows,
            order,
        ) && behind(may, stage)(g, arranged(new, order)) by {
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
                |i: int|
                    choose|e: Event| #[trigger]
                        does(g, before[i], e) && super::alike(e, after[i]),
            );
            assert forall|i: int| 0 <= i < before.len() implies does(
                g,
                before[i],
                #[trigger] made[i],
            ) && super::alike(made[i], after[i]) by {
                assert(0 <= order[i] < rows.len());
                assert(changes(g, does, old[order[i]], new[order[i]]));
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
    reveal(table_of);
}

/// A `map` changes each event as the stage says, and no order, whichever of the values
/// its terms give at a place.
pub proof fn lemma_mapped_by(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    t: Shape,
    may: May,
    does: spec_fn(Ground, Event, Event) -> bool,
    may_be: spec_fn(Ground, Record, int, Value) -> bool,
)
    requires
        flows(input, names, s, may),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(j, p) && #[trigger] has_plans(w, names) ==> maps_some(
                w,
                p,
                input,
                s,
                t,
                does,
                may_be,
            ),
    ensures
        flows(j, names, t, behind(may, each_by(does))),
{
    let under = |p: means::Plan|
        match p {
            means::Plan::Map { input: q, .. } => *q,
            _ => p,
        };
    let below = |at: Scope| at.part(0);
    let rel = |w: World, p: means::Plan, row: Record, new: Record|
        p matches means::Plan::Map { set, keep, drop, .. } && exists|values: Seq<Value>|
            allowed(ground(w), may_be, row, values, set.len()) && new == #[trigger] set_on(
                row,
                set,
                keep,
                drop,
                values,
            );
    assert forall|w: World, p: means::Plan| #[trigger]
        says_plan(j, p) && #[trigger] has_plans(w, names) implies {
            &&& says_plan(input, under(p))
            &&& forall|at: Scope|
                #[trigger] row_for_row(w, p, under(p), at, below(at), s, rel)
            &&& forall|row: Record, new: Record| #[trigger]
                rel(w, p, row, new) && fit(ground(w), s, row) ==> {
                    &&& fit(ground(w), t, new)
                    &&& changes(
                        ground(w),
                        does,
                        event_of(ground(w), s.query, s.cols, row),
                        event_of(ground(w), t.query, t.cols, new),
                    )
                }
            &&& forall|a: Record, b: Record, x: Record, y: Record|
                #![trigger rel(w, p, a, x), rel(w, p, b, y)]
                fit(ground(w), s, a) && fit(ground(w), s, b) && rel(w, p, a, x) && rel(w, p, b, y)
                    ==> (t.by)(ground(w), x, y) == (s.by)(ground(w), a, b)
        } by {
        let g = ground(w);
        assert(maps_some(w, p, input, s, t, does, may_be));
        if let means::Plan::Map { input: q, set, keep, drop } = p {
            let of = |row: Record, k: int, v: Value| may_be(g, row, k, v);
            let good = |row: Record| fit(g, s, row);
            assert forall|at: Scope| #[trigger] row_for_row(w, p, *q, at, at.part(0), s, rel) by {
                if table(w, *q, at.part(0)) matches Ok(rows) && (forall|i: int|
                    0 <= i < rows.len() ==> fit(g, s, #[trigger] rows[i].row)) {
                    let rows = table(w, *q, at.part(0))->Ok_0;
                    assert forall|here: Scope, k: int|
                        good(here.row) && 0 <= k < set.len() implies (#[trigger] term(
                        w,
                        set[k].1,
                        here,
                    ) matches Ok(v) && of(here.row, k, v)) by {}
                    lemma_map_some(w, p, at, of, good);
                    let out = table(w, p, at)->Ok_0;
                    assert forall|i: int| #![trigger out[i]] 0 <= i < rows.len() implies rel(
                        w,
                        p,
                        rows[i].row,
                        out[i].row,
                    ) by {
                        assert(with_some_values(out[i], rows[i], set, keep, drop, of));
                        let values = choose|values: Seq<Value>| #[trigger]
                            some_of_row(out[i], rows[i], set, keep, drop, of, values);
                        assert forall|k: int| 0 <= k < set.len() implies may_be(
                            g,
                            rows[i].row,
                            k,
                            #[trigger] values[k],
                        ) by {
                            assert(of(rows[i].row, k, values[k]));
                        }
                        assert(allowed(g, may_be, rows[i].row, values, set.len()));
                        assert(out[i].row == set_on(rows[i].row, set, keep, drop, values));
                    }
                }
            }
        }
    }
    lemma_rows_flow(j, input, names, s, t, may, does, under, below, rel);
}

} // verus!
