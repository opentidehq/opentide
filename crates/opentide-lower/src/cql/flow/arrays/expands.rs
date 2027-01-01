//! What an `expand` node does to a flow: each event gives a run of events, and the rows
//! stand in no order.
//!
//! [`lemma_expand_flows`] takes a flow over an unordered input. What one row gives is
//! [`crate::told::expanded`]'s `rows_of`, and the caller says of it which events a row of
//! the input may give (`expands_by`). The result is [`shuffled`]: a stage that keeps the
//! events of one input together ([`spread_by`]) and any order of what it gives. A flow
//! says of its rows that every order which nothing rules out is one they may stand in,
//! and nothing rules out that the events of two inputs that are alike stand between one
//! another.
//!
//! [`lemma_expand_behind`] takes any flow, forgets its order, and gives a flow behind a
//! stage that goes by none (`stages::arrays::in_any_order`) and says the named fields, which
//! is the form `split()`'s meaning has. What `split()` still needs is that its runs are
//! the pieces that `rows::split` states, in those fields (`said_of`).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table, Tuple, is_order, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::expanded::{Opening, lemma_expand_tells, rows_of, spread};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{
    Ground, Names, ground, has_plans, lemma_table_less, lemma_table_of, table_of,
};

#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::{in_any_order, reordered};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::named::{agree_on, on_named};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::super::sort_nodes::{any_order, lemma_forget, shuffled};
#[cfg(verus_keep_ghost)]
use super::super::{
    Shape, alike, all_alike, arranged, behind, event_of, events, fit, flows, in_turn, sits,
};

verus! {

/// Each event gives a run of events that `does` allows, and the runs stand one after
/// another in the order of the events.
pub open spec fn spread_by(does: spec_fn(Ground, Event, Events) -> bool) -> spec_fn(
    Ground,
    Events,
    Events,
) -> bool {
    |g: Ground, before: Events, after: Events|
        exists|runs: Seq<Events>|
            {
                &&& #[trigger] runs.len() == before.len()
                &&& forall|i: int| 0 <= i < before.len() ==> does(g, before[i], #[trigger] runs[i])
                &&& after == runs.flatten()
            }
}

/// What an `expand` node is told, as an environment takes what it leaves open.
pub open spec fn opening_in(w: World, p: means::Plan) -> Opening {
    if let means::Plan::Expand { columns, index, missing, empty, maps, .. } = p {
        Opening {
            columns,
            index,
            missing: taken(w.env, missing),
            empty: taken(w.env, empty),
            maps: taken(w.env, maps),
            most: None,
        }
    } else {
        arbitrary()
    }
}

/// The node is an `expand` of the input, and of each row that fits the input's flow it
/// gives rows that fit the result's, which are a run that `does` allows of its event.
pub open spec fn expands_by(
    w: World,
    p: means::Plan,
    input: formal::Json,
    s: Shape,
    t: Shape,
    does: spec_fn(Ground, Event, Events) -> bool,
) -> bool {
    let g = ground(w);
    p matches means::Plan::Expand { input: q, .. } && {
        &&& says_plan(input, *q)
        &&& forall|r: Tuple, i: int|
            fit(g, s, r.row) && 0 <= i < rows_of(r, opening_in(w, p)).len() ==> fit(
                g,
                t,
                (#[trigger] rows_of(r, opening_in(w, p))[i]).row,
            )
        &&& forall|r: Tuple| #[trigger]
            fit(g, s, r.row) ==> does(
                g,
                event_of(g, s.query, s.cols, r.row),
                events(g, t, rows_of(r, opening_in(w, p))),
            )
    }
}

/// The events of the rows of runs are the runs of the events of their rows, and each row
/// fits where each of each run does.
pub(in crate::cql) proof fn lemma_runs(g: Ground, t: Shape, runs: Seq<Table>)
    requires
        forall|j: int, i: int|
            0 <= j < runs.len() && 0 <= i < runs[j].len() ==> fit(
                g,
                t,
                (#[trigger] runs[j][i]).row,
            ),
    ensures
        events(g, t, runs.flatten()) == runs.map_values(|r: Table| events(g, t, r)).flatten(),
        forall|k: int|
            0 <= k < runs.flatten().len() ==> fit(g, t, (#[trigger] runs.flatten()[k]).row),
    decreases runs.len(),
{
    let of = |r: Table| events(g, t, r);
    if runs.len() == 0 {
        assert(events(g, t, runs.flatten()) =~= runs.map_values(of).flatten());
    } else {
        let rest = runs.drop_first();
        assert forall|j: int, i: int| 0 <= j < rest.len() && 0 <= i < rest[j].len() implies fit(
            g,
            t,
            (#[trigger] rest[j][i]).row,
        ) by {
            assert(rest[j] == runs[j + 1]);
        }
        lemma_runs(g, t, rest);
        assert(runs.map_values(of).drop_first() =~= rest.map_values(of));
        assert(runs.map_values(of).first() == of(runs.first()));
        assert(events(g, t, runs.flatten()) =~= of(runs.first()) + events(g, t, rest.flatten()));
        assert forall|k: int| 0 <= k < runs.flatten().len() implies fit(
            g,
            t,
            (#[trigger] runs.flatten()[k]).row,
        ) by {
            let n = runs.first().len();
            if k < n {
                assert(runs.flatten()[k] == runs[0][k]);
            } else {
                assert(runs.flatten()[k] == rest.flatten()[k - n]);
            }
        }
    }
}

/// An `expand` node over an unordered flow gives the runs of its events, in any order.
pub(in crate::cql) proof fn lemma_expand_flows(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    t: Shape,
    may: spec_fn(Ground, Events) -> bool,
    does: spec_fn(Ground, Event, Events) -> bool,
)
    requires
        flows(input, names, s, may),
        s.by == any_order(),
        t.by == any_order(),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(j, p) && #[trigger] has_plans(w, names) ==> expands_by(
                w,
                p,
                input,
                s,
                t,
                does,
            ),
    ensures
        flows(j, names, t, shuffled(behind(may, spread_by(does)))),
{
    let stage = spread_by(does);
    let less = shuffled(behind(may, stage));
    let last = |g: Ground, rows: Table| sits(g, t, less, rows);
    let first = |g: Ground, rows: Table| sits(g, s, may, rows);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && last(ground(w), rows)) by {
        let g = ground(w);
        assert(expands_by(w, p, input, s, t, does));
        if let means::Plan::Expand { input: q, .. } = p {
            lemma_table_of(w, input, *q, at.part(0), names, first);
            let rows = table(w, *q, at.part(0))->Ok_0;
            lemma_expand_tells(w, p, at, rows);
            let o = opening_in(w, p);
            let runs = rows.map_values(|r: Tuple| rows_of(r, o));
            let out = spread(rows, o);
            assert(out == runs.flatten());
            assert forall|k: int, i: int| 0 <= k < runs.len() && 0 <= i < runs[k].len() implies fit(
                g,
                t,
                (#[trigger] runs[k][i]).row,
            ) by {
                assert(fit(g, s, rows[k].row));
                assert(runs[k] == rows_of(rows[k], o));
            }
            lemma_runs(g, t, runs);
            // The input's rows as they are written are in an order it may stand in.
            let as_is = Seq::new(rows.len(), |k: int| k);
            assert(is_order(as_is, rows.len()));
            assert(in_turn(g, s.by, rows, as_is));
            let before = events(g, s, rows);
            assert(arranged(before, as_is) =~= before);
            assert(may(g, before));
            let made = events(g, t, out);
            let each = runs.map_values(|r: Table| events(g, t, r));
            assert forall|k: int| 0 <= k < before.len() implies does(
                g,
                before[k],
                #[trigger] each[k],
            ) by {
                assert(fit(g, s, rows[k].row));
            }
            assert(each.len() == before.len() && made == each.flatten());
            assert(stage(g, before, made));
            assert(behind(may, stage)(g, made));
            assert forall|order: Seq<int>| #[trigger] in_turn(g, t.by, out, order) implies less(
                g,
                arranged(made, order),
            ) by {
                assert(is_order(order, made.len()));
            }
            let written = Seq::new(out.len(), |k: int| k);
            assert(is_order(written, out.len()));
            assert(in_turn(g, t.by, out, written));
        }
    }
    reveal(table_of);
}

/// A flow of some events is one of more.
proof fn lemma_more(
    j: formal::Json,
    names: Names,
    s: Shape,
    is: spec_fn(Ground, Events) -> bool,
    meant: spec_fn(Ground, Events) -> bool,
)
    requires
        flows(j, names, s, is),
        forall|g: Ground, after: Events| #[trigger] is(g, after) ==> meant(g, after),
    ensures
        flows(j, names, s, meant),
{
    let was = |g: Ground, rows: Table| sits(g, s, is, rows);
    let less = |g: Ground, rows: Table| sits(g, s, meant, rows);
    assert forall|g: Ground, rows: Table| #[trigger] was(g, rows) implies less(g, rows) by {}
    lemma_table_less(j, names, was, less);
}

/// Whether there is a run that `does` allows for each event.
pub open spec fn runs_of(
    does: spec_fn(Ground, Event, Events) -> bool,
    g: Ground,
    before: Events,
    runs: Seq<Events>,
) -> bool {
    &&& runs.len() == before.len()
    &&& forall|i: int| 0 <= i < before.len() ==> does(g, before[i], #[trigger] runs[i])
}

/// Whether what `base` gives of some events has, in the fields that `named` holds of,
/// what their runs have, whichever runs `does` allows.
pub open spec fn said_of(
    does: spec_fn(Ground, Event, Events) -> bool,
    base: spec_fn(Ground, Events, Events) -> bool,
    named: spec_fn(Text) -> bool,
) -> bool {
    forall|g: Ground, before: Events, runs: Seq<Events>| #[trigger]
        runs_of(does, g, before, runs) ==> exists|made: Events| #[trigger]
            base(g, before, made) && agree_on(made, runs.flatten(), named)
}

/// An `expand` node over any flow is behind a stage that goes by no order and says only
/// some fields: `base` is what the stage says of events that stand one run after another,
/// which the runs that `does` allows have to satisfy in the fields that `named` holds of.
pub(in crate::cql) proof fn lemma_expand_behind(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    t: Shape,
    may: spec_fn(Ground, Events) -> bool,
    does: spec_fn(Ground, Event, Events) -> bool,
    base: spec_fn(Ground, Events, Events) -> bool,
    named: spec_fn(Text) -> bool,
)
    requires
        flows(input, names, s, may),
        t.by == any_order(),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(j, p) && #[trigger] has_plans(w, names) ==> expands_by(
                w,
                p,
                input,
                Shape { by: any_order(), ..s },
                t,
                does,
            ),
        said_of(does, base, named),
    ensures
        flows(j, names, t, behind(may, on_named(in_any_order(base), named))),
{
    let loose = Shape { by: any_order(), ..s };
    lemma_forget(input, names, s, may);
    lemma_expand_flows(j, input, names, loose, t, shuffled(may), does);
    lemma_spread_behind(j, names, t, may, does, base, named);
}

/// A flow of the runs of some events, taken and given in any order, is one behind the
/// stage that says what `base` says.
pub(in crate::cql) proof fn lemma_spread_behind(
    j: formal::Json,
    names: Names,
    t: Shape,
    may: spec_fn(Ground, Events) -> bool,
    does: spec_fn(Ground, Event, Events) -> bool,
    base: spec_fn(Ground, Events, Events) -> bool,
    named: spec_fn(Text) -> bool,
)
    requires
        flows(j, names, t, shuffled(behind(shuffled(may), spread_by(does)))),
        said_of(does, base, named),
    ensures
        flows(j, names, t, behind(may, on_named(in_any_order(base), named))),
{
    let is = shuffled(behind(shuffled(may), spread_by(does)));
    let meant = behind(may, on_named(in_any_order(base), named));
    assert forall|g: Ground, after: Events| #[trigger] is(g, after) implies meant(g, after) by {
        let (m, given) = choose|m: Events, given: Seq<int>|
            {
                &&& #[trigger] behind(shuffled(may), spread_by(does))(g, m)
                &&& #[trigger] is_order(given, m.len())
                &&& after == arranged(m, given)
            };
        let (before, flat) = choose|before: Events, flat: Events| #[trigger]
            shuffled(may)(g, before) && #[trigger] spread_by(does)(g, before, flat) && all_alike(
                flat,
                m,
            );
        let (first, taken) = choose|first: Events, taken: Seq<int>|
            {
                &&& #[trigger] may(g, first)
                &&& #[trigger] is_order(taken, first.len())
                &&& before == arranged(first, taken)
            };
        let runs = choose|runs: Seq<Events>|
            {
                &&& #[trigger] runs.len() == before.len()
                &&& forall|i: int| 0 <= i < before.len() ==> does(g, before[i], #[trigger] runs[i])
                &&& flat == runs.flatten()
            };
        assert(runs_of(does, g, before, runs));
        let made = choose|made: Events| #[trigger]
            base(g, before, made) && agree_on(made, runs.flatten(), named);
        assert(reordered(first, taken) =~= before);
        assert(is_order(given, made.len()));
        let given_made = reordered(made, given);
        assert(in_any_order(base)(g, first, given_made));
        let said = reordered(flat, given);
        assert(agree_on(given_made, said, named)) by {
            assert forall|i: int, name: Text|
                0 <= i < given_made.len() && name.len() > 0 && #[trigger] named(name) implies (
            #[trigger] given_made[i])(name) == said[i](name) by {
                assert(0 <= given[i] < made.len());
                assert(made[given[i]](name) == flat[given[i]](name));
            }
        }
        assert(on_named(in_any_order(base), named)(g, first, said));
        assert(all_alike(said, after)) by {
            assert forall|i: int| 0 <= i < said.len() implies alike(
                #[trigger] said[i],
                after[i],
            ) by {
                assert(0 <= given[i] < flat.len());
                assert(alike(flat[given[i]], m[given[i]]));
            }
        }
    }
    lemma_more(j, names, t, is, meant);
}

} // verus!
