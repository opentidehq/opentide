//! An `expand` node with a `map` behind it: what each event of the input gives is what
//! the `map` makes of the rows that the `expand` gives of its row.
//!
//! [`lemma_expand_flows`](super::expands::lemma_expand_flows) speaks of an `expand`
//! alone. The nodes that make `split()`'s rows hold the place and the element in columns
//! of the module's own, which no event shows, so the `map` that puts them in their fields
//! has to be taken with it. [`lemma_mapped_behind`] is the same as
//! [`lemma_expand_behind`](super::expands::lemma_expand_behind) for the two.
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
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::expanded::{lemma_expand_tells, rows_of, spread};
#[cfg(verus_keep_ghost)]
use crate::told::gives;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_table_of, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_map_on, set_on, within};

#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::in_any_order;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::named::on_named;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::super::sort_nodes::{any_order, lemma_forget, shuffled};
#[cfg(verus_keep_ghost)]
use super::super::{Shape, arranged, behind, event_of, events, fit, flows, in_turn, sits};
#[cfg(verus_keep_ghost)]
use super::expands::{lemma_runs, lemma_spread_behind, opening_in, said_of, spread_by};

verus! {

/// The rows that the `map` makes of the rows that the `expand` gives of one row.
pub open spec fn made_of(
    w: World,
    p: means::Plan,
    values: spec_fn(Record) -> Seq<Value>,
) -> spec_fn(Tuple) -> Table {
    |r: Tuple|
        if let means::Plan::Map { input: e, set, keep, drop } = p {
            rows_of(r, opening_in(w, *e)).map_values(
                |x: Tuple| Tuple { row: set_on(x.row, set, keep, drop, values(x.row)), ..x },
            )
        } else {
            Seq::empty()
        }
}

/// Whether a row is one that the `expand` gives of a row that fits.
pub open spec fn given_by(w: World, p: means::Plan, s: Shape, row: Record) -> bool {
    p matches means::Plan::Map { input: e, .. } && exists|r: Tuple, i: int|
        fit(ground(w), s, r.row) && 0 <= i < rows_of(r, opening_in(w, *e)).len() && row == (
        #[trigger] rows_of(r, opening_in(w, *e))[i]).row
}

/// The plan is a `map` of an `expand` of the input, whose terms have `values` on the rows
/// of the `expand`, and of each row that fits the input's flow it gives rows that fit the
/// result's, which are a run that `does` allows of its event.
pub open spec fn expands_mapped(
    w: World,
    p: means::Plan,
    input: formal::Json,
    s: Shape,
    t: Shape,
    does: spec_fn(Ground, Event, Events) -> bool,
    values: spec_fn(Record) -> Seq<Value>,
) -> bool {
    let g = ground(w);
    p matches means::Plan::Map { input: e, set, .. } && *e matches means::Plan::Expand {
        input: q,
        ..
    } && {
        &&& says_plan(input, *q)
        &&& forall|here: Scope, k: int|
            given_by(w, p, s, here.row) && 0 <= k < set.len() ==> #[trigger] gives(
                w,
                set[k].1,
                here,
                values(here.row)[k],
            )
        &&& forall|r: Tuple, i: int|
            fit(g, s, r.row) && 0 <= i < made_of(w, p, values)(r).len() ==> fit(
                g,
                t,
                (#[trigger] made_of(w, p, values)(r)[i]).row,
            )
        &&& forall|r: Tuple| #[trigger]
            fit(g, s, r.row) ==> does(
                g,
                event_of(g, s.query, s.cols, r.row),
                events(g, t, made_of(w, p, values)(r)),
            )
    }
}

/// A `map` row by row of runs that stand one after another is the runs of the `map`.
proof fn lemma_map_runs(runs: Seq<Table>, to: spec_fn(Tuple) -> Tuple)
    ensures
        runs.flatten().map_values(to) == runs.map_values(|r: Table| r.map_values(to)).flatten(),
    decreases runs.len(),
{
    let each = |r: Table| r.map_values(to);
    if runs.len() == 0 {
        assert(runs.flatten().map_values(to) =~= runs.map_values(each).flatten());
    } else {
        let rest = runs.drop_first();
        lemma_map_runs(rest, to);
        assert(runs.map_values(each).drop_first() =~= rest.map_values(each));
        assert(runs.map_values(each).first() == each(runs.first()));
        assert(runs.flatten() == runs.first() + rest.flatten());
        assert(runs.flatten().map_values(to) =~= each(runs.first()) + rest.flatten().map_values(
            to,
        ));
    }
}

/// The two nodes over an unordered flow give the runs of its events, in any order.
proof fn lemma_mapped_flows(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    t: Shape,
    may: spec_fn(Ground, Events) -> bool,
    does: spec_fn(Ground, Event, Events) -> bool,
    values: spec_fn(World, Record) -> Seq<Value>,
)
    requires
        flows(input, names, s, may),
        s.by == any_order(),
        t.by == any_order(),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(j, p) && #[trigger] has_plans(w, names) ==> expands_mapped(
                w,
                p,
                input,
                s,
                t,
                does,
                |row: Record| values(w, row),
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
        let of = |row: Record| values(w, row);
        assert(expands_mapped(w, p, input, s, t, does, of));
        if let means::Plan::Map { input: e, set, keep, drop } = p {
            if let means::Plan::Expand { input: q, .. } = *e {
                let below = at.part(0);
                lemma_table_of(w, input, *q, below.part(0), names, first);
                let rows = table(w, *q, below.part(0))->Ok_0;
                lemma_expand_tells(w, *e, below, rows);
                let o = opening_in(w, *e);
                let wide = spread(rows, o);
                assert(table(w, *e, below) is Ok && table(w, *e, below)->Ok_0 == wide);
                let good = |row: Record| given_by(w, p, s, row);
                let given = rows.map_values(|r: Tuple| rows_of(r, o));
                assert(wide == given.flatten());
                assert forall|k: int| 0 <= k < wide.len() implies good(#[trigger] wide[k].row) by {
                    lemma_of_runs(given, k);
                    let (a, b) = choose|a: int, b: int|
                        0 <= a < given.len() && 0 <= b < given[a].len() && wide[k]
                            == #[trigger] given[a][b];
                    assert(fit(g, s, rows[a].row));
                    assert(rows_of(rows[a], o)[b] == wide[k]);
                }
                assert forall|here: Scope, k: int|
                    within(here, at) && good(here.row) && 0 <= k
                        < set.len() implies #[trigger] gives(
                    w,
                    set[k].1,
                    here,
                    of(here.row)[k],
                ) by {}
                lemma_map_on(w, p, at, of, good);
                let to = |x: Tuple| Tuple { row: set_on(x.row, set, keep, drop, of(x.row)), ..x };
                let out = wide.map_values(to);
                assert(table(w, p, at)->Ok_0 =~= out);
                let runs = rows.map_values(made_of(w, p, of));
                assert(runs =~= given.map_values(|r: Table| r.map_values(to))) by {
                    assert forall|k: int| 0 <= k < rows.len() implies #[trigger] runs[k]
                        =~= given[k].map_values(to) by {}
                }
                lemma_map_runs(given, to);
                assert(out == runs.flatten());
                assert forall|k: int, i: int|
                    0 <= k < runs.len() && 0 <= i < runs[k].len() implies fit(
                    g,
                    t,
                    (#[trigger] runs[k][i]).row,
                ) by {
                    assert(fit(g, s, rows[k].row));
                    assert(runs[k] == made_of(w, p, of)(rows[k]));
                }
                lemma_runs(g, t, runs);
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
    }
    reveal(table_of);
}

/// Each row of runs that stand one after another is a row of one of them.
proof fn lemma_of_runs(runs: Seq<Table>, k: int)
    requires
        0 <= k < runs.flatten().len(),
    ensures
        exists|a: int, b: int|
            0 <= a < runs.len() && 0 <= b < runs[a].len() && runs.flatten()[k]
                == #[trigger] runs[a][b],
    decreases runs.len(),
{
    let rest = runs.drop_first();
    assert(runs.flatten() == runs.first() + rest.flatten());
    let n = runs.first().len();
    if k < n {
        assert(runs.flatten()[k] == runs[0][k]);
    } else {
        lemma_of_runs(rest, k - n);
        let (a, b) = choose|a: int, b: int|
            0 <= a < rest.len() && 0 <= b < rest[a].len() && rest.flatten()[k - n]
                == #[trigger] rest[a][b];
        assert(runs.flatten()[k] == runs[a + 1][b]);
    }
}

/// An `expand` with a `map` behind it, over any flow, is behind a stage that goes by no
/// order and says only some fields.
pub(in crate::cql) proof fn lemma_mapped_behind(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    t: Shape,
    may: spec_fn(Ground, Events) -> bool,
    does: spec_fn(Ground, Event, Events) -> bool,
    values: spec_fn(World, Record) -> Seq<Value>,
    base: spec_fn(Ground, Events, Events) -> bool,
    named: spec_fn(Text) -> bool,
)
    requires
        flows(input, names, s, may),
        t.by == any_order(),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(j, p) && #[trigger] has_plans(w, names) ==> expands_mapped(
                w,
                p,
                input,
                Shape { by: any_order(), ..s },
                t,
                does,
                |row: Record| values(w, row),
            ),
        said_of(does, base, named),
    ensures
        flows(j, names, t, behind(may, on_named(in_any_order(base), named))),
{
    let loose = Shape { by: any_order(), ..s };
    lemma_forget(input, names, s, may);
    lemma_mapped_flows(j, input, names, loose, t, shuffled(may), does, values);
    lemma_spread_behind(j, names, t, may, does, base, named);
}

} // verus!
