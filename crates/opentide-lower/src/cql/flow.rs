//! The rows of a plan as the events that a stage of CQL reads, and what each kind of
//! node does to them.
//!
//! A flow is a plan, what the pipeline has made of its columns, and what its events
//! stand in the order of. [`flows`] says that the plan always gives a table, that its
//! rows are events that the stages so far may give, and that they are so in every
//! order that nothing rules out: a table has none of its own. The lemmas take a flow
//! over a node, with the stage's meaning as a relation of the events before and after.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table, Tuple, is_order, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, KeepTies, PastKeep, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::first_in;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_table_of, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{
    directions, is_sorted, lemma_keep_sorted_on, lemma_map_on, set_on, stands, within,
};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, tells};

#[cfg(verus_keep_ghost)]
use super::held::laid_out;
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, Layout, field};
#[cfg(verus_keep_ghost)]
use super::stages::{Event, Events};

verus! {

// ---- Rows as events
/// What is asked of a row that no list function looks into: as `held::asked_of`.
pub open spec fn asked(g: Ground, query: Text, cols: Layout, row: Record) -> Asked {
    Asked {
        env: g.env,
        own: g.own,
        query,
        now: g.run.now,
        start: g.run.start,
        end: g.run.end,
        row,
        cols,
        held: Map::empty(),
    }
}

/// The event that a row is. Under the empty name, which no field has, it holds the
/// whole row: a condition may be a box that is asked of all of it.
pub open spec fn event_of(g: Ground, query: Text, cols: Layout, row: Record) -> Event {
    |name: Text|
        if name.len() == 0 {
            Value::Map(row)
        } else {
            field(asked(g, query, cols, row), name)
        }
}

/// Whether two events have the same in every field.
pub open spec fn alike(a: Event, b: Event) -> bool {
    forall|name: Text| name.len() > 0 ==> #[trigger] a(name) == #[trigger] b(name)
}

/// The same of some events, one by one.
pub open spec fn all_alike(a: Events, b: Events) -> bool {
    a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> alike(#[trigger] a[i], #[trigger] b[i])
}

/// Whether a value is one that a field or an array of LogScale's may be: "a field
/// holds one string", and "an array is several fields" (profile, "lists").
pub open spec fn flat(v: Value) -> bool {
    !(v is Map) && (v matches Value::List(items) ==> forall|i: int|
        0 <= i < items.len() ==> !(#[trigger] items[i] is Map) && !(items[i] is List))
}

/// Whether a column is the module's own: one `$` begins it.
pub open spec fn its_own(name: Text) -> bool {
    name.len() > 0 && name[0] == '$' && !(name.len() > 1 && name[1] == '$')
}

/// What holds of each row of a flow: its columns hold what the layout says, and no
/// field holds a map, which would hide another field behind a dot in its name.
pub open spec fn sound(g: Ground, query: Text, cols: Layout, row: Record) -> bool {
    &&& laid_out(asked(g, query, cols, row))
    &&& forall|i: int| 0 <= i < row.len() ==> its_own((#[trigger] row[i]).0) || flat(row[i].1)
}

// ---- Flows
/// What a stage may make of some events, in a run.
pub type Stage = spec_fn(Ground, Events, Events) -> bool;

/// What the stages so far may have given, in a run.
pub type May = spec_fn(Ground, Events) -> bool;

/// Whether one event may stand before another, in a run.
pub type By = spec_fn(Ground, Event, Event) -> bool;

/// A flow, but for its plan.
pub ghost struct Shape {
    /// The text of the query.
    pub query: Text,
    /// What the pipeline has made of the columns.
    pub cols: Layout,
    /// What the events stand in the order of.
    pub by: By,
}

/// The events of a table, in the order it is written in, which says nothing.
pub open spec fn events(g: Ground, s: Shape, rows: Table) -> Events {
    rows.map_values(|t: Tuple| event_of(g, s.query, s.cols, t.row))
}

/// Some events in an order.
pub open spec fn arranged(of: Events, order: Seq<int>) -> Events {
    order.map_values(|i: int| of[i])
}

/// Whether an order puts no event behind one that has to stand after it.
pub open spec fn in_turn(g: Ground, by: By, of: Events, order: Seq<int>) -> bool {
    &&& is_order(order, of.len())
    &&& forall|i: int, j: int|
        0 <= i < j < order.len() ==> by(g, of[#[trigger] order[i]], of[#[trigger] order[j]])
}

/// Whether the rows of a table are events that the stages so far may give, in every
/// order they may stand in, of which there is one.
pub open spec fn sits(g: Ground, s: Shape, may: May, rows: Table) -> bool {
    &&& forall|i: int| 0 <= i < rows.len() ==> sound(g, s.query, s.cols, (#[trigger] rows[i]).row)
    &&& exists|order: Seq<int>| #[trigger] in_turn(g, s.by, events(g, s, rows), order)
    &&& forall|order: Seq<int>| #[trigger]
        in_turn(g, s.by, events(g, s, rows), order) ==> may(g, arranged(events(g, s, rows), order))
}

/// Whether a plan of a draft is a flow of this shape: it gives a table in every run,
/// and one that `sits`.
pub open spec fn flows(j: formal::Json, names: Names, s: Shape, may: May) -> bool {
    table_of(j, names, |g: Ground, rows: Table| sits(g, s, may, rows))
}

/// What there may be behind one more stage. The stage says what each field holds, and
/// not how the module writes the row.
pub open spec fn behind(may: May, stage: Stage) -> May {
    |g: Ground, after: Events|
        exists|before: Events, made: Events| #[trigger]
            may(g, before) && #[trigger] stage(g, before, made) && all_alike(made, after)
}

// ---- Orders
/// The first `n` of the events in an order: `rows::first_of`, with the order apart.
pub open spec fn firsts(by: By, n: nat) -> Stage {
    |g: Ground, before: Events, after: Events|
        super::stages::rows::first_of(before, |a: Event, b: Event| by(g, a, b), n, after)
}

/// Each event as `does` changes it.
pub open spec fn each_by(does: spec_fn(Ground, Event, Event) -> bool) -> Stage {
    |g: Ground, before: Events, after: Events|
        super::stages::rows::each(before, |x: Event, y: Event| does(g, x, y), after)
}

/// An order has each number once, so it has each number.
proof fn lemma_order_has(order: Seq<int>, n: nat, x: int)
    requires
        is_order(order, n),
        0 <= x < n,
    ensures
        exists|i: int| 0 <= i < n && #[trigger] order[i] == x,
{
    let all = vstd::set_lib::set_int_range(0, n as int);
    vstd::set_lib::lemma_int_range(0, n as int);
    assert(order.no_duplicates());
    order.unique_seq_to_set();
    assert(order.to_set().subset_of(all)) by {
        assert forall|v: int| order.to_set().contains(v) implies all.contains(v) by {
            let i = choose|i: int| 0 <= i < order.len() && order[i] == v;
            assert(0 <= order[i] < n);
        }
    }
    vstd::set_lib::lemma_subset_equality(order.to_set(), all);
    assert(order.to_set().contains(x));
}

/// Where each number stands in an order.
pub open spec fn place_in(order: Seq<int>, x: int) -> int {
    choose|i: int| 0 <= i < order.len() && #[trigger] order[i] == x
}

proof fn lemma_place_in(order: Seq<int>, n: nat, x: int)
    requires
        is_order(order, n),
        0 <= x < n,
    ensures
        0 <= place_in(order, x) < n,
        order[place_in(order, x)] == x,
{
    lemma_order_has(order, n, x);
}

/// One order seen from another: the places in `of` of what `order` puts in turn.
pub open spec fn seen_from(of: Seq<int>, order: Seq<int>) -> Seq<int> {
    order.map_values(|x: int| place_in(of, x))
}

proof fn lemma_seen_from(of: Seq<int>, order: Seq<int>, n: nat)
    requires
        is_order(of, n),
        is_order(order, n),
    ensures
        is_order(seen_from(of, order), n),
        forall|i: int| 0 <= i < n ==> of[#[trigger] seen_from(of, order)[i]] == order[i],
{
    let seen = seen_from(of, order);
    assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] seen[i] < n && of[seen[i]]
        == order[i] by {
        lemma_place_in(of, n, order[i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < n implies #[trigger] seen[i]
        != #[trigger] seen[j] by {
        assert(of[seen[i]] == order[i] && of[seen[j]] == order[j]);
        assert(order[i] != order[j]);
    }
}

/// The first of an order, moved among themselves, and the rest as it is.
pub open spec fn moved(found: Seq<int>, first: Seq<int>) -> Seq<int> {
    Seq::new(
        found.len(),
        |i: int|
            if i < first.len() {
                found[first[i]]
            } else {
                found[i]
            },
    )
}

proof fn lemma_moved(found: Seq<int>, first: Seq<int>, n: nat, m: nat)
    requires
        is_order(found, n),
        is_order(first, m),
        m <= n,
    ensures
        is_order(moved(found, first), n),
{
    let all = moved(found, first);
    assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] all[i] < n by {
        if i < m {
            assert(0 <= first[i] < m);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < n implies #[trigger] all[i] != #[trigger] all[j] by {
        let a = if i < m {
            first[i]
        } else {
            i
        };
        let b = if j < m {
            first[j]
        } else {
            j
        };
        if i < m {
            assert(0 <= first[i] < m);
        }
        if j < m {
            assert(0 <= first[j] < m);
            assert(first[i] != first[j]);
        }
        assert(a != b);
        assert(found[a] != found[b]) by {
            if a < b {
                assert(found[a] != found[b]);
            } else {
                assert(found[b] != found[a]);
            }
        }
    }
}

// ---- What each node does
/// The first rows in an order, as a table of a flow.
proof fn lemma_first_sits(
    g: Ground,
    s: Shape,
    by: By,
    may: May,
    rows: Table,
    found: Seq<int>,
    n: nat,
)
    requires
        sits(g, s, may, rows),
        in_turn(g, by, events(g, s, rows), found),
    ensures
        sits(
            g,
            Shape { by, ..s },
            behind(may, firsts(by, n)),
            first_in(rows, found, n),
        ),
{
    let stage = firsts(by, n);
    let t = Shape { by, ..s };
    let out = first_in(rows, found, n);
    let m = out.len();
    let len = rows.len();
    let (all, few) = (events(g, s, rows), events(g, t, out));
    assert forall|i: int| 0 <= i < m implies sound(
        g,
        t.query,
        t.cols,
        (#[trigger] out[i]).row,
    ) by {
        assert(out[i] == rows[found[i]]);
    }
    assert forall|i: int| 0 <= i < m implies #[trigger] few[i] == all[found[i]] by {}
    let same = Seq::new(m, |i: int| i);
    assert(in_turn(g, by, few, same)) by {
        assert forall|i: int, j: int| 0 <= i < j < m implies by(
            g,
            few[#[trigger] same[i]],
            few[#[trigger] same[j]],
        ) by {
            assert(by(g, all[found[i]], all[found[j]]));
        }
    }
    let was = choose|order: Seq<int>| #[trigger] in_turn(g, s.by, all, order);
    let before = arranged(all, was);
    assert(may(g, before));
    assert forall|order: Seq<int>| #[trigger] in_turn(g, by, few, order) implies behind(may, stage)(
        g,
        arranged(few, order),
    ) by {
        let after = arranged(few, order);
        let turned = moved(found, order);
        lemma_moved(found, order, len, m);
        let seen = seen_from(was, turned);
        lemma_seen_from(was, turned, len);
        let not_after = |a: Event, b: Event| by(g, a, b);
        assert forall|i: int| 0 <= i < len implies before[#[trigger] seen[i]] == all[turned[i]] by {
            assert(was[seen[i]] == turned[i]);
        }
        assert forall|i: int, j: int| 0 <= i < j < seen.len() implies not_after(
            before[#[trigger] seen[i]],
            before[#[trigger] seen[j]],
        ) by {
            if j < m {
                assert(by(g, few[order[i]], few[order[j]]));
                assert(0 <= order[i] < m && 0 <= order[j] < m);
            } else if i < m {
                assert(0 <= order[i] < m);
                assert(by(g, all[found[order[i]]], all[found[j]]));
            } else {
                assert(by(g, all[found[i]], all[found[j]]));
            }
        }
        assert(after =~= Seq::new(
            super::stages::rows::fewer(n, before.len()),
            |i: int| before[seen[i]],
        )) by {
            assert forall|i: int| 0 <= i < m implies #[trigger] after[i] == before[seen[i]] by {
                assert(0 <= order[i] < m);
                assert(after[i] == few[order[i]]);
            }
        }
        assert(is_order(seen, before.len()));
        assert(super::stages::rows::first_of(before, not_after, n, after));
        assert(stage(g, before, after));
        assert(all_alike(after, after));
        assert(may(g, before) && stage(g, before, after) && all_alike(after, after));
        assert(behind(may, stage)(g, after));
    }
    assert(in_turn(g, t.by, events(g, t, out), same));
}

/// A `keep` gives the first events in the order that its keys say, whatever the engine
/// makes of a tie. `by` is that order as the stage says it, and `values` what the keys
/// read of a row.
pub proof fn lemma_keep_flows(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    by: By,
    n: nat,
    values: spec_fn(Ground, Record) -> Seq<Value>,
)
    requires
        flows(input, names, s, may),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(j, p) && #[trigger] has_plans(w, names) ==> keeps_by(
                w,
                p,
                input,
                s,
                by,
                n,
                values,
            ),
    ensures
        flows(
            j,
            names,
            Shape { by, ..s },
            behind(may, firsts(by, n)),
        ),
{
    let stage = firsts(by, n);
    let t = Shape { by, ..s };
    let last = |g: Ground, rows: Table| sits(g, t, behind(may, stage), rows);
    let first = |g: Ground, rows: Table| sits(g, s, may, rows);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && last(ground(w), rows)) by {
        let g = ground(w);
        assert(keeps_by(w, p, input, s, by, n, values));
        if let means::Plan::Keep { input: q, n: count, per, order, ties, past } = p {
            lemma_table_of(w, input, *q, at.part(0), names, first);
            let rows = table(w, *q, at.part(0))->Ok_0;
            let of = |row: Record| values(g, row);
            let good = |row: Record| sound(g, s.query, s.cols, row);
            assert forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k
                    < order->Set_0.len() implies #[trigger] gives(
                w,
                order->Set_0[k].by,
                here,
                of(here.row)[k],
            ) by {}
            assert forall|row: Record| #[trigger] of(row).len() == p->Keep_order->Set_0.len() by {}
            lemma_keep_sorted_on(w, p, at, of, good);
            let ways = directions(w.env, order->Set_0);
            let found = choose|found: Seq<int>| #[trigger]
                is_order(found, rows.len()) && is_sorted(rows, found, ways, of) && table(w, p, at)
                    == Ok::<Table, Stop>(first_in(rows, found, taken(w.env, count)));
            assert(in_turn(g, by, events(g, s, rows), found)) by {
                assert forall|i: int, k: int| 0 <= i < k < found.len() implies by(
                    g,
                    events(g, s, rows)[#[trigger] found[i]],
                    events(g, s, rows)[#[trigger] found[k]],
                ) by {
                    assert(0 <= found[i] < rows.len() && 0 <= found[k] < rows.len());
                    let (a, b) = (rows[found[i]].row, rows[found[k]].row);
                    assert(good(a) && good(b));
                }
            }
            lemma_first_sits(g, s, by, may, rows, found, n);
        }
    }
    reveal(table_of);
}

/// Whether a plan is a `keep` over `input` whose keys read `values` of a sound row,
/// and put the rows in the order `by`.
pub open spec fn keeps_by(
    w: World,
    p: means::Plan,
    input: formal::Json,
    s: Shape,
    by: By,
    n: nat,
    values: spec_fn(Ground, Record) -> Seq<Value>,
) -> bool {
    let g = ground(w);
    p matches means::Plan::Keep { input: q, n: count, per, order, ties, past } && {
        &&& says_plan(input, *q)
        &&& taken(w.env, count) == n
        &&& per.terms.len() == 0
        &&& ties == means::Choice::Set(KeepTies::Pick)
        &&& past == means::Choice::Set(PastKeep::Cut)
        &&& order matches means::Choice::Set(keys) && {
            &&& forall|row: Record| (#[trigger] values(g, row)).len() == keys.len()
            &&& forall|here: Scope, k: int|
                sound(g, s.query, s.cols, here.row) && 0 <= k < keys.len() ==> #[trigger] gives(
                    w,
                    keys[k].by,
                    here,
                    values(g, here.row)[k],
                )
            &&& forall|a: Record, b: Record| #[trigger]
                sound(g, s.query, s.cols, a) && #[trigger] sound(g, s.query, s.cols, b) && !(stands(
                    directions(w.env, keys),
                    as_keys(values(g, a)),
                    as_keys(values(g, b)),
                    keys.len(),
                ) is After) ==> by(
                    g,
                    event_of(g, s.query, s.cols, a),
                    event_of(g, s.query, s.cols, b),
                )
        }
    }
}

/// A `map` changes each event as the stage says, and no order: `does` is what the
/// stage may make of one event.
pub proof fn lemma_map_flows(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    t: Shape,
    may: May,
    does: spec_fn(Ground, Event, Event) -> bool,
    values: spec_fn(Ground, Record) -> Seq<Value>,
)
    requires
        flows(input, names, s, may),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(j, p) && #[trigger] has_plans(w, names) ==> maps_by(
                w,
                p,
                input,
                s,
                t,
                does,
                values,
            ),
    ensures
        flows(
            j,
            names,
            t,
            behind(may, each_by(does)),
        ),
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
        assert(maps_by(w, p, input, s, t, does, values));
        if let means::Plan::Map { input: q, set, keep, drop } = p {
            lemma_table_of(w, input, *q, at.part(0), names, first);
            let rows = table(w, *q, at.part(0))->Ok_0;
            let of = |row: Record| values(g, row);
            let good = |row: Record| sound(g, s.query, s.cols, row);
            assert forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < set.len() implies #[trigger] gives(
                w,
                set[k].1,
                here,
                of(here.row)[k],
            ) by {}
            lemma_map_on(w, p, at, of, good);
            let to = |row: Record| set_on(row, set, keep, drop, values(g, row));
            let out = rows.map_values(|x: Tuple| Tuple { row: to(x.row), ..x });
            assert(table(w, p, at)->Ok_0 =~= out);
            let (old, new) = (events(g, s, rows), events(g, t, out));
            assert forall|i: int| 0 <= i < rows.len() implies {
                &&& sound(g, t.query, t.cols, (#[trigger] out[i]).row)
                &&& does(g, old[i], new[i])
            } by {
                assert(good(rows[i].row));
            }
            assert forall|i: int, k: int|
                0 <= i < rows.len() && 0 <= k < rows.len() implies #[trigger] (t.by)(g, new[i], new[k])
                == (s.by)(g, old[i], old[k]) by {
                assert(good(rows[i].row) && good(rows[k].row));
            }
            assert forall|order: Seq<int>| #[trigger] in_turn(g, t.by, new, order) implies in_turn(
                g,
                s.by,
                old,
                order,
            ) && behind(may, stage)(g, arranged(new, order)) by {
                assert forall|i: int, k: int| 0 <= i < k < order.len() implies (s.by)(
                    g,
                    old[#[trigger] order[i]],
                    old[#[trigger] order[k]],
                ) by {
                    assert(0 <= order[i] < rows.len() && 0 <= order[k] < rows.len());
                    assert((t.by)(g, new[order[i]], new[order[k]]));
                }
                let (before, after) = (arranged(old, order), arranged(new, order));
                assert(in_turn(g, s.by, events(g, s, rows), order));
                assert(may(g, before));
                assert forall|i: int| 0 <= i < before.len() implies does(
                    g,
                    before[i],
                    #[trigger] after[i],
                ) by {
                    assert(0 <= order[i] < rows.len());
                    assert(does(g, old[order[i]], new[order[i]]));
                }
                assert(stage(g, before, after));
                assert(all_alike(after, after));
            }
            let was = choose|order: Seq<int>| #[trigger] in_turn(g, s.by, old, order);
            assert(in_turn(g, t.by, new, was)) by {
                assert forall|i: int, k: int| 0 <= i < k < was.len() implies (t.by)(
                    g,
                    new[#[trigger] was[i]],
                    new[#[trigger] was[k]],
                ) by {
                    assert(0 <= was[i] < rows.len() && 0 <= was[k] < rows.len());
                }
            }
        }
    }
    reveal(table_of);
}

/// Whether a plan is a `map` over `input` whose terms have `values` on a sound row, and
/// make of it what the stage does; and whether the events stand to each other as they
/// did.
pub open spec fn maps_by(
    w: World,
    p: means::Plan,
    input: formal::Json,
    s: Shape,
    t: Shape,
    does: spec_fn(Ground, Event, Event) -> bool,
    values: spec_fn(Ground, Record) -> Seq<Value>,
) -> bool {
    let g = ground(w);
    p matches means::Plan::Map { input: q, set, keep, drop } && {
        let to = |row: Record| set_on(row, set, keep, drop, values(g, row));
        &&& says_plan(input, *q)
        &&& forall|here: Scope, k: int|
            sound(g, s.query, s.cols, here.row) && 0 <= k < set.len() ==> #[trigger] gives(
                w,
                set[k].1,
                here,
                values(g, here.row)[k],
            )
        &&& forall|row: Record| #[trigger]
            sound(g, s.query, s.cols, row) ==> {
                &&& sound(g, t.query, t.cols, to(row))
                &&& does(
                    g,
                    event_of(g, s.query, s.cols, row),
                    event_of(g, t.query, t.cols, to(row)),
                )
            }
        &&& forall|a: Record, b: Record| #[trigger]
            sound(g, s.query, s.cols, a) && #[trigger] sound(g, s.query, s.cols, b) ==> (t.by)(
                g,
                event_of(g, t.query, t.cols, to(a)),
                event_of(g, t.query, t.cols, to(b)),
            ) == (s.by)(g, event_of(g, s.query, s.cols, a), event_of(g, s.query, s.cols, b))
    }
}

} // verus!
