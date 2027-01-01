//! **Lineage** (specs/mir.md, "Three readings"): what the rows of a plan
//! depend on. Two runs whose sources give the same in the columns that are
//! asked of them give the same rows, in the columns that were asked for.

use vstd::prelude::*;

use crate::demand::Columns;
#[cfg(verus_keep_ghost)]
use crate::demand::*;
use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::function::call;
#[cfg(verus_keep_ghost)]
use crate::joins_near::right_goes_on;
#[cfg(verus_keep_ghost)]
use crate::kept_columns::staying_names;
use crate::meaning::World;
#[cfg(verus_keep_ghost)]
use crate::meaning::*;
use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::nodes;
#[cfg(verus_keep_ghost)]
use crate::nodes_near::{set_names, untagged};
#[cfg(verus_keep_ghost)]
use crate::owned::{names_of_aggs, own_asks, own_on_side};
use crate::part::{Part, Parts, Way};
#[cfg(verus_keep_ghost)]
use crate::part::{part_at, parts, set_terms};
use crate::value::*;
use crate::words::*;

verus! {

/// Two worlds that differ only in the events their runs see.
pub open spec fn differ_in_events(w: World, v: World) -> bool {
    v == World { run: Run { events: v.run.events, ..w.run }, ..w }
}

/// Tables of the same rows, in some columns, with the same events behind them.
pub open spec fn tables_near(a: Table, b: Table, columns: Columns) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int|
        0 <= i < a.len() ==> near((#[trigger] a[i]).row, b[i].row, columns) && a[i].behind
            == b[i].behind
}

/// The same, or stopped alike.
pub open spec fn fates_near(a: Fate<Table>, b: Fate<Table>, columns: Columns) -> bool {
    match (a, b) {
        (Ok(a), Ok(b)) => tables_near(a, b, columns),
        (Err(a), Err(b)) => a == b,
        _ => false,
    }
}

/// What a plan node asks of its part with a number, when it is asked for some
/// columns: those of them that come from there, and what its own terms read. A
/// node that is not told apart here asks for the whole row.
pub open spec fn need(of: Part, i: int, columns: Columns) -> Columns {
    match of {
        Part::Term(Term::Scalar(_, name, _)) => stems(name),
        Part::Plan(p) => plan_need(p, i, columns),
        _ => Columns::all(),
    }
}

/// The same for a plan.
pub open spec fn plan_need(p: Plan, i: int, columns: Columns) -> Columns {
    match p {
        Plan::Union { inputs, tag } if i < inputs.len() => untagged(tag, columns),
        Plan::Join { kind, on, condition, .. } if i == 0 => columns.and(
            own_on_side(on, condition, true),
        ),
        Plan::Join { kind, on, condition, names, .. } if i == 1 => right_goes_on(
            kind,
            names,
            columns,
        ).and(own_on_side(on, condition, false)),
        // Its columns are the row's, but where that has them too.
        Plan::Apply { .. } if i == 1 => columns,
        Plan::Apply { .. } if i == 0 => columns.and(own_asks(p)),
        Plan::Filter { .. } if i == 0 => columns.and(own_asks(p)),
        Plan::Keep { .. } if i == 0 => columns.and(own_asks(p)),
        Plan::Map { set, keep, drop, .. } if i == 0 => columns.but(set_names(set)).among(
            staying_names(keep, drop),
        ).and(own_asks(p)),
        Plan::Hop { start, end, .. } if i == 0 => columns.but(iset![start, end]).and(own_asks(p)),
        // All it gives is made of what its terms read.
        Plan::Group { .. } if i == 0 => own_asks(p),
        Plan::Window { aggs, .. } if i == 0 => columns.but(names_of_aggs(aggs)).and(own_asks(p)),
        Plan::Write { .. } if i == 0 => columns,
        _ => Columns::all(),
    }
}

/// What is asked of the part a way leads to.
pub open spec fn asked(of: Part, columns: Columns, way: Way) -> Columns
    decreases way.len(),
{
    if way.len() == 0 || way[0] >= parts(of).len() {
        columns
    } else {
        asked(parts(of)[way[0] as int].0, need(of, way[0] as int, columns), way.skip(1))
    }
}

/// Whether sources of these names give the same in some columns.
pub open spec fn sources_near(w: World, v: World, names: Seq<Text>, columns: Columns) -> bool {
    forall|clock: Clock, from: Value, to: Value, edges: Edges|
        tables_near(
            #[trigger] nodes::source(w.run.events, names, clock, from, to, edges),
            nodes::source(v.run.events, names, clock, from, to, edges),
            columns,
        )
}

/// Whether every source below a part, through any `ref`, gives the same in the
/// columns that are asked of it.
pub open spec fn agree(w: World, v: World, of: Part, columns: Columns) -> bool
    decreases w.left,
{
    forall|way: Way| #[trigger]
        part_at(of, way) is Some ==> match part_at(of, way)->0 {
            Part::Plan(Plan::Source { names, .. }) => sources_near(
                w,
                v,
                names,
                asked(of, columns, way),
            ),
            Part::Plan(Plan::Alerts { rule, .. }) => sources_near(
                w,
                v,
                seq!["alerts:"@ + rule],
                asked(of, columns, way),
            ),
            Part::Plan(Plan::Ref { plan }) => w.left > 0 && w.module.plans.contains_key(plan)
                ==> agree(
                w.deeper(),
                v.deeper(),
                Part::Plan(w.module.plans[plan]),
                asked(of, columns, way),
            ),
            _ => true,
        }
}

/// What agrees does part by part.
pub proof fn lemma_agree(w: World, v: World, of: Part, columns: Columns, i: int)
    requires
        agree(w, v, of, columns),
        0 <= i < parts(of).len(),
    ensures
        agree(w, v, parts(of)[i].0, need(of, i, columns)),
{
    hide(sources_near);
    let next = parts(of)[i].0;
    assert forall|way: Way| #[trigger] part_at(next, way) is Some implies match part_at(
        next,
        way,
    )->0 {
        Part::Plan(Plan::Source { names, .. }) => sources_near(
            w,
            v,
            names,
            asked(next, need(of, i, columns), way),
        ),
        Part::Plan(Plan::Alerts { rule, .. }) => sources_near(
            w,
            v,
            seq!["alerts:"@ + rule],
            asked(next, need(of, i, columns), way),
        ),
        Part::Plan(Plan::Ref { plan }) => w.left > 0 && w.module.plans.contains_key(plan) ==> agree(
            w.deeper(),
            v.deeper(),
            Part::Plan(w.module.plans[plan]),
            asked(next, need(of, i, columns), way),
        ),
        _ => true,
    } by {
        let longer = seq![i as nat] + way;
        assert(longer.skip(1) =~= way);
        assert(part_at(of, longer) == part_at(next, way));
        assert(asked(of, columns, longer) == asked(next, need(of, i, columns), way));
    }
}

/// A world agrees with itself.
pub proof fn lemma_agree_self(w: World, of: Part, columns: Columns)
    ensures
        agree(w, w, of, columns),
    decreases w.left,
{
    hide(sources_near);
    assert forall|names: Seq<Text>, columns: Columns| #[trigger]
        sources_near(w, w, names, columns) by {
        reveal(sources_near);
    }
    assert forall|way: Way| #[trigger] part_at(of, way) is Some implies match part_at(of, way)->0 {
        Part::Plan(Plan::Source { names, .. }) => sources_near(
            w,
            w,
            names,
            asked(of, columns, way),
        ),
        Part::Plan(Plan::Alerts { rule, .. }) => sources_near(
            w,
            w,
            seq!["alerts:"@ + rule],
            asked(of, columns, way),
        ),
        Part::Plan(Plan::Ref { plan }) => w.left > 0 && w.module.plans.contains_key(plan) ==> agree(
            w.deeper(),
            w.deeper(),
            Part::Plan(w.module.plans[plan]),
            asked(of, columns, way),
        ),
        _ => true,
    } by {
        if let Part::Plan(Plan::Ref { plan }) = part_at(of, way)->0 {
            if w.left > 0 && w.module.plans.contains_key(plan) {
                lemma_agree_self(
                    w.deeper(),
                    Part::Plan(w.module.plans[plan]),
                    asked(of, columns, way),
                );
            }
        }
    }
}

/// What is asked for of the rows of the sides.
pub type Sides = spec_fn(Text) -> Columns;

/// Two places where a part that asks for no more reads the same.
pub open spec fn scopes_near(a: Scope, b: Scope, columns: Columns, sides: Sides) -> bool {
    &&& near(a.row, b.row, columns)
    &&& a.of.dom() == b.of.dom()
    &&& forall|side: Text| #[trigger]
        a.of.contains_key(side) ==> near(a.of[side], b.of[side], sides(side))
    &&& a.params == b.params
    &&& a.elements == b.elements
    &&& a.site == b.site
}

/// Whether a part agrees, and asks for no more than these. A plan has rows of
/// its own, so what it asks of the row is nothing.
pub open spec fn good(w: World, v: World, of: Part, columns: Columns, sides: Sides) -> bool {
    &&& agree(w, v, of, Columns::all())
    &&& !(of is Plan) ==> {
        &&& asks(of, None).within(columns)
        &&& forall|side: Text| (#[trigger] asks(of, Some(side))).within(sides(side))
    }
}

/// Whether some parts all do.
pub closed spec fn all_good(w: World, v: World, of: Parts, columns: Columns, sides: Sides) -> bool {
    forall|i: int| 0 <= i < of.len() ==> good(w, v, (#[trigger] of[i]).0, columns, sides)
}

/// Of a term, it doesn't matter which columns are asked for: its plans are
/// asked by what holds them.
pub proof fn lemma_agree_term(w: World, v: World, of: Part, columns: Columns, others: Columns)
    requires
        !(of is Plan),
        agree(w, v, of, columns),
    ensures
        agree(w, v, of, others),
{
    hide(sources_near);
    hide(parts);
    assert forall|way: Way| #[trigger] part_at(of, way) is Some && way.len() > 0 implies asked(
        of,
        columns,
        way,
    ) == asked(of, others, way) by {
        if way[0] < parts(of).len() {
            assert(need(of, way[0] as int, columns) == need(of, way[0] as int, others));
        }
    }
    assert(forall|way: Way| #[trigger]
        part_at(of, way) is Some && way.len() == 0 ==> part_at(of, way) == Some(of));
}

/// The parts of one that is good are.
pub proof fn lemma_good_parts(w: World, v: World, of: Part, columns: Columns, sides: Sides)
    requires
        good(w, v, of, columns, sides),
        of is Term || of is Predicate,
        !(of matches Part::Term(Term::Scalar(..))),
    ensures
        all_good(w, v, parts(of), columns, sides),
{
    hide(agree);
    hide(asks);
    hide(parts);
    assert forall|i: int| 0 <= i < parts(of).len() implies good(
        w,
        v,
        (#[trigger] parts(of)[i]).0,
        columns,
        sides,
    ) by {
        lemma_agree(w, v, of, Columns::all(), i);
        if !(parts(of)[i].0 is Plan) {
            lemma_asks_more(of, None, i);
            assert forall|side: Text|
                (#[trigger] asks(parts(of)[i].0, Some(side))).within(sides(side)) by {
                lemma_asks_more(of, Some(side), i);
                assert(asks(of, Some(side)).within(sides(side)));
            }
        }
    }
}

/// Those of a `scalar`: its parameters are, its plan gives the same in the
/// column that is read of it, and the sides have the same in every column.
pub proof fn lemma_good_scalar(
    w: World,
    v: World,
    plan: Plan,
    name: Text,
    params: Seq<(Text, Term)>,
    columns: Columns,
    sides: Sides,
)
    requires
        good(w, v, Part::Term(Term::Scalar(Box::new(plan), name, params)), columns, sides),
    ensures
        all_good(w, v, set_terms(params), columns, sides),
        agree(w, v, Part::Plan(plan), stems(name)),
        forall|side: Text| (#[trigger] sides(side)).whole,
{
    hide(agree);
    hide(asks);
    let of = Part::Term(Term::Scalar(Box::new(plan), name, params));
    let all = parts(of);
    assert(all[0].0 == Part::Plan(plan));
    lemma_agree(w, v, of, Columns::all(), 0);
    assert forall|side: Text| (#[trigger] sides(side)).whole by {
        lemma_asks_own(of, Some(side));
        assert(asks(of, Some(side)).within(sides(side)));
    }
    assert forall|i: int| 0 <= i < params.len() implies good(
        w,
        v,
        (#[trigger] set_terms(params)[i]).0,
        columns,
        sides,
    ) by {
        assert(all[i + 1] == set_terms(params)[i]);
        lemma_agree(w, v, of, Columns::all(), i + 1);
        lemma_agree_term(w, v, all[i + 1].0, stems(name), Columns::all());
        lemma_asks_more(of, None, i + 1);
        assert forall|side: Text|
            (#[trigger] asks(all[i + 1].0, Some(side))).within(sides(side)) by {
            lemma_asks_more(of, Some(side), i + 1);
            assert(asks(of, Some(side)).within(sides(side)));
        }
    }
}

/// Two lots of parts are all good together exactly when each lot is.
pub broadcast proof fn good_and(
    w: World,
    v: World,
    a: Parts,
    b: Parts,
    columns: Columns,
    sides: Sides,
)
    ensures
        #[trigger] all_good(w, v, a + b, columns, sides) <==> all_good(w, v, a, columns, sides)
            && all_good(w, v, b, columns, sides),
{
    hide(good);
    if all_good(w, v, a + b, columns, sides) {
        assert forall|i: int| 0 <= i < a.len() implies good(
            w,
            v,
            (#[trigger] a[i]).0,
            columns,
            sides,
        ) by {
            assert((a + b)[i] == a[i]);
        }
        assert forall|i: int| 0 <= i < b.len() implies good(
            w,
            v,
            (#[trigger] b[i]).0,
            columns,
            sides,
        ) by {
            assert((a + b)[a.len() + i] == b[i]);
        }
    }
}

/// Where the parts of all the lists are good, so are those of each list.
pub broadcast proof fn good_flat(w: World, v: World, of: Seq<Parts>, columns: Columns, sides: Sides)
    requires
        #[trigger] all_good(w, v, of.flatten(), columns, sides),
    ensures
        forall|i: int| 0 <= i < of.len() ==> all_good(w, v, #[trigger] of[i], columns, sides),
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.drop_first();
        good_and(w, v, of.first(), rest.flatten(), columns, sides);
        good_flat(w, v, rest, columns, sides);
        assert forall|i: int| 0 <= i < of.len() implies all_good(
            w,
            v,
            #[trigger] of[i],
            columns,
            sides,
        ) by {
            if i > 0 {
                assert(rest[i - 1] == of[i]);
            }
        }
    }
}

/// Where some parts are all good, so is each one.
pub broadcast proof fn good_one(
    w: World,
    v: World,
    of: Parts,
    columns: Columns,
    sides: Sides,
    i: int,
)
    requires
        #[trigger] all_good(w, v, of, columns, sides),
        0 <= i < of.len(),
    ensures
        good(w, v, (#[trigger] of[i]).0, columns, sides),
{
}

/// `each` of what is the same one by one is the same.
pub broadcast proof fn each_same<T>(n: nat, f: spec_fn(int) -> Fate<T>, g: spec_fn(int) -> Fate<T>)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) == g(i),
    ensures
        #[trigger] each(n, f) == #[trigger] each(n, g),
    decreases n,
{
    if n > 0 {
        each_same((n - 1) as nat, f, g);
    }
}

/// A function asks its parts the same.
pub broadcast proof fn call_same(
    e: Env,
    f: Function,
    args: Seq<Value>,
    each_element: bool,
    g: spec_fn(int, Value) -> Fate<Value>,
    h: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        forall|i: int, x: Value| #[trigger] g(i, x) == h(i, x),
    ensures
        #[trigger] call(e, f, args, each_element, g) == #[trigger] call(
            e,
            f,
            args,
            each_element,
            h,
        ),
{
    assert(g =~= h);
}

} // verus!
