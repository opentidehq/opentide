//! What an aggregate of a `window` gives a row (specs/mir.md, "Aggregates"),
//! in every world and scope that these are.
use std::cmp::Ordering;

#[cfg(verus_keep_ghost)]
use crate::held::{
    all_held, lemma_aggregate, lemma_aggregate_opens, lemma_aggregate_well, lemma_each_aggregate,
    lemma_plan, lemma_window_opens,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{aggregate_own, plan};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{aggregate, own_scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope as Sees, Site, Stop, Table, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{By, Placed, places};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, agg, frame, ordering, term as formal_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{framed as formal_framed, windowed as formal_windowed};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Value as Means};

use crate::aggregated::how_many;
use crate::aggregates::over_rows;
#[cfg(verus_keep_ghost)]
use crate::by_order::all_run;
#[cfg(verus_keep_ghost)]
use crate::chosen::to_ints;
#[cfg(verus_keep_ghost)]
use crate::family::{
    Family, agrees, all_give, gives, is_here, lemma_next, lemma_none, lemma_stops,
};
use crate::framed;
use crate::given::{Ended, Lacks};
use crate::module::{Agg, Aggregate, Plan};
use crate::ordered::Stood;
#[cfg(verus_keep_ghost)]
use crate::ordered::{all_stand, all_stood, stood_of};
#[cfg(verus_keep_ghost)]
use crate::scope::suits;
use crate::scope::{Here, Scope};
use crate::standing::{Way, stand_places};
#[cfg(verus_keep_ghost)]
use crate::standing::{lemma_stands, runs, stands};
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of};
use crate::terms::term;
#[cfg(verus_keep_ghost)]
use crate::terms::{to_value, to_values};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{
    agg_of, aggregate_of, aggregates_of, frame_of, module_of, ordering_of, plan_of, term_of,
};
use crate::work::compare_key;

verus! {

/// Whether a row comes before a place.
pub open(crate) spec fn comes_before(
    ways: Seq<Way>,
    place: Seq<opentide_semantics::value::Key>,
) -> spec_fn(Placed) -> bool {
    |p: Placed| stands(ways, p.place, place, ways.len()) is Before
}

/// What an aggregate reads of the row with this number in a part: `missing`
/// also where a box dropped that row.
pub open(crate) spec fn there(
    f: World,
    a: means::Aggregate,
    table: Table,
    part: Seq<Placed>,
    j: int,
    s: Sees,
) -> Fate<Means> {
    match a.of {
        Some(of) if 0 <= j < part.len() => match formal_term(
            f,
            of,
            own_scope(a, s.part(1)).on(part[j].row as nat, table[part[j].row].row),
        ) {
            Err(Stop::Row) => Ok(Means::Missing),
            found => found,
        },
        _ => Ok(Means::Missing),
    }
}

/// The parts of a `window` aggregate, one by one.
#[verifier::spinoff_prover]
proof fn lemma_windowed(
    f: World,
    a: means::Aggregate,
    of: means::Frame,
    order: means::Choice<Seq<means::OrderKey>>,
    ways: Seq<Way>,
    table: Table,
    part: Seq<Placed>,
    i: int,
    turn: Site,
    s: Sees,
)
    requires
        runs(ordering(f, order), ways),
        0 <= i < part.len(),
    ensures
        ({
            let given = formal_windowed(
                f.env,
                agg(f, a),
                frame(f, of),
                ordering(f, order),
                table,
                part,
                i,
                turn,
                s,
            );
            &&& agg(f, a).agg == a
            &&& a.agg is RowNumber ==> given == Ok::<Means, Stop>(Means::Int(i + 1))
            &&& a.agg is Rank ==> given == Ok::<Means, Stop>(
                Means::Int(1 + part.filter(comes_before(ways, part[i].place)).len() as int),
            )
            &&& (a.agg matches means::Agg::Lag(n) ==> given == there(f, a, table, part, i - n, s))
            &&& (a.agg matches means::Agg::Lead(n) ==> given == there(f, a, table, part, i + n, s))
        }),
{
    reveal(agg);
    let by = ordering(f, order);
    let direct = |p: Placed| places(by, p.place, part[i].place, by.len()) is Before;
    assert forall|p: Placed| #[trigger] direct(p) == comes_before(ways, part[i].place)(p) by {
        lemma_stands(by, ways, p.place, part[i].place, by.len());
    }
    assert(direct =~= comes_before(ways, part[i].place));
}

} // verus!
/// How many rows of a part come before one.
#[verus_spec(r =>
    with
        Ghost(n): Ghost<int>,
    requires
        i < part@.len(),
        all_stand(part@, n, ways@.len()),
    ensures
        r == all_stood(part@).filter(
            comes_before(ways@, all_stood(part@)[i as int].place)).len(),
        r <= part@.len(),
)]
fn before(ways: &Vec<Way>, part: &Vec<Stood>, i: usize) -> usize {
    let mut many: usize = 0;
    let mut k: usize = 0;
    proof_decl! {
        let ghost all = all_stood(part@);
        let ghost is = comes_before(ways@, all[i as int].place);
    }
    proof! {
        reveal(Seq::filter);
        assert(all.take(0).filter(is).len() == 0);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i < part@.len(),
            all_stand(part@, n, ways@.len()),
            many <= k <= part@.len(),
            all == all_stood(part@),
            is == comes_before(ways@, all[i as int].place),
            many == all.take(k as int).filter(is).len(),
        decreases part@.len() - k,
    ))]
    while k < part.len() {
        let here = stand_places(ways, &part[k].place, &part[i].place);
        proof! {
            reveal(Seq::filter);
            assert(all.take(k + 1).drop_last() =~= all.take(k as int));
            assert(all.take(k + 1).last() == stood_of(part@[k as int]));
            assert(all[i as int] == stood_of(part@[i as int]));
        }
        if matches!(here, Ordering::Less) {
            many += 1;
        }
        k += 1;
    }
    proof! { assert(all.take(k as int) =~= all); }
    many
}

/// What an aggregate reads of another row of the part.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(many): Ghost<nat>,
    requires
        all_held(*w, aggregate_own(aggregate_of(*a))),
        all_stand(part@, table@.len() as int, many),
    ensures
        forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> agrees(
            *w,
            to_value(r),
            there(f, aggregate_of(*a), lines_of(table@), all_stood(part@), j as int, s),
        ),
    decreases w.left, *a, 6nat,
)]
#[expect(clippy::cast_sign_loss, reason = "it is from 0 to a length")]
fn read_there(
    w: &Here<'_>,
    a: &Aggregate,
    table: &Vec<Line>,
    part: &Vec<Stood>,
    j: i128,
    at: Scope<'_>,
) -> Result<Value, Ended> {
    let Some(of) = &a.of else {
        return Ok(Value::Missing);
    };
    if j < 0 || j >= part.len() as i128 {
        return Ok(Value::Missing);
    }
    proof! { lemma_aggregate(module_of(*w.module), *a); }
    let row = part[j as usize].row;
    let on = Scope {
        row: &table[row].row,
        ..at
    };
    let r = term(w, of, on);
    proof_decl! { let ghost found = to_value(r); }
    // A box that drops that row gives this one `missing`.
    let r = match r {
        Err(Ended::Row) => Ok(Value::Missing),
        r => r,
    };
    proof! {
        assert(all_stood(part@)[j as int] == stood_of(part@[j as int]));
        assert(lines_of(table@)[row as int] == line_of(table@[row as int]));
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            to_value(r),
            there(f, aggregate_of(*a), lines_of(table@), all_stood(part@), j as int, s),
        ) by {
            let own = own_scope(aggregate_of(*a), s.part(1));
            let read = own.on(row as nat, record_of(*table@[row as int].row));
            assert(is_here(*w, on, f, read));
            assert(agrees(*w, found, formal_term(f, term_of(*of), read)));
        }
    }
    r
}

verus! {

/// What an aggregate of a `window` gives its row `i`.
pub open(crate) spec fn window_value(
    f: World,
    a: Aggregate,
    p: Plan,
    table: Table,
    part: Seq<Placed>,
    i: int,
    turn: Site,
    s: Sees,
) -> Fate<Means> {
    match p {
        Plan::Window { frame: of, order, .. } => formal_windowed(
            f.env,
            agg(f, aggregate_of(a)),
            frame(f, frame_of(of)),
            ordering(f, ordering_of(order)),
            table,
            part,
            i,
            turn,
            s,
        ),
        _ => arbitrary(),
    }
}

} // verus!
verus! {

/// Whether an aggregate of a `window` reads the frame of a row.
pub open(crate) spec fn reads_frame(a: Agg) -> bool {
    !(a is RowNumber || a is Rank || a is Lag || a is Lead)
}

/// An aggregate over the frame of a row.
#[verifier::spinoff_prover]
proof fn lemma_over_frame(
    f: World,
    a: Aggregate,
    p: Plan,
    table: Table,
    part: Seq<Placed>,
    i: int,
    turn: Site,
    s: Sees,
)
    requires
        reads_frame(a.agg),
    ensures
        p matches Plan::Window { frame: of, .. } ==> window_value(f, a, p, table, part, i, turn, s)
            == match formal_framed(frame(f, frame_of(of)), table, part, i, s.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => aggregate(f.env, agg(f, aggregate_of(a)), table, rows, turn, s.part(1)),
        },
{
    reveal(agg);
}

} // verus!
/// What an aggregate gives that reads the frame of a row.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(many): Ghost<nat>,
    requires
        all_held(*w, plan(plan_of(*p))),
        p matches Plan::Window { aggs, .. } && nth < aggs@.len() && reads_frame(
            aggs@[nth as int].agg,
        ),
        i < part@.len(),
        all_stand(part@, table@.len() as int, many),
    ensures
        p matches Plan::Window { aggs, .. } ==> forall|f: World, s: Sees, turn: Site|
            is_here(*w, at, f, s) ==> agrees(
            *w,
            to_value(r),
            #[trigger] window_value(
                f,
                aggs@[nth as int],
                *p,
                lines_of(table@),
                all_stood(part@),
                i as int,
                turn,
                s,
            ),
        ),
    decreases w.left, *p, 3nat,
)]
fn over_frame(
    w: &Here<'_>,
    p: &Plan,
    nth: usize,
    table: &Vec<Line>,
    (part, i): (&Vec<Stood>, usize),
    at: Scope<'_>,
) -> Result<Value, Ended> {
    let Plan::Window {
        frame: of, aggs, ..
    } = p
    else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        let m = module_of(*w.module);
        lemma_plan(m, *p);
        lemma_each_aggregate(m, *aggs, nth as int);
        lemma_aggregate_well(*aggs, true, nth as int);
        lemma_window_opens(*w, *p);
        lemma_aggregate_opens(*w.env, *aggs, nth as int);
    }
    let one = &aggs[nth];
    proof_decl! {
        let ghost lines = lines_of(table@);
        let ghost stand = all_stood(part@);
    }
    proof_with! { Ghost(many) }
    let rows = framed::framed(w, of, table, part, i, at);
    proof_decl! { let ghost given = to_ints(rows); }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            given,
            formal_framed(frame(f, frame_of(*of)), lines, stand, i as int, s.part(0)),
        ) by {
            assert(is_here(*w, at, f, s.part(0)));
        }
    }
    let rows = match rows {
        Ok(rows) => rows,
        Err(why) => {
            proof! {
                assert forall|f: World, s: Sees, turn: Site| is_here(*w, at, f, s) implies agrees(
                    *w,
                    Err::<Means, Ended>(why),
                    #[trigger] window_value(f, *one, *p, lines, stand, i as int, turn, s),
                ) by {
                    lemma_over_frame(f, *one, *p, lines, stand, i as int, turn, s);
                }
            }
            return Err(why);
        }
    };
    let r = over_rows(w, one, table, &rows, at);
    proof! {
        assert forall|f: World, s: Sees, turn: Site| is_here(*w, at, f, s) implies agrees(
            *w,
            to_value(r),
            #[trigger] window_value(f, *one, *p, lines, stand, i as int, turn, s),
        ) by {
            assert(is_here(*w, at, f, s.part(1)));
            lemma_over_frame(f, *one, *p, lines, stand, i as int, turn, s);
        }
    }
    r
}

verus! {

/// What an aggregate that reads no frame gives row `i` of a part.
pub open(crate) spec fn plain_value(
    f: World,
    a: Aggregate,
    ways: Seq<Way>,
    table: Table,
    part: Seq<Placed>,
    i: int,
    s: Sees,
) -> Fate<Means> {
    match a.agg {
        Agg::RowNumber => Ok(Means::Int(i + 1)),
        Agg::Rank => Ok(
            Means::Int(1 + part.filter(comes_before(ways, part[i].place)).len() as int),
        ),
        Agg::Lag(n) => there(f, aggregate_of(a), table, part, i - n, s),
        Agg::Lead(n) => there(f, aggregate_of(a), table, part, i + n, s),
        _ => arbitrary(),
    }
}

/// That is what the definition gives it.
#[verifier::spinoff_prover]
proof fn lemma_plain(
    w: Here,
    at: Scope,
    a: Aggregate,
    p: Plan,
    ways: Seq<Way>,
    table: Table,
    part: Seq<Placed>,
    i: int,
    r: Result<Means, Ended>,
)
    requires
        p matches Plan::Window { order, .. } && all_run(w, ordering_of(order), ways),
        0 <= i < part.len(),
        !reads_frame(a.agg),
        forall|f: World, s: Sees|
            is_here(w, at, f, s) ==> agrees(
                w,
                r,
                #[trigger] plain_value(f, a, ways, table, part, i, s),
            ),
    ensures
        forall|f: World, s: Sees, turn: Site|
            is_here(w, at, f, s) ==> agrees(
                w,
                r,
                #[trigger] window_value(f, a, p, table, part, i, turn, s),
            ),
{
    if let Plan::Window { frame: of, order, .. } = p {
        assert forall|f: World, s: Sees, turn: Site| is_here(w, at, f, s) implies agrees(
            w,
            r,
            #[trigger] window_value(f, a, p, table, part, i, turn, s),
        ) by {
            assert(suits(w, f));
            lemma_windowed(
                f,
                aggregate_of(a),
                frame_of(of),
                ordering_of(order),
                ways,
                table,
                part,
                i,
                turn,
                s,
            );
            assert(agrees(w, r, plain_value(f, a, ways, table, part, i, s)));
        }
    }
}

} // verus!
/// What an aggregate of a `window` gives a row of a part.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p matches Plan::Window { order, aggs, .. } && all_run(*w, ordering_of(*order), ways@) && nth
            < aggs@.len(),
        i < part@.len(),
        all_stand(part@, table@.len() as int, ways@.len()),
    ensures
        p matches Plan::Window { aggs, .. } ==> forall|f: World, s: Sees, turn: Site|
            is_here(*w, at, f, s) ==> agrees(
            *w,
            to_value(r),
            #[trigger] window_value(
                f,
                aggs@[nth as int],
                *p,
                lines_of(table@),
                all_stood(part@),
                i as int,
                turn,
                s,
            ),
        ),
    decreases w.left, *p, 4nat,
)]
pub(crate) fn nth_value(
    w: &Here<'_>,
    p: &Plan,
    nth: usize,
    ways: &Vec<Way>,
    table: &Vec<Line>,
    (part, i): (&Vec<Stood>, usize),
    at: Scope<'_>,
) -> Result<Value, Ended> {
    // Unfolded, what an aggregate gives would cost this its limit.
    verus_exec_expr! { { hide(window_value); } };
    let Plan::Window { aggs, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        let m = module_of(*w.module);
        lemma_plan(m, *p);
        lemma_each_aggregate(m, *aggs, nth as int);
    }
    let one = &aggs[nth];
    proof_decl! {
        let ghost lines = lines_of(table@);
        let ghost stand = all_stood(part@);
    }
    let r = match &one.agg {
        Agg::RowNumber => {
            if i == usize::MAX {
                Err(Ended::Lacks(Lacks::Range))
            } else {
                how_many(i + 1)
            }
        }
        Agg::Rank => {
            compare_key(w.budget, &part[i].place, part.len())?;
            proof_with! { Ghost(table@.len() as int) }
            let first = before(ways, part, i);
            if first == usize::MAX {
                Err(Ended::Lacks(Lacks::Range))
            } else {
                how_many(first + 1)
            }
        }
        Agg::Lag(by) => {
            proof_with! { Ghost(ways@.len()) }
            read_there(w, one, table, part, i as i128 - i128::from(*by), at)
        }
        Agg::Lead(by) => {
            proof_with! { Ghost(ways@.len()) }
            read_there(w, one, table, part, i as i128 + i128::from(*by), at)
        }
        _ => {
            proof_with! { Ghost(ways@.len()) }
            let r = over_frame(w, p, nth, table, (part, i), at);
            return r;
        }
    };
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_value(r),
            #[trigger] plain_value(f, *one, ways@, lines, stand, i as int, s),
        ) by {}
        lemma_plain(*w, at, *one, *p, ways@, lines, stand, i as int, to_value(r));
    }
    r
}
