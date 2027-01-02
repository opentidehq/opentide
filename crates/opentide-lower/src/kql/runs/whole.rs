//! What a query with a `sort` whose order it reads gives: what the meaning says of its
//! pipeline, each stage of it, without the column that holds the places.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::meaning::World;
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use super::{
    By, at, carries_at, covers_at, covers_run, covers_way, forgets_order, has_place, in_run,
    is_apart, lemma_order_dropped, lemma_places_go, lemma_run_beside, real_stage, real_stages,
    rows_at, walks_run,
};
use crate::form::Value as _;
use crate::kql::Kql;
use crate::kql::frame::{given_everywhere, had_room};
use crate::kql::meaning::tables::finds::{searched_name, tags};
use crate::kql::meaning::tables::shapes::{shape_source, shape_staged, shape_step};
use crate::kql::meaning::tables::{source, staged, step, tabled};
use crate::kql::meaning::{Asked, Tabled};
use crate::kql::ordered::with_places;
use crate::kql::sorted::{order_is_read, sorts};
use crate::kql::sourced::{
    covers_source, knows, lemma_same_extend, lemma_same_others, lemma_same_shape,
    lemma_source_beside, lemma_source_shape, lemma_untagged, makes, same_columns, walks_source,
};
use crate::kql::staged::{
    after_stage, all_apart, at_work, covers_stage, gives, moves_on, sees, stands, works,
};
use crate::kql::topped::has_no_order;
use crate::kql::tree::{Does, Query, Stage, Tabular};
use crate::kql::types::Table;

verus! {

/// Whether the proof covers a pipeline of a query that reads the order of its rows, which a
/// `sort` of it gives.
pub(in crate::kql) open spec fn covers_ordered(q: Asked, of: Tabular) -> bool {
    let n = of.stages@.len();
    let t = source(q, *of.source);
    &&& order_is_read(q.names)
    &&& sorts(of.stages@)
    &&& covers_source(q, *of.source)
    &&& covers_run(true, q, t, of.stages@, n)
    &&& in_run(true, of.stages@, n) ==> is_apart(real_stages(q, t, of.stages@, n))
}

/// What the walk of a pipeline promises of such a query.
pub(in crate::kql) open spec fn walks_ordered(
    before: Kql,
    after: Kql,
    r: Table,
    of: Tabular,
) -> bool {
    forall|q: Asked, w: World|
        #![trigger knows(before, q), sees(q, w)]
        knows(before, q) && sees(q, w) && all_apart(before.s.named()) && covers_ordered(q, of)
            && had_room(before, after) ==> exists|none: By| #[trigger]
            gives_ordered(before, after, r, of, q, none)
}

/// What it says of the table that it makes: that its rows have their places at the end or not.
pub(in crate::kql) open spec fn gives_ordered(
    before: Kql,
    after: Kql,
    r: Table,
    of: Tabular,
    q: Asked,
    none: By,
) -> bool {
    let places = in_run(true, of.stages@, of.stages@.len());
    &&& none@.len() == 0
    &&& makes(before, after, at(r, none, places), q, rows_at(tabled(q, of), places))
    &&& places ==> has_place(r)
}

/// The stages after its table.
pub(in crate::kql) proof fn lemma_ordered_pipeline(
    k: Kql,
    mid: Kql,
    first: Table,
    after: Kql,
    r: Table,
    of: Tabular,
)
    requires
        walks_source(k, mid, first, *of.source),
        after.work < crate::kql::MOST_WORK ==> walks_run(
            k.ordered,
            mid,
            first,
            after,
            r,
            in_run(k.ordered, of.stages@, of.stages@.len()),
            of.stages@,
            of.stages@.len(),
        ),
        after.s.large().len() >= mid.s.large().len(),
        mid.work >= crate::kql::MOST_WORK ==> after.work >= crate::kql::MOST_WORK,
    ensures
        walks_ordered(k, after, r, of),
{
    hide(covers_ordered);
    hide(gives_ordered);
    hide(walks_source);
    assert forall|q: Asked, w: World|
        #![trigger knows(k, q), sees(q, w)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && covers_ordered(q, of) && had_room(
            k,
            after,
        ) implies exists|none: By| #[trigger] gives_ordered(k, after, r, of, q, none) by {
        lemma_ordered_at(k, mid, first, after, r, of, q, w);
        assert(gives_ordered(k, after, r, of, q, first.order));
    }
}

/// What the walk of the table says of one query.
proof fn lemma_source_made(k: Kql, mid: Kql, first: Table, of: Tabular, q: Asked, w: World)
    requires
        walks_source(k, mid, first, *of.source),
        knows(k, q),
        sees(q, w),
        all_apart(k.s.named()),
        covers_source(q, *of.source),
    ensures
        makes(k, mid, first, q, source(q, *of.source)),
{
    hide(covers_source);
    hide(source);
    hide(knows);
}

/// What the walk of the stages says of one.
proof fn lemma_run_made(
    mid: Kql,
    first: Table,
    after: Kql,
    r: Table,
    of: Seq<Stage>,
    q: Asked,
    w: World,
    t: Tabled,
    none: By,
)
    requires
        ({
            let places = in_run(true, of, of.len());
            &&& walks_run(true, mid, first, after, r, places, of, of.len())
        }),
        works(mid, first, q, t),
        sees(q, w),
        none@.len() == 0,
        covers_run(true, q, t, of, of.len()),
        order_is_read(q.names),
    ensures
        ({
            let places = in_run(true, of, of.len());
            carries_at(
                mid,
                first,
                false,
                after,
                r,
                places,
                q,
                t,
                real_stages(q, t, of, of.len()),
                none,
            )
        }),
{
    hide(real_stages);
    hide(covers_run);
    hide(works);
    hide(carries_at);
    hide(in_run);
    reveal(walks_run);
}

/// The stages after its table, of one query: the table that the pipeline begins with has no
/// order.
#[verifier::spinoff_prover]
proof fn lemma_ordered_at(
    k: Kql,
    mid: Kql,
    first: Table,
    after: Kql,
    r: Table,
    of: Tabular,
    q: Asked,
    w: World,
)
    requires
        walks_source(k, mid, first, *of.source),
        after.work < crate::kql::MOST_WORK ==> walks_run(
            k.ordered,
            mid,
            first,
            after,
            r,
            in_run(k.ordered, of.stages@, of.stages@.len()),
            of.stages@,
            of.stages@.len(),
        ),
        after.s.large().len() >= mid.s.large().len(),
        mid.work >= crate::kql::MOST_WORK ==> after.work >= crate::kql::MOST_WORK,
        knows(k, q),
        sees(q, w),
        all_apart(k.s.named()),
        covers_ordered(q, of),
        had_room(k, after),
    ensures
        gives_ordered(k, after, r, of, q, first.order),
{
    hide(real_stages);
    hide(covers_run);
    hide(covers_source);
    hide(source);
    hide(staged);
    hide(walks_source);
    hide(makes);
    hide(carries_at);
    hide(knows);
    let n = of.stages@.len();
    let places = in_run(true, of.stages@, n);
    let none = first.order;
    let t = source(q, *of.source);
    lemma_source_made(k, mid, first, of, q, w);
    lemma_real_staged(q, of, n);
    lemma_source_beside(q, *of.source);
    lemma_first_works(k, mid, first, after, q, t);
    lemma_run_made(mid, first, after, r, of.stages@, q, w, t, none);
    let u = real_stages(q, t, of.stages@, n);
    assert(tabled(q, of) == u);
    lemma_then_made(k, mid, first, after, r, q, t, u, places, none);
}

/// The table that a pipeline begins with is one that its stages can go on from.
#[verifier::spinoff_prover]
proof fn lemma_first_works(k: Kql, mid: Kql, first: Table, after: Kql, q: Asked, t: Tabled)
    requires
        makes(k, mid, first, q, t),
        had_room(k, after),
        after.s.large().len() >= mid.s.large().len(),
        mid.work >= crate::kql::MOST_WORK ==> after.work >= crate::kql::MOST_WORK,
    ensures
        works(mid, first, q, t),
        first.order@.len() == 0,
{
    hide(stands);
    hide(given_everywhere);
}

/// What is made by the walk of a beginning, and then of stages.
#[verifier::spinoff_prover]
proof fn lemma_then_made(
    k: Kql,
    mid: Kql,
    first: Table,
    after: Kql,
    r: Table,
    q: Asked,
    t: Tabled,
    u: Tabled,
    places: bool,
    none: By,
)
    requires
        makes(k, mid, first, q, t),
        carries_at(mid, first, false, after, r, places, q, t, u, none),
        had_room(k, after),
        after.s.large().len() >= mid.s.large().len(),
        t.beside is None,
    ensures
        makes(k, after, at(r, none, places), q, rows_at(u, places)),
        places ==> has_place(r),
{
    hide(stands);
    hide(works);
    hide(has_place);
}

/// A stage's shape is asked of the columns alone, and is what the walk makes of them.
#[verifier::spinoff_prover]
proof fn lemma_shape_asks(ordered: bool, had: bool, q: Asked, was: Tabled, t: Tabled, s: Stage)
    requires
        same_columns(was, t),
        covers_way(ordered, had, q, t, s),
    ensures
        same_columns(shape_step(q, was, s), shape_step(q, t, s)),
        shape_step(q, t, s).given == step(q, t, s).given,
{
    hide(shape_step);
    hide(after_stage);
    hide(covers_stage);
    lemma_given_kept(q, t, s);
    if s.is is Extend {
        lemma_same_extend(q, was, t, s);
        lemma_same_extend(q, t, t, s);
    } else if s.is is Where || s.is is Serialize || s.is is Sort {
        lemma_same_others(q, was, t, s);
        lemma_same_others(q, t, t, s);
    } else {
        lemma_same_shape(q, was, t, s);
        lemma_same_shape(q, t, t, s);
    }
}

/// What `partition` or a name binds after a stage.
#[verifier::spinoff_prover]
proof fn lemma_given_kept(q: Asked, t: Tabled, s: Stage)
    ensures
        after_stage(q, t, s).given == step(q, t, s).given,
{
}

/// A `search` is covered only where nobody writes `$table`.
#[verifier::spinoff_prover]
proof fn lemma_no_tags(ordered: bool, had: bool, q: Asked, t: Tabled, s: Stage)
    requires
        covers_way(ordered, had, q, t, s),
        s.is is Search,
    ensures
        !tags(q),
{
}

/// A stage has what is beside its columns from what it makes of the rows.
proof fn lemma_real_step(q: Asked, t: Tabled, s: Stage)
    ensures
        ({
            let (made, shape) = (step(q, t, s), shape_step(q, t, s));
            real_stage(q, t, s) == (Tabled {
                columns: shape.columns,
                open: shape.open,
                stored: shape.stored,
                ..made
            })
        }),
{
}

/// What the meaning has after one stage more.
#[verifier::spinoff_prover]
proof fn lemma_staged_step(q: Asked, of: Tabular, n: nat)
    requires
        0 < n <= of.stages@.len(),
        of.stages@[n - 1].is is Search ==> !tags(q),
    ensures
        ({
            let m = (n - 1) as nat;
            let s = of.stages@[n - 1];
            let shape = shape_step(q, shape_staged(q, of, m), s);
            &&& shape_staged(q, of, n) == shape
            &&& staged(q, of, n) == (Tabled {
                columns: shape.columns,
                open: shape.open,
                stored: shape.stored,
                beside: None,
                ..step(q, staged(q, of, m), s)
            })
        }),
{
    hide(shape_step);
    let s = of.stages@[n - 1];
    if s.is is Search {
        let m = (n - 1) as nat;
        lemma_untagged(q, staged(q, of, m), s, searched_name(of, m), Some("search_arg0"@));
    }
}

/// What the stages of a covered pipeline make of its table is what the meaning has of it.
pub(in crate::kql) proof fn lemma_real_staged(q: Asked, of: Tabular, n: nat)
    requires
        covers_source(q, *of.source),
        covers_run(true, q, source(q, *of.source), of.stages@, of.stages@.len()),
        n <= of.stages@.len(),
    ensures
        real_stages(q, source(q, *of.source), of.stages@, n) == staged(q, of, n),
        same_columns(shape_staged(q, of, n), staged(q, of, n)),
    decreases n,
{
    hide(step);
    hide(shape_step);
    hide(real_stage);
    hide(covers_way);
    hide(covers_source);
    hide(source);
    hide(shape_source);
    hide(staged);
    hide(shape_staged);
    hide(real_stages);
    hide(covers_run);
    hide(in_run);
    hide(forgets_order);
    let t = source(q, *of.source);
    lemma_source_beside(q, *of.source);
    if n == 0 {
        lemma_none_real(q, of);
    } else {
        let m = (n - 1) as nat;
        lemma_real_staged(q, of, m);
        let s = of.stages@[m as int];
        let had = in_run(true, of.stages@, m) && !forgets_order(s);
        let u = staged(q, of, m);
        lemma_covered_at(q, t, of.stages@, n);
        if s.is is Search {
            lemma_no_tags(true, had, q, u, s);
        }
        lemma_staged_step(q, of, n);
        lemma_shape_asks(true, had, q, shape_staged(q, of, m), u, s);
        lemma_real_step(q, u, s);
        lemma_one_real(q, t, of.stages@, n);
        lemma_run_beside(true, q, t, of.stages@, n);
    }
}

/// Of stages that are covered so are the first, and each by itself.
#[verifier::spinoff_prover]
proof fn lemma_covered_at(q: Asked, t: Tabled, of: Seq<Stage>, n: nat)
    requires
        covers_run(true, q, t, of, of.len()),
        0 < n <= of.len(),
    ensures
        covers_run(true, q, t, of, n),
        ({
            let m = (n - 1) as nat;
            let had = in_run(true, of, m) && !forgets_order(of[m as int]);
            covers_way(true, had, q, real_stages(q, t, of, m), of[m as int])
        }),
{
    hide(covers_way);
    hide(real_stages);
    hide(in_run);
    hide(is_apart);
    let m = (n - 1) as nat;
    assert(covers_at(true, q, t, of, m));
}

/// One stage more.
proof fn lemma_one_real(q: Asked, t: Tabled, of: Seq<Stage>, n: nat)
    requires
        0 < n <= of.len(),
    ensures
        real_stages(q, t, of, n) == real_stage(q, real_stages(q, t, of, (n - 1) as nat), of[n - 1]),
{
    hide(real_stage);
}

/// With no stage a pipeline gives what it begins with.
#[verifier::spinoff_prover]
proof fn lemma_none_real(q: Asked, of: Tabular)
    requires
        covers_source(q, *of.source),
    ensures
        real_stages(q, source(q, *of.source), of.stages@, 0) == staged(q, of, 0),
        same_columns(shape_staged(q, of, 0), staged(q, of, 0)),
{
    hide(covers_source);
    hide(source);
    hide(shape_source);
    lemma_source_shape(q, *of.source);
    lemma_source_beside(q, *of.source);
}

/// What the whole query's plan gives, once the places are gone.
pub(in crate::kql) proof fn lemma_ordered_over(
    k: Kql,
    done: Kql,
    from: Table,
    r: Table,
    of: Tabular,
    q: Asked,
    w: World,
)
    requires
        walks_ordered(k, done, from, of),
        knows(k, q),
        sees(q, w),
        all_apart(k.s.named()),
        covers_ordered(q, of),
        had_room(k, done),
        done.s.large().len() == k.s.large().len(),
        from.copies.keeps_none() && from.order@.len() == 0 ==> r == from,
        from.copies.keeps_none() && from.order@.len() > 0 ==> has_no_order(from, r),
    ensures
        gives(r.plan.formal(), done.s.named(), q, tabled(q, of)),
        tabled(q, of).beside is None,
        moves_on(k, done),
        all_apart(done.s.named()),
{
    hide(real_stages);
    hide(covers_run);
    let n = of.stages@.len();
    let places = in_run(true, of.stages@, n);
    let t = tabled(q, of);
    let none = choose|none: By| #[trigger] gives_ordered(k, done, from, of, q, none);
    assert(at_work(done, at(from, none, places), q, rows_at(t, places)));
    assert(stands(done, at(from, none, places), q, rows_at(t, places)));
    lemma_real_staged(q, of, n);
    lemma_source_beside(q, *of.source);
    lemma_run_beside(true, q, source(q, *of.source), of.stages@, n);
    if places {
        let gone = lemma_order_dropped(from, r);
        lemma_places_go(from.plan.formal(), r.plan.formal(), gone, done.s.named(), q, t);
    }
}

} // verus!
