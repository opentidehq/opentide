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
use crate::kql::frame::had_room;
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
    ensures
        walks_ordered(k, after, r, of),
{
    hide(real_stages);
    hide(covers_run);
    hide(stands);
    reveal(walks_run);
    let n = of.stages@.len();
    let places = in_run(true, of.stages@, n);
    assert forall|q: Asked, w: World|
        #![trigger knows(k, q), sees(q, w)]
        knows(k, q) && sees(q, w) && all_apart(k.s.named()) && covers_ordered(q, of) && had_room(
            k,
            after,
        ) implies exists|none: By| #[trigger] gives_ordered(k, after, r, of, q, none) by {
        // The table that the pipeline begins with has no order.
        let none = first.order;
        let t = source(q, *of.source);
        assert(makes(k, mid, first, q, t));
        lemma_real_staged(q, of, n);
        lemma_source_beside(q, *of.source);
        assert(works(mid, first, q, t));
        assert(at_work(mid, first, q, t));
        assert(carries_at(
            mid,
            first,
            false,
            after,
            r,
            places,
            q,
            t,
            real_stages(q, t, of.stages@, n),
            none,
        ));
        assert(gives_ordered(k, after, r, of, q, none));
    }
}

/// A stage's shape is asked of the columns alone, and is what the walk makes of them.
#[verifier::spinoff_prover]
proof fn lemma_shape_asks(
    ordered: bool,
    had: bool,
    q: Asked,
    was: Tabled,
    t: Tabled,
    s: Stage,
)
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
    hide(source);
    hide(shape_source);
    let t = source(q, *of.source);
    lemma_source_beside(q, *of.source);
    if n == 0 {
        lemma_source_shape(q, *of.source);
    } else {
        let m = (n - 1) as nat;
        lemma_real_staged(q, of, m);
        let s = of.stages@[m as int];
        assert(covers_at(true, q, t, of.stages@, m));
        let had = in_run(true, of.stages@, m) && !forgets_order(s);
        let u = staged(q, of, m);
        if s.is is Search {
            lemma_no_tags(true, had, q, u, s);
        }
        lemma_staged_step(q, of, n);
        lemma_shape_asks(true, had, q, shape_staged(q, of, m), u, s);
        lemma_real_step(q, u, s);
        lemma_run_beside(true, q, t, of.stages@, n);
    }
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
    hide(gives);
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
