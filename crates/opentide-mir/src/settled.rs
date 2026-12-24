//! The walk through what is asked of a module's plans, each once: those that
//! refer to others first, so that all that is asked of a plan is there when
//! its turn comes.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::is_read;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::no_plan_refers_to_itself;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{self as formal, Way, part_at};

#[cfg(verus_keep_ghost)]
use crate::asked::Asked;
#[cfg(verus_keep_ghost)]
use crate::asked::asked_of;
use crate::gathered::of_plans;
#[cfg(verus_keep_ghost)]
use crate::gathered::{gathered, plan_roots};
use crate::going::*;
use crate::heights::refs;
#[cfg(verus_keep_ghost)]
use crate::heights::{are_refs, lemma_no_heights, lemma_same_name, ref_to, refers};
use crate::lineage::*;
use crate::module::*;
use crate::order::order;
#[cfg(verus_keep_ghost)]
use crate::order::{after, is_order};
use crate::part::Part;
#[cfg(verus_keep_ghost)]
use crate::part::part_of;
#[cfg(verus_keep_ghost)]
use crate::steps::*;
#[cfg(verus_keep_ghost)]
use crate::walk::Found;
#[cfg(verus_keep_ghost)]
use crate::walk::{has, way_of};

verus! {

/// Whether none waits at the plans from a turn on.
#[verifier::opaque]
spec fn none_from(order: Seq<usize>, waiting: Seq<Option<Asked>>, p: int) -> bool {
    forall|q: int| p <= q < order.len() ==> waiting[(#[trigger] order[q]) as int] is None
}

/// Whether some numbers are an order of the plans in which each comes after
/// those it refers to.
#[verifier::opaque]
spec fn in_turn(plans: Vec<(String, Plan)>, order: Seq<usize>) -> bool {
    &&& order.len() == plans@.len()
    &&& order.no_duplicates()
    &&& forall|p: int| 0 <= p < order.len() ==> (#[trigger] order[p]) < plans@.len()
    &&& forall|i: int| 0 <= i < plans@.len() ==> order.contains(#[trigger] (i as usize))
    &&& forall|p: int, j: int|
        0 <= p < order.len() && 0 <= j < plans@.len() && #[trigger] names_plan(
            plan_roots(plans)[(#[trigger] order[p]) as int],
            (#[trigger] plans@[j]).0@,
        ) ==> order.take(p).contains(j as usize)
}

/// An order of what they refer to is one.
proof fn lemma_in_turn(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    all: Seq<Vec<Found<'_>>>,
    refs: Seq<Vec<usize>>,
    order: Seq<usize>,
)
    requires
        are_its(m, plans),
        gathered(plan_roots(plans), all),
        refs.len() == plans@.len(),
        forall|i: int| 0 <= i < plans@.len() ==> are_refs(plans@, all[i]@, (#[trigger] refs[i])@),
        is_order(refs, order),
        order.len() == refs.len(),
        forall|i: int| 0 <= i < refs.len() ==> order.contains(#[trigger] (i as usize)),
    ensures
        in_turn(plans, order),
{
    reveal(are_its);
    reveal(names_plan);
    reveal(in_turn);
    assert forall|p: int, j: int|
        0 <= p < order.len() && 0 <= j < plans@.len() && #[trigger] names_plan(
            plan_roots(plans)[(#[trigger] order[p]) as int],
            (#[trigger] plans@[j]).0@,
        ) implies order.take(p).contains(j as usize) by {
        let i = order[p] as int;
        let (root, name) = (plan_roots(plans)[i], plans@[j].0@);
        let way = choose|way: Way| #[trigger] part_at(root, way) == Some(ref_to(name));
        assert(has(all[i]@, way));
        let k = choose|k: int|
            0 <= k < all[i]@.len() && way_of((#[trigger] all[i]@[k]).way@) == way;
        assert(all[i]@[k].is_at(root));
        assert(refers(all[i]@, name));
        assert(are_refs(plans@, all[i]@, refs[i]@));
        let q = choose|q: int|
            0 <= q < refs[i]@.len() && plans@[(#[trigger] refs[i]@[q]) as int].0@ == name;
        lemma_same_name(plans, j, refs[i]@[q] as int);
        assert(after(refs, order[p] as int, order.take(p)));
        assert(order.take(p).contains(refs[i]@[q]));
    }
}

/// When a plan has been gone through, none waits at it or those after.
proof fn lemma_turn(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    order: Seq<usize>,
    p: int,
    a: Going,
    b: Going,
    c: Going,
)
    requires
        in_turn(plans, order),
        0 <= p < order.len(),
        a.waiting@.len() == plans@.len(),
        b.waiting@.len() == plans@.len(),
        none_from(order, a.waiting@, p + 1),
        forall|k: int|
            0 <= k < plans@.len() && k != order[p] ==> #[trigger] b.waiting@[k] == a.waiting@[k],
        b.waiting@[order[p] as int] is None,
        gone_on(m, plans, plan_roots(plans)[order[p] as int], b, c),
    ensures
        none_from(order, c.waiting@, p),
{
    reveal(none_from);
    reveal(in_turn);
    reveal(gone_on);
    assert forall|q: int| p <= q < order.len() implies c.waiting@[(
    #[trigger] order[q]) as int] is None by {
        let k = order[q] as int;
        if c.waiting@[k] is Some {
            assert(b.waiting@[k] is None);
            assert(names_plan(plan_roots(plans)[order[p] as int], plans@[k].0@));
            assert(order.take(p).contains(k as usize));
            let at = choose|at: int| 0 <= at < p && order.take(p)[at] == k as usize;
            assert(order[at] == order[q]);
        }
    }
}

/// What the first turn has, and what is left after the last.
proof fn lemma_ends(plans: Vec<(String, Plan)>, order: Seq<usize>, waiting: Seq<Option<Asked>>)
    requires
        in_turn(plans, order),
        waiting.len() == plans@.len() <= usize::MAX,
    ensures
        none_from(order, waiting, order.len() as int),
        none_from(order, waiting, 0) ==> forall|j: int|
            0 <= j < waiting.len() ==> (#[trigger] waiting[j]) is None,
{
    reveal(none_from);
    reveal(in_turn);
    if none_from(order, waiting, 0) {
        assert forall|j: int| 0 <= j < waiting.len() implies (#[trigger] waiting[j]) is None by {
            assert(order.contains(j as usize));
            let q = choose|q: int| 0 <= q < order.len() && order[q] == j as usize;
            assert(order[q] == j);
        }
    }
}

/// A turn keeps what is read, or will be.
proof fn lemma_kept(
    m: means::Module,
    roots: Seq<formal::Part>,
    j: int,
    one: Option<Asked>,
    a: Going,
    b: Going,
    c: Going,
)
    requires
        b.out == a.out,
        forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
            waits(m, roots, a.waiting@, source, column) == (waits(
                m,
                roots,
                b.waiting@,
                source,
                column,
            ) || (one matches Some(columns) && asks_it(
                m,
                roots[j],
                asked_of(columns),
                source,
                column,
            ))),
        forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
            in_all(m, roots, c, source, column) == (in_all(m, roots, b, source, column) || (
            one matches Some(columns) && asks_it(m, roots[j], asked_of(columns), source, column))),
    ensures
        forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
            in_all(m, roots, c, source, column) == in_all(m, roots, a, source, column),
{
    assert forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
        in_all(m, roots, c, source, column) == in_all(m, roots, a, source, column) by {
        reveal(in_all);
        assert(waits(m, roots, a.waiting@, source, column) == (waits(
            m,
            roots,
            b.waiting@,
            source,
            column,
        ) || (one matches Some(columns) && asks_it(
            m,
            roots[j],
            asked_of(columns),
            source,
            column,
        ))));
        assert(in_all(m, roots, b, source, column) == (gives(b.out@, source, column) || waits(
            m,
            roots,
            b.waiting@,
            source,
            column,
        )));
    }
}

/// What has gone on speaks of all it did, and of what the module reads.
pub(crate) proof fn lemma_still_speaks(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    of: formal::Part,
    a: Going,
    b: Going,
)
    requires
        gone_on(m, plans, of, a, b),
    ensures
        forall|source: Seq<char>| #[trigger]
            speaks(b.out@, source) ==> speaks(a.out@, source) || is_read(m, source),
        forall|source: Seq<char>| speaks(a.out@, source) ==> #[trigger] speaks(b.out@, source),
{
    reveal(gone_on);
}

/// Once none waits, what is read is all.
proof fn lemma_done(m: means::Module, roots: Seq<formal::Part>, a: Going, b: Going)
    requires
        forall|j: int| 0 <= j < b.waiting@.len() ==> (#[trigger] b.waiting@[j]) is None,
        forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
            in_all(m, roots, b, source, column) == in_all(m, roots, a, source, column),
    ensures
        forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
            gives(b.out@, source, column) == in_all(m, roots, a, source, column),
{
    lemma_none_waits(m, roots, b.waiting@);
    assert forall|source: Seq<char>, column: Option<Seq<char>>| #[trigger]
        gives(b.out@, source, column) == in_all(m, roots, a, source, column) by {
        reveal(in_all);
        assert(in_all(m, roots, b, source, column) == in_all(m, roots, a, source, column));
        assert(!waits(m, roots, b.waiting@, source, column));
    }
}

/// The plan with a turn is one of them.
proof fn lemma_its_turn(m: means::Module, plans: Vec<(String, Plan)>, order: Seq<usize>, p: int)
    requires
        are_its(m, plans),
        in_turn(plans, order),
        0 <= p < order.len(),
    ensures
        order[p] < plans@.len(),
        all_good(m, plan_roots(plans)[order[p] as int]),
{
    reveal(are_its);
    reveal(in_turn);
}

} // verus!

/// The plans, each after those it refers to.
#[expect(
    clippy::manual_unwrap_or_default,
    reason = "`unwrap_or_default` has no specification"
)]
#[verus_spec(r =>
    with Ghost(m): Ghost<means::Module>
    requires
        are_its(m, *plans),
    ensures
        in_turn(*plans, r@),
        r@.len() == plans@.len(),
)]
fn turns(plans: &Vec<(String, Plan)>) -> Vec<usize> {
    let all = of_plans(plans);
    let refs = refs(plans, &all);
    let found = order(&refs);
    proof! {
        reveal(are_its);
        if found is None {
            lemma_no_heights(m, *plans, all@, refs@);
        }
        lemma_in_turn(m, *plans, all@, refs@, found->0@);
    }
    match found {
        Some(order) => order,
        None => Vec::new(),
    }
}

/// Goes through every plan at which something waits, and those they refer to.
#[verus_spec(
    with Ghost(m): Ghost<means::Module>
    requires
        are_its(m, *plans),
        old(to).waiting@.len() == plans@.len(),
    ensures
        forall|source: Seq<char>, column: Option<Seq<char>>|
            #[trigger] gives(final(to).out@, source, column)
            == in_all(m, plan_roots(*plans), *old(to), source, column),
        forall|source: Seq<char>| #[trigger] speaks(final(to).out@, source)
            ==> speaks(old(to).out@, source) || is_read(m, source),
        forall|source: Seq<char>| speaks(old(to).out@, source) ==> #[trigger] speaks(final(to).out@, source),
)]
pub(crate) fn settle(plans: &Vec<(String, Plan)>, to: &mut Going) {
    proof_decl! { let ghost roots = plan_roots(*plans); }
    proof_with! { Ghost(m) }
    let order = turns(plans);
    let mut p: usize = order.len();
    proof! { lemma_ends(*plans, order@, to.waiting@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            p <= order@.len() == plans@.len(),
            roots == plan_roots(*plans),
            are_its(m, *plans),
            in_turn(*plans, order@),
            to.waiting@.len() == plans@.len(),
            none_from(order@, to.waiting@, p as int),
            forall|source: Seq<char>| #[trigger] speaks(to.out@, source)
                ==> speaks(old(to).out@, source) || is_read(m, source),
            forall|source: Seq<char>| speaks(old(to).out@, source) ==> #[trigger] speaks(to.out@, source),
            forall|source: Seq<char>, column: Option<Seq<char>>|
                #[trigger] in_all(m, roots, *to, source, column) == in_all(m, roots, *old(to), source, column),
        decreases p,
    ))]
    while p > 0 {
        p -= 1;
        proof! { lemma_its_turn(m, *plans, order@, p as int); }
        let j = order[p];
        proof_decl! { let ghost was = *to; }
        proof_with! { Ghost(m), Ghost(roots) }
        let one = take(&mut to.waiting, j);
        proof_decl! { let ghost taken = *to; }
        if let Some(columns) = one {
            proof! { assert(roots[j as int] == part_of(Part::Plan(&plans@[j as int].1))); }
            proof_with! { Ghost(m) }
            walk(plans, Part::Plan(&plans[j].1), &columns, to);
        }
        proof! {
            if one is None {
                reveal(gone_on);
            }
            lemma_turn(m, *plans, order@, p as int, was, taken, *to);
            lemma_kept(m, roots, j as int, one, was, taken, *to);
            lemma_still_speaks(m, *plans, roots[j as int], taken, *to);
        }
    }
    proof! {
        lemma_ends(*plans, order@, to.waiting@);
        lemma_done(m, roots, *old(to), *to);
    }
}
