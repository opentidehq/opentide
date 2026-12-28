//! The names that each plan reads and does not give itself: what must be given
//! wherever a `ref` names it.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::each_once;
#[cfg(verus_keep_ghost)]
use opentide_semantics::given::{self as formal, given_on, is_free, needs};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{self, At, at};

#[cfg(verus_keep_ghost)]
use crate::gathered::{gathered, lemma_at, lemma_number, plan_roots};
#[cfg(verus_keep_ghost)]
use crate::heights::{are_refs, lemma_same_name, ref_to, refers};
use crate::heights::{number_of, plan_named};
use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::names::name_of;
use crate::names::{Name, is_given, named_by};
#[cfg(verus_keep_ghost)]
use crate::order::{after, in_reach, is_order};
use crate::part::Part;
#[cfg(verus_keep_ghost)]
use crate::part::part_of;
#[cfg(verus_keep_ghost)]
use crate::rules::first_names;
#[cfg(verus_keep_ghost)]
use crate::view::*;
use crate::walk::Found;
#[cfg(verus_keep_ghost)]
use crate::walk::{has, way_of};

/// Whether a name is one of some.
#[verus_spec(r =>
    ensures
        r == names_of(*all).contains(name@),
)]
pub(crate) fn is_among(all: &Vec<String>, name: &str) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] names_of(*all)[k] != name@,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i].as_str() == name {
            proof! { assert(names_of(*all)[i as int] == name@); }
            return true;
        }
        i += 1;
    }
    false
}

verus! {

/// Whether a name is one of some.
pub open spec fn holds(of: Seq<Name<'_>>, n: formal::Name) -> bool {
    exists|k: int| 0 <= k < of.len() && name_of(#[trigger] of[k]) == n
}

/// The names each plan reads and does not give, by its name.
pub open spec fn by_name(plans: Vec<(String, Plan)>, free: Seq<Vec<Name<'_>>>) -> Map<
    Seq<char>,
    ISet<formal::Name>,
> {
    Map::new(
        named(named_plans_of(plans)).dom(),
        |name: Seq<char>|
            ISet::new(
                |n: formal::Name|
                    exists|j: int|
                        0 <= j < plans@.len() && (#[trigger] plans@[j]).0@ == name && holds(
                            free[j]@,
                            n,
                        ),
            ),
    )
}

/// Whether a part of a root needs a name that nothing on the way to it gives.
pub open spec fn lacks(
    m: means::Module,
    free: Map<Seq<char>, ISet<formal::Name>>,
    root: part::Part,
    of: Found<'_>,
    n: formal::Name,
) -> bool {
    needs(m, free, part_of(of.part), n) && !given_on(root, way_of(of.way@), n)
}

/// Whether some names are those that some part of a root lacks.
pub open spec fn are_lacked(
    m: means::Module,
    free: Map<Seq<char>, ISet<formal::Name>>,
    root: part::Part,
    all: Seq<Found<'_>>,
    names: Seq<Name<'_>>,
) -> bool {
    forall|n: formal::Name| #[trigger]
        holds(names, n) <==> exists|k: int|
            0 <= k < all.len() && lacks(m, free, root, #[trigger] all[k], n)
}

/// One more name, and the others.
proof fn lemma_more(of: Seq<Name<'_>>, one: Name<'_>)
    ensures
        forall|n: formal::Name| #[trigger]
            holds(of.push(one), n) <==> holds(of, n) || n == name_of(one),
{
    let all = of.push(one);
    assert forall|n: formal::Name| #[trigger]
        holds(all, n) <==> holds(of, n) || n == name_of(one) by {
        if holds(of, n) {
            let k = choose|k: int| 0 <= k < of.len() && name_of(#[trigger] of[k]) == n;
            assert(all[k] == of[k]);
        }
        assert(all[of.len() as int] == one);
        if holds(all, n) {
            let k = choose|k: int| 0 <= k < all.len() && name_of(#[trigger] all[k]) == n;
            if k < of.len() {
                assert(of[k] == all[k]);
            }
        }
    }
}

/// What a plan's own list holds is what its name leads to.
pub(crate) proof fn lemma_by_name(plans: Vec<(String, Plan)>, free: Seq<Vec<Name<'_>>>, j: int)
    requires
        each_once(first_names(named_plans_of(plans))),
        0 <= j < plans@.len(),
    ensures
        named(named_plans_of(plans)).contains_key(plans@[j].0@),
        forall|n: formal::Name| #[trigger]
            by_name(plans, free)[plans@[j].0@].contains(n) <==> holds(free[j]@, n),
{
    crate::rules::lemma_has(named_plans_of(plans), plans@[j].0@, j);
    assert forall|n: formal::Name| #[trigger]
        by_name(plans, free)[plans@[j].0@].contains(n) <==> holds(free[j]@, n) by {
        if by_name(plans, free)[plans@[j].0@].contains(n) {
            let i = choose|i: int|
                0 <= i < plans@.len() && (#[trigger] plans@[i]).0@ == plans@[j].0@ && holds(
                    free[i]@,
                    n,
                );
            lemma_same_name(plans, i, j);
        }
    }
}

} // verus!

/// Adds those of some names that nothing on a way gives.
#[verus_spec(
    ensures
        forall|n: formal::Name| #[trigger] holds(final(to)@, n)
            <==> holds(old(to)@, n) || (holds(names@, n) && !given_on(part_of(root), way_of(way@), n)),
)]
fn add_not_given<'a>(
    to: &mut Vec<Name<'a>>,
    names: &Vec<Name<'a>>,
    root: Part<'a>,
    way: &Vec<usize>,
) {
    let mut i: usize = 0;
    proof! { assert(names@.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|n: formal::Name| #[trigger] holds(to@, n)
                <==> holds(old(to)@, n) || (holds(names@.take(i as int), n) && !given_on(part_of(root), way_of(way@), n)),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        proof! {
            assert(names@.take(i + 1) =~= names@.take(i as int).push(names@[i as int]));
            lemma_more(names@.take(i as int), names@[i as int]);
            lemma_more(to@, names@[i as int]);
        }
        if !is_given(root, way, names[i]) {
            to.push(names[i]);
        }
        i += 1;
    }
    proof! { assert(names@.take(names@.len() as int) =~= names@); }
}

/// Adds the names that a part of a root lacks.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    with Ghost(formal_m): Ghost<means::Module>
    requires
        each_once(first_names(named_plans_of(*plans))),
        formal_m.plans == named(named_plans_of(*plans)),
        formal_m.once == names_of(*once).to_set(),
        free@.len() == plans@.len(),
        forall|name: Seq<char>| part_of(found.part) == #[trigger] ref_to(name) ==> formal_m.plans.contains_key(name),
    ensures
        forall|n: formal::Name| #[trigger] holds(final(names)@, n)
            <==> holds(old(names)@, n) || lacks(formal_m, by_name(*plans, free@), part_of(root), *found, n),
)]
pub(crate) fn add_lacked<'a>(
    names: &mut Vec<Name<'a>>,
    plans: &Vec<(String, Plan)>,
    once: &Vec<String>,
    free: &Vec<Vec<Name<'a>>>,
    root: Part<'a>,
    found: &Found<'a>,
) {
    proof! { lemma_no_ref(part_of(found.part)); }
    if let Some(n) = named_by(found.part) {
        proof! { lemma_more(names@, n); }
        if !is_given(root, &found.way, n) {
            names.push(n);
        }
    } else if let Some(name) = plan_named(found.part) {
        proof! {
            assert(part_of(found.part) == ref_to(name@));
            let j = lemma_number(formal_m, *plans, name@);
        }
        if !is_among(once, name) {
            if let Some(j) = number_of(plans, name) {
                add_not_given(names, &free[j], root, &found.way);
                proof! { lemma_by_name(*plans, free@, j as int); }
            }
        }
    }
}

verus! {

/// A part that names no plan is no `ref`.
proof fn lemma_no_ref(of: part::Part)
    ensures
        (forall|name: Seq<char>| of != #[trigger] ref_to(name)) ==> !(of matches part::Part::Plan(
            means::Plan::Ref { .. },
        )),
{
    if let part::Part::Plan(means::Plan::Ref { plan }) = of {
        assert(of == ref_to(plan));
    }
}

} // verus!

/// The names that some part of a root lacks.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with Ghost(formal_m): Ghost<means::Module>
    requires
        each_once(first_names(named_plans_of(*plans))),
        formal_m.plans == named(named_plans_of(*plans)),
        formal_m.once == names_of(*once).to_set(),
        free@.len() == plans@.len(),
        forall|name: Seq<char>| #[trigger] refers(all@, name) ==> formal_m.plans.contains_key(name),
    ensures
        are_lacked(formal_m, by_name(*plans, free@), part_of(root), all@, r@),
)]
pub(crate) fn lacked<'a>(
    plans: &Vec<(String, Plan)>,
    once: &Vec<String>,
    free: &Vec<Vec<Name<'a>>>,
    root: Part<'a>,
    all: &Vec<Found<'a>>,
) -> Vec<Name<'a>> {
    let mut names: Vec<Name<'a>> = Vec::new();
    let mut k: usize = 0;
    proof_decl! { let ghost map = by_name(*plans, free@); }
    proof! {
        reveal(first_lack);
        assert(all@.take(0) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= all@.len(),
            each_once(first_names(named_plans_of(*plans))),
            formal_m.plans == named(named_plans_of(*plans)),
            formal_m.once == names_of(*once).to_set(),
            map == by_name(*plans, free@),
            free@.len() == plans@.len(),
            forall|name: Seq<char>| #[trigger] refers(all@, name) ==> formal_m.plans.contains_key(name),
            first_lack(formal_m, map, part_of(root), all@, k as int, names@),
        decreases all@.len() - k,
    ))]
    while k < all.len() {
        proof_decl! { let ghost was = names@; }
        proof! {
            assert forall|name: Seq<char>| part_of(all@[k as int].part) == #[trigger] ref_to(name)
                implies formal_m.plans.contains_key(name) by {
                assert(refers(all@, name));
            }
        }
        proof_with! { Ghost(formal_m) }
        add_lacked(&mut names, plans, once, free, root, &all[k]);
        proof! { lemma_one_more(formal_m, map, part_of(root), all@, k as int, was, names@); }
        k += 1;
    }
    proof! {
        reveal(first_lack);
        assert(all@.take(all@.len() as int) =~= all@);
    }
    names
}

verus! {

/// Whether some names are those that the first of some parts lack.
#[verifier::opaque]
pub open spec fn first_lack(
    m: means::Module,
    free: Map<Seq<char>, ISet<formal::Name>>,
    root: part::Part,
    all: Seq<Found<'_>>,
    many: int,
    names: Seq<Name<'_>>,
) -> bool {
    are_lacked(m, free, root, all.take(many), names)
}

/// One more part, with the names it lacks.
proof fn lemma_one_more(
    m: means::Module,
    free: Map<Seq<char>, ISet<formal::Name>>,
    root: part::Part,
    all: Seq<Found<'_>>,
    k: int,
    was: Seq<Name<'_>>,
    names: Seq<Name<'_>>,
)
    requires
        0 <= k < all.len(),
        first_lack(m, free, root, all, k, was),
        forall|n: formal::Name| #[trigger]
            holds(names, n) <==> holds(was, n) || lacks(m, free, root, all[k], n),
    ensures
        first_lack(m, free, root, all, k + 1, names),
{
    reveal(first_lack);
    let (less, more) = (all.take(k), all.take(k + 1));
    assert forall|n: formal::Name| #[trigger]
        holds(names, n) <==> exists|l: int|
            0 <= l < more.len() && lacks(m, free, root, #[trigger] more[l], n) by {
        if holds(was, n) {
            let l = choose|l: int|
                0 <= l < less.len() && lacks(m, free, root, #[trigger] less[l], n);
            assert(more[l] == less[l]);
        }
        assert(more[k] == all[k]);
        if exists|l: int| 0 <= l < more.len() && lacks(m, free, root, #[trigger] more[l], n) {
            let l = choose|l: int|
                0 <= l < more.len() && lacks(m, free, root, #[trigger] more[l], n);
            if l < k {
                assert(less[l] == more[l]);
                assert(holds(was, n));
            }
        }
    }
}

} // verus!

verus! {

/// Whether a list holds just the names that its plan's parts lack.
#[verifier::opaque]
pub open spec fn settled(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    free: Seq<Vec<Name<'_>>>,
    all: Seq<Vec<Found<'_>>>,
    i: int,
) -> bool {
    are_lacked(m, by_name(plans, free), plan_roots(plans)[i], all[i]@, free[i]@)
}

/// Whether each list holds only names that any others would hold too.
#[verifier::opaque]
pub open spec fn least(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    free: Seq<Vec<Name<'_>>>,
) -> bool {
    forall|other: Map<Seq<char>, ISet<formal::Name>>, i: int, n: formal::Name|
        #![trigger is_free(m, other), holds(free[i]@, n)]
        is_free(m, other) && 0 <= i < free.len() && holds(free[i]@, n)
            ==> other[plans@[i].0@].contains(n)
}

/// What some parts lack does not change with the list of a plan that none of
/// them names.
proof fn lemma_frame(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    was: Seq<Vec<Name<'_>>>,
    now: Seq<Vec<Name<'_>>>,
    i: int,
    root: part::Part,
    all: Seq<Found<'_>>,
    names: Seq<Name<'_>>,
)
    requires
        each_once(first_names(named_plans_of(plans))),
        m.plans == named(named_plans_of(plans)),
        was.len() == now.len() == plans@.len(),
        0 <= i < was.len(),
        forall|j: int| 0 <= j < was.len() && j != i ==> was[j] == now[j],
        !refers(all, plans@[i].0@),
        forall|name: Seq<char>| #[trigger] refers(all, name) ==> m.plans.contains_key(name),
        are_lacked(m, by_name(plans, was), root, all, names),
    ensures
        are_lacked(m, by_name(plans, now), root, all, names),
{
    let (a, b) = (by_name(plans, was), by_name(plans, now));
    assert forall|k: int, n: formal::Name| 0 <= k < all.len() implies lacks(
        m,
        a,
        root,
        #[trigger] all[k],
        n,
    ) == #[trigger] lacks(m, b, root, all[k], n) by {
        if let part::Part::Plan(means::Plan::Ref { plan }) = part_of(all[k].part) {
            assert(part_of(all[k].part) == ref_to(plan));
            assert(refers(all, plan));
            let j = lemma_number(m, plans, plan);
            lemma_by_name(plans, was, j);
            lemma_by_name(plans, now, j);
            assert(a[plan].contains(n) == b[plan].contains(n));
        }
    }
    assert forall|n: formal::Name| #[trigger]
        holds(names, n) <==> exists|k: int|
            0 <= k < all.len() && lacks(m, b, root, #[trigger] all[k], n) by {
        if holds(names, n) {
            let k = choose|k: int| 0 <= k < all.len() && lacks(m, a, root, #[trigger] all[k], n);
            assert(lacks(m, b, root, all[k], n));
        }
        if exists|k: int| 0 <= k < all.len() && lacks(m, b, root, #[trigger] all[k], n) {
            let k = choose|k: int| 0 <= k < all.len() && lacks(m, b, root, #[trigger] all[k], n);
            assert(lacks(m, a, root, all[k], n));
        }
    }
}

/// Whether some lists hold what a plan's parts lack, any others that do hold
/// it too.
proof fn lemma_least(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    was: Seq<Vec<Name<'_>>>,
    now: Seq<Vec<Name<'_>>>,
    i: int,
    all: Seq<Vec<Found<'_>>>,
)
    requires
        each_once(first_names(named_plans_of(plans))),
        m.plans == named(named_plans_of(plans)),
        gathered(plan_roots(plans), all),
        was.len() == now.len() == plans@.len(),
        0 <= i < was.len(),
        forall|j: int| 0 <= j < was.len() && j != i ==> was[j] == now[j],
        forall|name: Seq<char>| #[trigger] refers(all[i]@, name) ==> m.plans.contains_key(name),
        least(m, plans, was),
        are_lacked(m, by_name(plans, was), plan_roots(plans)[i], all[i]@, now[i]@),
    ensures
        least(m, plans, now),
{
    reveal(least);
    let root = plan_roots(plans)[i];
    assert forall|other: Map<Seq<char>, ISet<formal::Name>>, j: int, n: formal::Name|
        #![trigger is_free(m, other), holds(now[j]@, n)]
        is_free(m, other) && 0 <= j < now.len() && holds(
            now[j]@,
            n,
        ) implies other[plans@[j].0@].contains(n) by {
        if j != i {
            assert(holds(was[j]@, n));
        } else {
            let k = choose|k: int|
                0 <= k < all[i]@.len() && lacks(
                    m,
                    by_name(plans, was),
                    root,
                    #[trigger] all[i]@[k],
                    n,
                );
            let of = part_of(all[i]@[k].part);
            let place = At { plan: plans@[i].0@, way: way_of(all[i]@[k].way@) };
            lemma_at(m, plans, i, place.way);
            assert(all[i]@[k].is_at(root));
            assert(at(m, place) == Some(of));
            if formal::named(of) != Some(n) {
                let plan = of->Plan_0->Ref_plan;
                assert(of == ref_to(plan));
                assert(refers(all[i]@, plan));
                let l = lemma_number(m, plans, plan);
                lemma_by_name(plans, was, l);
                assert(holds(was[l]@, n));
                assert(other[plan].contains(n));
            }
            assert(needs(m, other, of, n));
            assert(other[place.plan].contains(n));
        }
    }
}

/// Lists that hold just what their plans' parts lack are the free names.
proof fn lemma_is_free(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    free: Seq<Vec<Name<'_>>>,
    all: Seq<Vec<Found<'_>>>,
)
    requires
        each_once(first_names(named_plans_of(plans))),
        m.plans == named(named_plans_of(plans)),
        gathered(plan_roots(plans), all),
        free.len() == plans@.len(),
        forall|i: int| 0 <= i < free.len() ==> #[trigger] settled(m, plans, free, all, i),
    ensures
        is_free(m, by_name(plans, free)),
{
    let map = by_name(plans, free);
    assert forall|place: At, n: formal::Name|
        #![trigger at(m, place), map[place.plan].contains(n)]
        match at(m, place) {
            Some(of) => needs(m, map, of, n) && !given_on(
                part::Part::Plan(m.plans[place.plan]),
                place.way,
                n,
            ) ==> map[place.plan].contains(n),
            None => true,
        } by {
        if let Some(of) = at(m, place) {
            let i = lemma_number(m, plans, place.plan);
            lemma_at(m, plans, i, place.way);
            lemma_by_name(plans, free, i);
            assert(settled(m, plans, free, all, i));
            reveal(settled);
            assert(has(all[i]@, place.way));
            let k = choose|k: int|
                0 <= k < all[i]@.len() && way_of((#[trigger] all[i]@[k]).way@) == place.way;
            assert(all[i]@[k].is_at(plan_roots(plans)[i]));
            if needs(m, map, of, n) && !given_on(
                part::Part::Plan(m.plans[place.plan]),
                place.way,
                n,
            ) {
                assert(lacks(m, map, plan_roots(plans)[i], all[i]@[k], n));
                assert(holds(free[i]@, n));
            }
        }
    }
}

/// Whether every plan that some parts name is there.
pub open spec fn refs_are_there(m: means::Module, all: Seq<Vec<Found<'_>>>) -> bool {
    forall|i: int, name: Seq<char>|
        0 <= i < all.len() && #[trigger] refers(all[i]@, name) ==> m.plans.contains_key(name)
}

/// Where an order has a plan after those it names, it is not one of them, nor
/// does any before it name it.
proof fn lemma_not_named(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    all: Seq<Vec<Found<'_>>>,
    refs: Seq<Vec<usize>>,
    order: Seq<usize>,
    p: int,
    q: int,
)
    requires
        each_once(first_names(named_plans_of(plans))),
        refs.len() == plans@.len(),
        forall|i: int| 0 <= i < plans@.len() ==> are_refs(plans@, all[i]@, (#[trigger] refs[i])@),
        is_order(refs, order),
        0 <= q <= p < order.len(),
    ensures
        !refers(all[order[q] as int]@, plans@[order[p] as int].0@),
{
    let (i, j) = (order[q] as int, order[p] as int);
    if refers(all[i]@, plans@[j].0@) {
        assert(are_refs(plans@, all[i]@, refs[i]@));
        let k = choose|k: int|
            0 <= k < refs[i]@.len() && plans@[(#[trigger] refs[i]@[k]) as int].0@ == plans@[j].0@;
        lemma_same_name(plans, refs[i]@[k] as int, j);
        assert(after(refs, order[q] as int, order.take(q)));
        assert(order.take(q).contains(refs[i]@[k]));
        let b = choose|b: int| 0 <= b < q && order.take(q)[b] == refs[i]@[k];
        assert(order[b] == order[p]);
    }
}

} // verus!

/// The names that each plan reads and does not give itself.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with Ghost(m): Ghost<means::Module>, Ghost(refs): Ghost<Seq<Vec<usize>>>
    requires
        each_once(first_names(named_plans_of(*plans))),
        m.plans == named(named_plans_of(*plans)),
        m.once == names_of(*once).to_set(),
        gathered(plan_roots(*plans), all@),
        refs_are_there(m, all@),
        refs.len() == plans@.len(),
        forall|i: int| 0 <= i < plans@.len() ==> are_refs(plans@, all@[i]@, (#[trigger] refs[i])@),
        is_order(refs, order@),
        order@.len() == refs.len(),
        forall|i: int| 0 <= i < refs.len() ==> order@.contains(#[trigger] (i as usize)),
    ensures
        r@.len() == plans@.len(),
        is_free(m, by_name(*plans, r@)),
        least(m, *plans, r@),
)]
pub(crate) fn free<'a>(
    plans: &'a Vec<(String, Plan)>,
    once: &Vec<String>,
    all: &Vec<Vec<Found<'a>>>,
    order: &Vec<usize>,
) -> Vec<Vec<Name<'a>>> {
    let mut free: Vec<Vec<Name<'a>>> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            free@.len() <= plans@.len(),
            forall|i: int| 0 <= i < free@.len() ==> (#[trigger] free@[i])@.len() == 0,
        decreases plans@.len() - free@.len(),
    ))]
    while free.len() < plans.len() {
        free.push(Vec::new());
    }
    proof! {
        reveal(least);
        assert forall|i: int, n: formal::Name| 0 <= i < free@.len() implies !#[trigger] holds(free@[i]@, n) by {}
    }
    let mut p: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            p <= order@.len(),
            each_once(first_names(named_plans_of(*plans))),
            m.plans == named(named_plans_of(*plans)),
            m.once == names_of(*once).to_set(),
            gathered(plan_roots(*plans), all@),
            refs_are_there(m, all@),
            refs.len() == plans@.len(),
            forall|i: int| 0 <= i < plans@.len() ==> are_refs(plans@, all@[i]@, (#[trigger] refs[i])@),
            is_order(refs, order@),
            free@.len() == plans@.len(),
            least(m, *plans, free@),
            forall|q: int| 0 <= q < p ==> settled(m, *plans, free@, all@, (#[trigger] order@[q]) as int),
        decreases order@.len() - p,
    ))]
    while p < order.len() {
        let i = order[p];
        proof_decl! { let ghost was = free@; }
        proof! {
            assert(order@[p as int] < refs.len());
            assert(plan_roots(*plans)[i as int] == part_of(Part::Plan(&plans@[i as int].1)));
            assert forall|name: Seq<char>| #[trigger] refers(all@[i as int]@, name) implies m.plans.contains_key(name) by {}
        }
        proof_with! { Ghost(m) }
        let own = lacked(plans, once, &free, Part::Plan(&plans[i].1), &all[i]);
        free.set(i, own);
        proof! {
            lemma_least(m, *plans, was, free@, i as int, all@);
            assert forall|q: int| 0 <= q < p + 1 implies settled(m, *plans, free@, all@, (#[trigger] order@[q]) as int) by {
                let j = order@[q] as int;
                assert(order@[q] < refs.len());
                lemma_not_named(m, *plans, all@, refs, order@, p as int, q);
                reveal(settled);
                if q < p {
                    assert(j != i);
                    assert(settled(m, *plans, was, all@, j));
                }
                lemma_frame(m, *plans, was, free@, i as int, plan_roots(*plans)[j], all@[j]@, free@[j]@);
            }
        }
        p += 1;
    }
    proof! {
        assert forall|i: int| 0 <= i < free@.len() implies #[trigger] settled(m, *plans, free@, all@, i) by {
            assert(plans@.len() == plans.len());
            assert(order@.contains(i as usize));
            let q = choose|q: int| 0 <= q < order@.len() && order@[q] == i as usize;
            assert(order@[q] as int == i);
        }
        lemma_is_free(m, *plans, free@, all@);
    }
    free
}
