//! Which plans refer to which, and that none refers to itself, directly or
//! not.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{each_once, is_height, no_plan_refers_to_itself};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{self as formal, At, at, part_at};

#[cfg(verus_keep_ghost)]
use crate::gathered::{gathered, lemma_at, lemma_number, plan_roots};
use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::order::{after, in_reach, is_order, rises};
use crate::part::Part;
#[cfg(verus_keep_ghost)]
use crate::part::part_of;
#[cfg(verus_keep_ghost)]
use crate::rules::{first_names, lemma_named};
#[cfg(verus_keep_ghost)]
use crate::view::*;
use crate::walk::Found;
#[cfg(verus_keep_ghost)]
use crate::walk::{has, way_of};

/// The plan a part names.
#[verus_spec(r =>
    ensures
        match r {
            Some(name) => part_of(of) == ref_to(name@),
            None => forall|name: Seq<char>| part_of(of) != #[trigger] ref_to(name),
        },
)]
pub(crate) fn plan_named(of: Part<'_>) -> Option<&String> {
    match of {
        Part::Plan(of) => match of {
            Plan::Ref { plan } => Some(plan),
            _ => None,
        },
        _ => None,
    }
}

/// The number of the plan with a name.
#[verus_spec(r =>
    ensures
        match r {
            Some(i) => i < plans@.len() && plans@[i as int].0@ == name@,
            None => forall|i: int| 0 <= i < plans@.len() ==> (#[trigger] plans@[i]).0@ != name@,
        },
)]
pub(crate) fn number_of(plans: &Vec<(String, Plan)>, name: &str) -> Option<usize> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= plans@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] plans@[k]).0@ != name@,
        decreases plans@.len() - i,
    ))]
    while i < plans.len() {
        if plans[i].0.as_str() == name {
            return Some(i);
        }
        i += 1;
    }
    None
}

verus! {

/// "A named plan of the module."
pub open spec fn ref_to(name: Seq<char>) -> formal::Part {
    formal::Part::Plan(means::Plan::Ref { plan: name })
}

/// Whether one of some parts names a plan.
pub open spec fn refers(all: Seq<Found<'_>>, name: Seq<char>) -> bool {
    exists|k: int| 0 <= k < all.len() && part_of((#[trigger] all[k]).part) == ref_to(name)
}

/// Whether some numbers are those of the plans that some parts name.
pub open spec fn are_refs(
    plans: Seq<(String, Plan)>,
    all: Seq<Found<'_>>,
    refs: Seq<usize>,
) -> bool {
    &&& forall|q: int|
        0 <= q < refs.len() ==> (#[trigger] refs[q]) < plans.len() && refers(
            all,
            plans[refs[q] as int].0@,
        )
    &&& forall|j: int|
        0 <= j < plans.len() && refers(all, (#[trigger] plans[j]).0@) ==> exists|q: int|
            0 <= q < refs.len() && plans[(#[trigger] refs[q]) as int].0@ == plans[j].0@
}

} // verus!

/// The plans that some parts name.
#[verus_spec(r =>
    ensures
        are_refs(plans@, all@, r@),
)]
fn refs_of(plans: &Vec<(String, Plan)>, all: &Vec<Found<'_>>) -> Vec<usize> {
    let mut refs: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= all@.len(),
            forall|q: int| 0 <= q < refs@.len() ==> (#[trigger] refs@[q]) < plans@.len()
                && refers(all@, plans@[refs@[q] as int].0@),
            forall|l: int, j: int| 0 <= l < k && 0 <= j < plans@.len()
                && part_of((#[trigger] all@[l]).part) == ref_to((#[trigger] plans@[j]).0@)
                ==> exists|q: int| 0 <= q < refs@.len() && plans@[(#[trigger] refs@[q]) as int].0@ == plans@[j].0@,
        decreases all@.len() - k,
    ))]
    while k < all.len() {
        proof_decl! { let ghost was = refs@; }
        if let Some(name) = plan_named(all[k].part) {
            if let Some(j) = number_of(plans, name) {
                refs.push(j);
                proof! { assert(refs@[was.len() as int] == j); }
            }
        }
        proof! {
            assert forall|l: int, j: int| 0 <= l < k + 1 && 0 <= j < plans@.len()
                && part_of((#[trigger] all@[l]).part) == ref_to((#[trigger] plans@[j]).0@)
                implies exists|q: int| 0 <= q < refs@.len() && plans@[(#[trigger] refs@[q]) as int].0@ == plans@[j].0@ by {
                if l < k {
                    let q = choose|q: int| 0 <= q < was.len() && plans@[(#[trigger] was[q]) as int].0@ == plans@[j].0@;
                    assert(refs@[q] == was[q]);
                } else {
                    let to = ref_to(plans@[j].0@);
                    assert(to->Plan_0->Ref_plan == plans@[j].0@);
                }
            }
        }
        k += 1;
    }
    refs
}

/// The plans that each plan names.
#[verus_spec(r =>
    requires
        all@.len() == plans@.len(),
    ensures
        r@.len() == plans@.len(),
        in_reach(r@),
        forall|i: int| 0 <= i < plans@.len() ==> are_refs(plans@, all@[i]@, (#[trigger] r@[i])@),
)]
pub(crate) fn refs(plans: &Vec<(String, Plan)>, all: &Vec<Vec<Found<'_>>>) -> Vec<Vec<usize>> {
    let mut each: Vec<Vec<usize>> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= plans@.len() == all@.len(),
            each@.len() == i,
            forall|j: int| 0 <= j < i ==> are_refs(plans@, all@[j]@, (#[trigger] each@[j])@),
        decreases plans@.len() - i,
    ))]
    while i < plans.len() {
        each.push(refs_of(plans, &all[i]));
        i += 1;
    }
    each
}

verus! {

/// Which plan names another at a place.
proof fn lemma_refers(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    all: Seq<Vec<Found<'_>>>,
    place: At,
    plan: Seq<char>,
) -> (i: int)
    requires
        m.plans == named(named_plans_of(plans)),
        each_once(first_names(named_plans_of(plans))),
        gathered(plan_roots(plans), all),
        at(m, place) == Some(ref_to(plan)),
    ensures
        0 <= i < plans@.len(),
        plans@[i].0@ == place.plan,
        refers(all[i]@, plan),
{
    let i = lemma_number(m, plans, place.plan);
    lemma_at(m, plans, i, place.way);
    assert(has(all[i]@, place.way));
    let k = choose|k: int|
        0 <= k < all[i]@.len() && way_of((#[trigger] all[i]@[k]).way@) == place.way;
    assert(all[i]@[k].is_at(plan_roots(plans)[i]));
    assert(part_of(all[i]@[k].part) == ref_to(plan));
    i
}

/// The place of a number in an order.
spec fn place_of(order: Seq<usize>, i: int) -> int {
    choose|p: int| 0 <= p < order.len() && #[trigger] order[p] == i
}

/// Where one of some refers to another, that one stands before it.
proof fn lemma_earlier(refs: Seq<Vec<usize>>, order: Seq<usize>, i: int, q: int)
    requires
        is_order(refs, order),
        order.contains(i as usize),
        0 <= i < refs.len() <= usize::MAX,
        0 <= q < refs[i]@.len(),
    ensures
        0 <= place_of(order, refs[i]@[q] as int) < place_of(order, i) < order.len(),
{
    let at = choose|p: int| 0 <= p < order.len() && order[p] == i as usize;
    assert(order[at] == i);
    let p = place_of(order, i);
    assert(after(refs, order[p] as int, order.take(p)));
    assert(order.take(p).contains(refs[i]@[q]));
    let b = choose|b: int| 0 <= b < p && order.take(p)[b] == refs[i]@[q];
    assert(order[b] == refs[i]@[q]);
    let c = place_of(order, refs[i]@[q] as int);
    assert(order[c] == order[b]);
}

/// The number of the plan with a name.
spec fn number(plans: Seq<(String, Plan)>, name: Seq<char>) -> int {
    choose|i: int| 0 <= i < plans.len() && (#[trigger] plans[i]).0@ == name
}

/// It is the only one with it.
proof fn lemma_its_number(plans: Vec<(String, Plan)>, i: int)
    requires
        each_once(first_names(named_plans_of(plans))),
        0 <= i < plans@.len(),
    ensures
        number(plans@, plans@[i].0@) == i,
{
    let name = plans@[i].0@;
    assert(plans@[i].0@ == name);
    lemma_same_name(plans, i, number(plans@, name));
}

/// Where the plans have an order, each has a height: its place.
pub(crate) proof fn lemma_heights(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    all: Seq<Vec<Found<'_>>>,
    refs: Seq<Vec<usize>>,
    order: Seq<usize>,
)
    requires
        m.plans == named(named_plans_of(plans)),
        each_once(first_names(named_plans_of(plans))),
        gathered(plan_roots(plans), all),
        refs.len() == plans@.len() <= usize::MAX,
        forall|i: int| 0 <= i < plans@.len() ==> are_refs(plans@, all[i]@, (#[trigger] refs[i])@),
        forall|i: int, name: Seq<char>|
            0 <= i < plans@.len() && #[trigger] refers(all[i]@, name) ==> m.plans.contains_key(
                name,
            ),
        is_order(refs, order),
        order.len() == refs.len(),
        forall|i: int| 0 <= i < refs.len() ==> order.contains(#[trigger] (i as usize)),
    ensures
        no_plan_refers_to_itself(m),
{
    let height = Map::new(
        m.plans.dom(),
        |name: Seq<char>| place_of(order, number(plans@, name)) as nat,
    );
    assert(m.plans.dom().len() == order.len()) by {
        lemma_named(named_plans_of(plans));
    }
    assert forall|name: Seq<char>| #[trigger] m.plans.contains_key(name) implies height[name]
        < m.plans.dom().len() by {
        let i = lemma_number(m, plans, name);
        lemma_its_number(plans, i);
        assert(order.contains(i as usize));
        let p = choose|p: int| 0 <= p < order.len() && order[p] == i as usize;
        assert(order[p] == i);
    }
    assert forall|place: At, plan: Seq<char>| #[trigger]
        at(m, place) == Some(#[trigger] ref_to(plan)) implies height[plan] < height[place.plan] by {
        let i = lemma_refers(m, plans, all, place, plan);
        let j = lemma_number(m, plans, plan);
        lemma_its_number(plans, i);
        lemma_its_number(plans, j);
        assert(m.plans.contains_key(place.plan)) by {
            lemma_at(m, plans, i, place.way);
        }
        assert(refers(all[i]@, plans@[j].0@));
        assert(are_refs(plans@, all[i]@, refs[i]@));
        let q = choose|q: int|
            0 <= q < refs[i]@.len() && plans@[(#[trigger] refs[i]@[q]) as int].0@ == plans@[j].0@;
        lemma_same_name(plans, j, refs[i]@[q] as int);
        assert(order.contains(i as usize));
        lemma_earlier(refs, order, i, q);
    }
    assert forall|place: At| #[trigger]
        at(m, place) matches Some(formal::Part::Plan(means::Plan::Ref { plan })) ==> height[plan]
            < height[place.plan] by {
        if let Some(formal::Part::Plan(means::Plan::Ref { plan })) = at(m, place) {
            assert(at(m, place) == Some(ref_to(plan)));
        }
    }
    assert(is_height(m, height));
}

/// Two plans with one name are one.
pub(crate) proof fn lemma_same_name(plans: Vec<(String, Plan)>, i: int, j: int)
    requires
        each_once(first_names(named_plans_of(plans))),
        0 <= i < plans@.len(),
        0 <= j < plans@.len(),
        plans@[i].0@ == plans@[j].0@,
    ensures
        i == j,
{
    reveal(each_once);
    let names = first_names(named_plans_of(plans));
    assert(names[i] == names[j]);
}

/// Where the plans have none, they have no heights.
pub(crate) proof fn lemma_no_heights(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    all: Seq<Vec<Found<'_>>>,
    refs: Seq<Vec<usize>>,
)
    requires
        m.plans == named(named_plans_of(plans)),
        each_once(first_names(named_plans_of(plans))),
        gathered(plan_roots(plans), all),
        refs.len() == plans@.len(),
        forall|i: int| 0 <= i < plans@.len() ==> are_refs(plans@, all[i]@, (#[trigger] refs[i])@),
        forall|height: spec_fn(int) -> nat| !#[trigger] rises(refs, height),
    ensures
        !no_plan_refers_to_itself(m),
{
    if no_plan_refers_to_itself(m) {
        let height = choose|height: Map<Seq<char>, nat>| #[trigger] is_height(m, height);
        let by_number = |i: int| height[plans@[i].0@];
        assert forall|i: int, k: int|
            0 <= i < refs.len() && 0 <= k < refs[i]@.len() implies by_number(
            (#[trigger] refs[i]@[k]) as int,
        ) < by_number(i) by {
            assert(are_refs(plans@, all[i]@, refs[i]@));
            let name = plans@[refs[i]@[k] as int].0@;
            assert(refers(all[i]@, name));
            let l = choose|l: int|
                0 <= l < all[i]@.len() && part_of((#[trigger] all[i]@[l]).part) == ref_to(name);
            assert(all[i]@[l].is_at(plan_roots(plans)[i]));
            let way = way_of(all[i]@[l].way@);
            lemma_at(m, plans, i, way);
            assert(at(m, At { plan: plans@[i].0@, way }) == Some(ref_to(name)));
        }
        assert(rises(refs, by_number));
    }
}

} // verus!
