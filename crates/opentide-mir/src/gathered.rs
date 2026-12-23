//! Every part of a module, by the plan it is in, and of the alert level, by the
//! term it is in.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{alert_parts, holds_part};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{self as formal, At, Parts, at, part_at};

use crate::module::*;
use crate::part::{Own, Part, parts_of_alert};
#[cfg(verus_keep_ghost)]
use crate::part::{owns, part_of};
#[cfg(verus_keep_ghost)]
use crate::rules::{first_names, lemma_named};
#[cfg(verus_keep_ghost)]
use crate::view::*;
use crate::walk::{Found, all_parts};
#[cfg(verus_keep_ghost)]
use crate::walk::{all_there, has, has_all, way_of};

verus! {

/// The roots that a module's plans are.
pub open spec fn plan_roots(plans: Vec<(String, Plan)>) -> Seq<formal::Part> {
    Seq::new(
        plans@.len(),
        |i: int| formal::Part::Plan(named_plans_of(plans)[i].1),
    )
}

/// Those that the terms of the alert level are.
pub open spec fn alert_roots(of: Parts) -> Seq<formal::Part> {
    Seq::new(of.len(), |i: int| of[i].0)
}

/// Whether each list has every part of the root with its number, and no other.
pub open spec fn gathered(roots: Seq<formal::Part>, all: Seq<Vec<Found<'_>>>) -> bool {
    &&& all.len() == roots.len()
    &&& forall|i: int|
        0 <= i < roots.len() ==> all_there(roots[i], (#[trigger] all[i])@) && has_all(
            roots[i],
            all[i]@,
        )
}

/// Whether a part is in one of the lists.
pub open spec fn among(all: Seq<Vec<Found<'_>>>, of: formal::Part) -> bool {
    exists|i: int, k: int|
        0 <= i < all.len() && 0 <= k < all[i]@.len() && part_of((#[trigger] all[i]@[k]).part) == of
}

/// A part is in one of the lists exactly when a way leads to it.
pub(crate) proof fn lemma_among(
    roots: Seq<formal::Part>,
    all: Seq<Vec<Found<'_>>>,
    of: formal::Part,
)
    requires
        gathered(roots, all),
    ensures
        among(all, of) <==> exists|i: int, way: formal::Way|
            0 <= i < roots.len() && #[trigger] part_at(roots[i], way) == Some(of),
{
    if among(all, of) {
        let (i, k) = choose|i: int, k: int|
            0 <= i < all.len() && 0 <= k < all[i]@.len() && part_of((#[trigger] all[i]@[k]).part)
                == of;
        assert(all[i]@[k].is_at(roots[i]));
        assert(part_at(roots[i], way_of(all[i]@[k].way@)) == Some(of));
    }
    if exists|i: int, way: formal::Way|
        0 <= i < roots.len() && #[trigger] part_at(roots[i], way) == Some(of) {
        let (i, way) = choose|i: int, way: formal::Way|
            0 <= i < roots.len() && #[trigger] part_at(roots[i], way) == Some(of);
        assert(has(all[i]@, way));
        let k = choose|k: int| 0 <= k < all[i]@.len() && way_of((#[trigger] all[i]@[k]).way@) == way;
        assert(all[i]@[k].is_at(roots[i]));
    }
}

/// A place in a module is a way in the plan with its name.
pub(crate) proof fn lemma_at(m: means::Module, plans: Vec<(String, Plan)>, i: int, way: formal::Way)
    requires
        m.plans == named(named_plans_of(plans)),
        opentide_semantics::formed::each_once(first_names(named_plans_of(plans))),
        0 <= i < plans@.len(),
    ensures
        at(m, At { plan: plans@[i].0@, way }) == part_at(plan_roots(plans)[i], way),
        m.plans[plans@[i].0@] == named_plans_of(plans)[i].1,
        m.plans.contains_key(plans@[i].0@),
{
    lemma_named(named_plans_of(plans));
    assert(named_plans_of(plans)[i].0 == plans@[i].0@);
}

/// The number of a plan that a module has.
pub(crate) proof fn lemma_number(m: means::Module, plans: Vec<(String, Plan)>, name: Seq<char>) -> (i:
    int)
    requires
        m.plans == named(named_plans_of(plans)),
        opentide_semantics::formed::each_once(first_names(named_plans_of(plans))),
        m.plans.contains_key(name),
    ensures
        0 <= i < plans@.len(),
        plans@[i].0@ == name,
{
    lemma_named(named_plans_of(plans));
    let all = named_plans_of(plans);
    let i = choose|i: int| 0 <= i < all.len() && (#[trigger] all[i]).0 == name;
    i
}

/// The parts of a module are those in the lists.
pub(crate) proof fn lemma_holds(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    all: Seq<Vec<Found<'_>>>,
    above: Seq<Vec<Found<'_>>>,
    of: formal::Part,
)
    requires
        m.plans == named(named_plans_of(plans)),
        opentide_semantics::formed::each_once(first_names(named_plans_of(plans))),
        gathered(plan_roots(plans), all),
        match m.alert {
            Some(rule) => gathered(alert_roots(alert_parts(rule)), above),
            None => above.len() == 0,
        },
    ensures
        holds_part(m, of) <==> among(all, of) || among(above, of),
{
    let roots = plan_roots(plans);
    lemma_among(roots, all, of);
    if exists|place: At| #[trigger] at(m, place) == Some(of) {
        let place = choose|place: At| #[trigger] at(m, place) == Some(of);
        let i = lemma_number(m, plans, place.plan);
        lemma_at(m, plans, i, place.way);
        assert(part_at(roots[i], place.way) == Some(of));
    }
    if among(all, of) {
        let (i, way) = choose|i: int, way: formal::Way|
            0 <= i < roots.len() && #[trigger] part_at(roots[i], way) == Some(of);
        lemma_at(m, plans, i, way);
        assert(at(m, At { plan: plans@[i].0@, way }) == Some(of));
    }
    if let Some(rule) = m.alert {
        let roots = alert_roots(alert_parts(rule));
        lemma_among(roots, above, of);
        if exists|i: int, way: formal::Way|
            0 <= i < alert_parts(rule).len() && #[trigger] part_at(alert_parts(rule)[i].0, way)
                == Some(of) {
            let (i, way) = choose|i: int, way: formal::Way|
                0 <= i < alert_parts(rule).len() && #[trigger] part_at(alert_parts(rule)[i].0, way)
                    == Some(of);
            assert(part_at(roots[i], way) == Some(of));
        }
        if among(above, of) {
            let (i, way) = choose|i: int, way: formal::Way|
                0 <= i < roots.len() && #[trigger] part_at(roots[i], way) == Some(of);
            assert(part_at(alert_parts(rule)[i].0, way) == Some(of));
        }
    }
}

} // verus!

/// Every part of each plan.
#[verus_spec(r =>
    ensures
        gathered(plan_roots(*plans), r@),
)]
pub(crate) fn of_plans(plans: &Vec<(String, Plan)>) -> Vec<Vec<Found<'_>>> {
    let mut all: Vec<Vec<Found<'_>>> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= plans@.len(),
            all@.len() == i,
            forall|j: int| 0 <= j < i ==> all_there(plan_roots(*plans)[j], (#[trigger] all@[j])@)
                && has_all(plan_roots(*plans)[j], all@[j]@),
        decreases plans@.len() - i,
    ))]
    while i < plans.len() {
        proof! { assert(plan_roots(*plans)[i as int] == part_of(Part::Plan(&plans@[i as int].1))); }
        all.push(all_parts(Part::Plan(&plans[i].1)));
        i += 1;
    }
    all
}

/// The parts of the alert level themselves.
#[verus_spec(r =>
    ensures
        match alert_view(*of) {
            Some(rule) => owns(r@) == alert_parts(rule),
            None => r@.len() == 0,
        },
)]
pub(crate) fn roots_of_alert(of: &Option<Alert>) -> Vec<Own<'_>> {
    match of {
        Some(of) => parts_of_alert(of),
        None => Vec::new(),
    }
}

verus! {

/// The alert level, as the module has it.
pub open spec fn alert_view(of: Option<Alert>) -> Option<means::Alert> {
    match of {
        Some(v) => Some(alert_of(v)),
        None => None,
    }
}

} // verus!

/// Every part of each of some parts.
#[verus_spec(r =>
    ensures
        gathered(alert_roots(owns(roots@)), r@),
)]
pub(crate) fn of_parts<'a>(roots: &Vec<Own<'a>>) -> Vec<Vec<Found<'a>>> {
    let mut all: Vec<Vec<Found<'a>>> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= roots@.len(),
            all@.len() == i,
            forall|j: int| 0 <= j < i ==> all_there(alert_roots(owns(roots@))[j], (#[trigger] all@[j])@)
                && has_all(alert_roots(owns(roots@))[j], all@[j]@),
        decreases roots@.len() - i,
    ))]
    while i < roots.len() {
        proof! { assert(alert_roots(owns(roots@))[i as int] == part_of(roots@[i as int].part)); }
        all.push(all_parts(roots[i].part));
        i += 1;
    }
    all
}
