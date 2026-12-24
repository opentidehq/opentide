//! Position: what a part stands under on each way to it from `main`, so what
//! a filter or a step means for an alert.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::each_once;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::{self as means, entry};
use opentide_semantics::part::Role;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{
    self as formal, At, Way, at, leads_to, part_at, roles_of, roles_on,
};

use crate::checked::Checked;
use crate::gathered::of_plans;
#[cfg(verus_keep_ghost)]
use crate::gathered::{gathered, lemma_at, lemma_number, plan_roots};
#[cfg(verus_keep_ghost)]
use crate::heights::{lemma_same_name, ref_to};
use crate::heights::{number_of, plan_named};
use crate::module::*;
use crate::part::{Part, parts};
#[cfg(verus_keep_ghost)]
use crate::part::{owns, part_of, under};
#[cfg(verus_keep_ghost)]
use crate::rules::first_names;
#[cfg(verus_keep_ghost)]
use crate::view::*;
use crate::walk::Found;
#[cfg(verus_keep_ghost)]
use crate::walk::{has, way_of};

/// The most positions of plans that are followed: [`position`] says that there
/// are too many past it.
#[verus_verify]
pub const MOST_POSITIONS: usize = 4096;

/// A module whose plans have more than [`MOST_POSITIONS`] positions together.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TooMany;

/// A plan, and what it stands under on one way to it.
#[verus_verify]
struct Reached {
    /// The plan's number.
    plan: usize,
    /// The roles, outermost first.
    roles: Vec<Role>,
}

verus! {

/// Whether some places lead from `main` to a plan with a name, through a `ref`
/// at the end of each: none do to `main` itself.
spec fn comes_to(m: means::Module, legs: Seq<At>, name: Seq<char>) -> bool {
    if legs.len() == 0 {
        name == entry()
    } else {
        &&& legs[0].plan == entry()
        &&& forall|i: int|
            0 <= i < legs.len() - 1 ==> at(m, #[trigger] legs[i]) == Some(ref_to(legs[i + 1].plan))
        &&& at(m, legs.last()) == Some(ref_to(name))
    }
}

/// Whether a plan with a name stands under some roles on a way from `main`.
pub closed spec fn reached(m: means::Module, name: Seq<char>, roles: Seq<Role>) -> bool {
    exists|legs: Seq<At>| #[trigger] comes_to(m, legs, name) && roles_of(m, legs) == roles
}

/// Whether the plans of a module stand under more than so many lists of roles
/// together.
pub open spec fn more_than(m: means::Module, most: nat) -> bool {
    exists|all: Seq<(Seq<char>, Seq<Role>)>|
        all.len() > most && #[trigger] all.no_duplicates() && forall|i: int|
            0 <= i < all.len() ==> reached(m, (#[trigger] all[i]).0, all[i].1)
}

/// What a part of a plan stands under is what the plan does, and what the part
/// does in it.
proof fn lemma_position(m: means::Module, place: At, roles: Seq<Role>)
    requires
        at(m, place) is Some,
    ensures
        formal::position(m, place).contains(roles) <==> exists|base: Seq<Role>| #[trigger]
            reached(m, place.plan, base) && roles == base + roles_on(
                formal::Part::Plan(m.plans[place.plan]),
                place.way,
            ),
{
    let own = roles_on(formal::Part::Plan(m.plans[place.plan]), place.way);
    if formal::position(m, place).contains(roles) {
        let legs = choose|legs: Seq<At>| #[trigger]
            leads_to(m, legs, place) && roles_of(m, legs) == roles;
        let before = legs.drop_last();
        if before.len() > 0 {
            let i = legs.len() - 2;
            assert(before.last() == legs[i]);
            assert(at(m, legs[i]) == Some(ref_to(legs[i + 1].plan)));
            assert forall|i: int| 0 <= i < before.len() - 1 implies at(m, #[trigger] before[i])
                == Some(ref_to(before[i + 1].plan)) by {
                assert(at(m, legs[i]) == Some(ref_to(legs[i + 1].plan)));
            }
        }
        assert(comes_to(m, before, place.plan));
        assert(reached(m, place.plan, roles_of(m, before)));
    }
    if exists|base: Seq<Role>| #[trigger] reached(m, place.plan, base) && roles == base + own {
        let base = choose|base: Seq<Role>| #[trigger]
            reached(m, place.plan, base) && roles == base + own;
        let before = choose|legs: Seq<At>| #[trigger]
            comes_to(m, legs, place.plan) && roles_of(m, legs) == base;
        let legs = before.push(place);
        assert(legs.drop_last() =~= before);
        assert forall|i: int| 0 <= i < legs.len() - 1 implies at(m, #[trigger] legs[i]) == Some(
            formal::Part::Plan(means::Plan::Ref { plan: legs[i + 1].plan }),
        ) by {
            assert(legs[i] == before[i]);
            if i < before.len() - 1 {
                assert(at(m, before[i]) == Some(ref_to(before[i + 1].plan)));
            } else {
                assert(before.last() == before[i]);
            }
        }
        assert(leads_to(m, legs, place));
    }
}

/// A `ref` leads from a plan to the one it names.
proof fn lemma_on(m: means::Module, place: At, name: Seq<char>, base: Seq<Role>)
    requires
        reached(m, place.plan, base),
        at(m, place) == Some(ref_to(name)),
    ensures
        reached(m, name, base + roles_on(formal::Part::Plan(m.plans[place.plan]), place.way)),
{
    let before = choose|legs: Seq<At>| #[trigger]
        comes_to(m, legs, place.plan) && roles_of(m, legs) == base;
    let legs = before.push(place);
    assert(legs.drop_last() =~= before);
    assert forall|i: int| 0 <= i < legs.len() - 1 implies at(m, #[trigger] legs[i]) == Some(
        ref_to(legs[i + 1].plan),
    ) by {
        assert(legs[i] == before[i]);
        if i < before.len() - 1 {
            assert(at(m, before[i]) == Some(ref_to(before[i + 1].plan)));
        } else {
            assert(before.last() == before[i]);
        }
    }
    assert(comes_to(m, legs, name));
}

/// Whether a plan with some roles is in a list.
spec fn listed(all: Seq<Reached>, plan: int, roles: Seq<Role>) -> bool {
    exists|q: int| 0 <= q < all.len() && (#[trigger] all[q]).plan == plan && all[q].roles@ == roles
}

/// Whether each in a list is reached, and stands there once.
spec fn sound(m: means::Module, plans: Seq<(String, Plan)>, all: Seq<Reached>) -> bool {
    &&& forall|q: int|
        0 <= q < all.len() ==> (#[trigger] all[q]).plan < plans.len() && reached(
            m,
            plans[all[q].plan as int].0@,
            all[q].roles@,
        )
    &&& forall|q: int, p: int|
        0 <= q < p < all.len() ==> !((#[trigger] all[q]).plan == (#[trigger] all[p]).plan
            && all[q].roles@ == all[p].roles@)
}

/// What the part at a way in a plan stands under in it.
spec fn inside(plans: Vec<(String, Plan)>, i: int, way: Way) -> Seq<Role> {
    roles_on(plan_roots(plans)[i], way)
}

/// Whether every plan that the first parts of a plan name is in the list, with
/// what it stands under there.
spec fn followed(
    plans: Vec<(String, Plan)>,
    all: Seq<Reached>,
    from: Reached,
    own: Seq<Found<'_>>,
    n: int,
) -> bool {
    forall|k: int, j: int|
        0 <= k < n && 0 <= j < plans@.len() && part_of((#[trigger] own[k]).part) == ref_to(
            (#[trigger] plans@[j]).0@,
        ) ==> listed(all, j, from.roles@ + inside(plans, from.plan as int, way_of(own[k].way@)))
}

/// What is in a list is in a longer one.
proof fn lemma_longer(plans: Vec<(String, Plan)>, before: Seq<Reached>, all: Seq<Reached>)
    requires
        before.len() <= all.len(),
        forall|q: int| 0 <= q < before.len() ==> #[trigger] all[q] == before[q],
    ensures
        forall|j: int, roles: Seq<Role>| #[trigger]
            listed(before, j, roles) ==> listed(all, j, roles),
        forall|from: Reached, own: Seq<Found<'_>>, n: int| #[trigger]
            followed(plans, before, from, own, n) ==> followed(plans, all, from, own, n),
{
    assert forall|j: int, roles: Seq<Role>| #[trigger] listed(before, j, roles) implies listed(
        all,
        j,
        roles,
    ) by {
        let q = choose|q: int|
            0 <= q < before.len() && (#[trigger] before[q]).plan == j && before[q].roles@ == roles;
        assert(all[q] == before[q]);
    }
}

/// Whether a list has `main`, under nothing.
#[verifier::opaque]
spec fn has_main(plans: Seq<(String, Plan)>, all: Seq<Reached>) -> bool {
    forall|i: int|
        0 <= i < plans.len() && (#[trigger] plans[i]).0@ == entry() ==> listed(all, i, Seq::empty())
}

/// Whether the plans that the first in a list name are in it.
#[verifier::opaque]
spec fn closed(
    plans: Vec<(String, Plan)>,
    parts: Seq<Vec<Found<'_>>>,
    all: Seq<Reached>,
    n: int,
) -> bool {
    forall|q: int|
        0 <= q < n ==> followed(
            plans,
            all,
            #[trigger] all[q],
            parts[all[q].plan as int]@,
            parts[all[q].plan as int]@.len() as int,
        )
}

/// Whether a list has every plan that is reached.
#[verifier::opaque]
spec fn complete(m: means::Module, plans: Seq<(String, Plan)>, all: Seq<Reached>) -> bool {
    forall|j: int, roles: Seq<Role>|
        0 <= j < plans.len() && #[trigger] reached(m, (#[trigger] plans[j]).0@, roles) ==> listed(
            all,
            j,
            roles,
        )
}

/// One more is followed.
proof fn lemma_closed(
    plans: Vec<(String, Plan)>,
    parts: Seq<Vec<Found<'_>>>,
    before: Seq<Reached>,
    all: Seq<Reached>,
    n: int,
)
    requires
        0 <= n < before.len() <= all.len(),
        forall|q: int| 0 <= q < before.len() ==> #[trigger] all[q] == before[q],
        has_main(plans@, before),
        closed(plans, parts, before, n),
        followed(
            plans,
            all,
            before[n],
            parts[before[n].plan as int]@,
            parts[before[n].plan as int]@.len() as int,
        ),
    ensures
        has_main(plans@, all),
        closed(plans, parts, all, n + 1),
{
    reveal(has_main);
    reveal(closed);
    lemma_longer(plans, before, all);
    assert forall|q: int| 0 <= q < n + 1 implies followed(
        plans,
        all,
        #[trigger] all[q],
        parts[all[q].plan as int]@,
        parts[all[q].plan as int]@.len() as int,
    ) by {
        assert(all[q] == before[q]);
    }
}

/// Some roles, each with some more after them, for one plan.
#[verifier::opaque]
spec fn are_those(all: Seq<Reached>, i: int, own: Seq<Role>, out: Seq<Vec<Role>>) -> bool {
    &&& forall|q: int|
        0 <= q < out.len() ==> comes_from(all, i, all.len() as int, own, (#[trigger] out[q])@)
    &&& forall|p: int|
        0 <= p < all.len() && (#[trigger] all[p]).plan == i ==> exists|q: int|
            0 <= q < out.len() && (#[trigger] out[q])@ == all[p].roles@ + own
}

/// They are the positions of the place that adds those.
proof fn lemma_those(
    m: means::Module,
    plans: Seq<(String, Plan)>,
    all: Seq<Reached>,
    i: int,
    place: At,
    out: Seq<Vec<Role>>,
)
    requires
        at(m, place) is Some,
        0 <= i < plans.len(),
        plans[i].0@ == place.plan,
        sound(m, plans, all),
        complete(m, plans, all),
        are_those(all, i, roles_on(formal::Part::Plan(m.plans[place.plan]), place.way), out),
    ensures
        forall|roles: Seq<Role>| #[trigger]
            formal::position(m, place).contains(roles) <==> exists|q: int|
                0 <= q < out.len() && (#[trigger] out[q])@ == roles,
{
    reveal(complete);
    reveal(are_those);
    let own = roles_on(formal::Part::Plan(m.plans[place.plan]), place.way);
    assert forall|roles: Seq<Role>| #[trigger]
        formal::position(m, place).contains(roles) <==> exists|q: int|
            0 <= q < out.len() && (#[trigger] out[q])@ == roles by {
        lemma_position(m, place, roles);
        if formal::position(m, place).contains(roles) {
            let base = choose|base: Seq<Role>| #[trigger]
                reached(m, place.plan, base) && roles == base + own;
            assert(listed(all, i, base));
        }
        if exists|q: int| 0 <= q < out.len() && (#[trigger] out[q])@ == roles {
            let q = choose|q: int| 0 <= q < out.len() && (#[trigger] out[q])@ == roles;
            assert(comes_from(all, i, all.len() as int, own, out[q]@));
        }
    }
}

/// Whether some roles are those of a plan in a list, and some more.
spec fn comes_from(all: Seq<Reached>, i: int, n: int, own: Seq<Role>, roles: Seq<Role>) -> bool {
    exists|p: int| 0 <= p < n && (#[trigger] all[p]).plan == i && roles == all[p].roles@ + own
}

/// A list too long is that many positions.
proof fn lemma_more(m: means::Module, plans: Vec<(String, Plan)>, all: Seq<Reached>)
    requires
        each_once(first_names(named_plans_of(plans))),
        sound(m, plans@, all),
        all.len() > MOST_POSITIONS,
    ensures
        more_than(m, MOST_POSITIONS as nat),
{
    let told = all.map_values(|r: Reached| (plans@[r.plan as int].0@, r.roles@));
    assert forall|i: int, j: int|
        0 <= i < told.len() && 0 <= j < told.len() && i != j implies told[i] != told[j] by {
        let (a, b) = if i < j {
            (i, j)
        } else {
            (j, i)
        };
        assert(!(all[a].plan == all[b].plan && all[a].roles@ == all[b].roles@));
        if told[a] == told[b] {
            lemma_same_name(plans, all[a].plan as int, all[b].plan as int);
        }
    }
    assert(told.no_duplicates());
}

/// A list that has `main` and what each in it names has every plan that is
/// reached.
proof fn lemma_complete(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    parts: Seq<Vec<Found<'_>>>,
    all: Seq<Reached>,
    legs: Seq<At>,
    j: int,
)
    requires
        m.plans == named(named_plans_of(plans)),
        each_once(first_names(named_plans_of(plans))),
        gathered(plan_roots(plans), parts),
        sound(m, plans@, all),
        has_main(plans@, all),
        closed(plans, parts, all, all.len() as int),
        0 <= j < plans@.len(),
        comes_to(m, legs, plans@[j].0@),
    ensures
        listed(all, j, roles_of(m, legs)),
    decreases legs.len(),
{
    reveal(has_main);
    reveal(closed);
    if legs.len() > 0 {
        let place = legs.last();
        let before = legs.drop_last();
        let i = lemma_number(m, plans, place.plan);
        lemma_at(m, plans, i, place.way);
        if before.len() > 0 {
            let k = legs.len() - 2;
            assert(before.last() == legs[k]);
            assert(at(m, legs[k]) == Some(ref_to(legs[k + 1].plan)));
            assert forall|i: int| 0 <= i < before.len() - 1 implies at(m, #[trigger] before[i])
                == Some(ref_to(before[i + 1].plan)) by {
                assert(at(m, legs[i]) == Some(ref_to(legs[i + 1].plan)));
            }
        }
        lemma_complete(m, plans, parts, all, before, i);
        let base = roles_of(m, before);
        let q = choose|q: int|
            0 <= q < all.len() && (#[trigger] all[q]).plan == i && all[q].roles@ == base;
        let own = parts[i]@;
        assert(has(own, place.way));
        let k = choose|k: int| 0 <= k < own.len() && way_of((#[trigger] own[k]).way@) == place.way;
        assert(own[k].is_at(plan_roots(plans)[i]));
        assert(part_of(own[k].part) == ref_to(plans@[j].0@));
        assert(followed(plans, all, all[q], own, own.len() as int));
    }
}

} // verus!

/// Whether two roles are one.
#[verus_spec(r =>
    ensures
        r == (a == b),
)]
fn is_same(a: Role, b: Role) -> bool {
    match (a, b) {
        (Role::Branch, Role::Branch)
        | (Role::Optional, Role::Optional)
        | (Role::Forbidden, Role::Forbidden) => true,
        _ => false,
    }
}

/// Whether two lists of roles are one.
#[verus_spec(r =>
    ensures
        r == (a@ == b@),
)]
fn are_same(a: &Vec<Role>, b: &Vec<Role>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a@.len() == b@.len(),
            a@.take(i as int) =~= b@.take(i as int),
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if !is_same(a[i], b[i]) {
            proof! { assert(a@[i as int] != b@[i as int]); }
            return false;
        }
        i += 1;
    }
    proof! {
        assert(a@.take(a@.len() as int) =~= a@);
        assert(b@.take(b@.len() as int) =~= b@);
    }
    true
}

/// Some roles, and some more after them.
#[verus_spec(r =>
    ensures
        r@ == a@ + b@,
)]
fn both(a: &Vec<Role>, b: &Vec<Role>) -> Vec<Role> {
    let mut all = Vec::new();
    all.extend_from_slice(a.as_slice());
    all.extend_from_slice(b.as_slice());
    proof! { assert(all@ =~= a@ + b@); }
    all
}

/// What the parts on a way stand under; `None` when it leads nowhere.
#[verus_spec(r =>
    ensures
        match r {
            Some(all) => part_at(part_of(of), way_of(way@)) is Some && all@ == roles_on(part_of(of), way_of(way@)),
            None => part_at(part_of(of), way_of(way@)) is None,
        },
)]
fn along(of: Part<'_>, way: &[usize]) -> Option<Vec<Role>> {
    let mut here = of;
    let mut all: Vec<Role> = Vec::new();
    let mut i: usize = 0;
    proof! {
        assert(way_of(way@).skip(0) =~= way_of(way@));
        assert(all@ + roles_on(part_of(of), way_of(way@)) =~= roles_on(part_of(of), way_of(way@)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= way@.len(),
            part_at(part_of(of), way_of(way@)) == part_at(part_of(here), way_of(way@).skip(i as int)),
            roles_on(part_of(of), way_of(way@)) == all@ + roles_on(part_of(here), way_of(way@).skip(i as int)),
        decreases way@.len() - i,
    ))]
    while i < way.len() {
        let own = parts(here);
        proof_decl! {
            let ghost left = way_of(way@).skip(i as int);
            let ghost before = all@;
        }
        proof! {
            assert(left[0] == way@[i as int]);
            assert(left.skip(1) =~= way_of(way@).skip(i + 1));
            assert(owns(own@).len() == own@.len());
        }
        if way[i] >= own.len() {
            return None;
        }
        let next = own[way[i]];
        proof! { assert(owns(own@)[way@[i as int] as int] == (part_of(next.part), under(next.role))); }
        if let Some(role) = next.role {
            all.push(role);
        }
        proof! {
            assert(all@ =~= before + under(next.role));
            assert(before + (under(next.role) + roles_on(part_of(next.part), left.skip(1)))
                =~= all@ + roles_on(part_of(next.part), left.skip(1)));
        }
        here = next.part;
        i += 1;
    }
    proof! {
        assert(way_of(way@).skip(way@.len() as int) =~= Seq::empty());
        assert(all@ + Seq::empty() =~= all@);
    }
    Some(all)
}

/// Adds a plan with some roles where it is not there yet.
#[verus_spec(
    with Ghost(m): Ghost<means::Module>, Ghost(plans): Ghost<Seq<(String, Plan)>>
    requires
        sound(m, plans, old(all)@),
        one.plan < plans.len(),
        reached(m, plans[one.plan as int].0@, one.roles@),
    ensures
        sound(m, plans, final(all)@),
        old(all)@.len() <= final(all)@.len(),
        forall|q: int| 0 <= q < old(all)@.len() ==> #[trigger] final(all)@[q] == old(all)@[q],
        listed(final(all)@, one.plan as int, one.roles@),
)]
fn add(all: &mut Vec<Reached>, one: Reached) {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == old(all)@,
            sound(m, plans, all@),
            forall|q: int| 0 <= q < i ==> !((#[trigger] all@[q]).plan == one.plan && all@[q].roles@ == one.roles@),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i].plan == one.plan && are_same(&all[i].roles, &one.roles) {
            return;
        }
        i += 1;
    }
    all.push(one);
    proof! { assert(all@[all@.len() - 1] == one); }
}

/// Adds the plans that one names, with what they stand under there.
#[verus_spec(
    with Ghost(m): Ghost<means::Module>
    requires
        m.plans == named(named_plans_of(*plans)),
        each_once(first_names(named_plans_of(*plans))),
        gathered(plan_roots(*plans), parts@),
        sound(m, plans@, old(all)@),
        at < old(all)@.len(),
    ensures
        sound(m, plans@, final(all)@),
        old(all)@.len() <= final(all)@.len(),
        forall|q: int| 0 <= q < old(all)@.len() ==> #[trigger] final(all)@[q] == old(all)@[q],
        followed(*plans, final(all)@, old(all)@[at as int], parts@[old(all)@[at as int].plan as int]@,
            parts@[old(all)@[at as int].plan as int]@.len() as int),
)]
fn follow(
    plans: &Vec<(String, Plan)>,
    parts: &Vec<Vec<Found<'_>>>,
    all: &mut Vec<Reached>,
    at: usize,
) {
    let i = all[at].plan;
    let own = &parts[i];
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= own@.len(),
            i < plans@.len(),
            i == old(all)@[at as int].plan,
            at < old(all)@.len() <= all@.len(),
            own@ == parts@[i as int]@,
            m.plans == named(named_plans_of(*plans)),
            each_once(first_names(named_plans_of(*plans))),
            gathered(plan_roots(*plans), parts@),
            sound(m, plans@, all@),
            forall|q: int| 0 <= q < old(all)@.len() ==> #[trigger] all@[q] == old(all)@[q],
            followed(*plans, all@, old(all)@[at as int], own@, k as int),
        decreases own@.len() - k,
    ))]
    while k < own.len() {
        proof_decl! {
            let ghost before = all@;
            let ghost from = old(all)@[at as int];
            let ghost way = way_of(own@[k as int].way@);
        }
        proof! {
            assert(own@[k as int].is_at(plan_roots(*plans)[i as int]));
            lemma_at(m, *plans, i as int, way);
            assert(plan_roots(*plans)[i as int] == part_of(Part::Plan(&plans@[i as int].1)));
            assert(all@[at as int] == from);
        }
        let to = match plan_named(own[k].part) {
            Some(name) => number_of(plans, name),
            None => None,
        };
        if let Some(j) = to {
            if let Some(roles) = along(Part::Plan(&plans[i].1), own[k].way.as_slice()) {
                let roles = both(&all[at].roles, &roles);
                proof! {
                    lemma_on(m, At { plan: plans@[i as int].0@, way }, plans@[j as int].0@, from.roles@);
                }
                proof_with! { Ghost(m), Ghost(plans@) }
                add(all, Reached { plan: j, roles });
            }
        }
        proof! {
            lemma_longer(*plans, before, all@);
            assert forall|l: int, j: int| 0 <= l < k + 1 && 0 <= j < plans@.len()
                && part_of((#[trigger] own@[l]).part) == ref_to((#[trigger] plans@[j]).0@)
                implies listed(all@, j, from.roles@ + inside(*plans, from.plan as int, way_of(own@[l].way@))) by {
                if l < k {
                    assert(followed(*plans, before, from, own@, k as int));
                    assert(listed(before, j, from.roles@ + inside(*plans, from.plan as int, way_of(own@[l].way@))));
                } else {
                    assert(ref_to(plans@[j].0@)->Plan_0->Ref_plan == plans@[j].0@);
                    lemma_same_name(*plans, to->0 as int, j);
                }
            }
        }
        k += 1;
    }
}

/// `main` alone, where there is one.
#[verus_spec(r =>
    with Ghost(m): Ghost<means::Module>
    requires
        each_once(first_names(named_plans_of(*plans))),
    ensures
        sound(m, plans@, r@),
        has_main(plans@, r@),
)]
fn from_main(plans: &Vec<(String, Plan)>) -> Vec<Reached> {
    let mut all: Vec<Reached> = Vec::new();
    let first = number_of(plans, "main");
    if let Some(plan) = first {
        let roles: Vec<Role> = Vec::new();
        proof! {
            assert(comes_to(m, Seq::empty(), entry()));
            assert(roles_of(m, Seq::empty()) =~= roles@);
        }
        all.push(Reached { plan, roles });
        proof! { assert(all@[0].roles@ =~= Seq::empty()); }
    }
    proof! {
        reveal(has_main);
        assert forall|i: int| 0 <= i < plans@.len() && (#[trigger] plans@[i]).0@ == entry()
            implies listed(all@, i, Seq::empty()) by {
            lemma_same_name(*plans, first->0 as int, i);
        }
    }
    all
}

/// Every plan that a way from `main` leads to, with what it stands under.
#[verus_spec(r =>
    with Ghost(m): Ghost<means::Module>
    requires
        m.plans == named(named_plans_of(*plans)),
        each_once(first_names(named_plans_of(*plans))),
    ensures
        match r {
            Ok(all) => sound(m, plans@, all@) && complete(m, plans@, all@),
            Err(_) => more_than(m, MOST_POSITIONS as nat),
        },
)]
fn all_reached(plans: &Vec<(String, Plan)>) -> Result<Vec<Reached>, TooMany> {
    let parts = of_plans(plans);
    proof_with! { Ghost(m) }
    let mut all = from_main(plans);
    let mut next: usize = 0;
    proof! { reveal(closed); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= all@.len(),
            next <= MOST_POSITIONS,
            m.plans == named(named_plans_of(*plans)),
            each_once(first_names(named_plans_of(*plans))),
            gathered(plan_roots(*plans), parts@),
            sound(m, plans@, all@),
            has_main(plans@, all@),
            closed(*plans, parts@, all@, next as int),
        decreases MOST_POSITIONS - next,
    ))]
    while next < all.len() {
        if all.len() > MOST_POSITIONS {
            proof! { lemma_more(m, *plans, all@); }
            return Err(TooMany);
        }
        proof_decl! { let ghost before = all@; }
        proof_with! { Ghost(m) }
        follow(plans, &parts, &mut all, next);
        proof! { lemma_closed(*plans, parts@, before, all@, next as int); }
        next += 1;
    }
    proof! {
        assert(complete(m, plans@, all@)) by {
            reveal(complete);
            assert forall|j: int, roles: Seq<Role>| 0 <= j < plans@.len()
                && #[trigger] reached(m, (#[trigger] plans@[j]).0@, roles) implies listed(all@, j, roles) by {
                let legs = choose|legs: Seq<At>| #[trigger] comes_to(m, legs, plans@[j].0@) && roles_of(m, legs) == roles;
                lemma_complete(m, *plans, parts@, all@, legs, j);
            }
        }
    }
    Ok(all)
}

/// The roles of a plan in a list, each with some more after them.
#[verus_spec(r =>
    ensures
        are_those(all@, i as int, own@, r@),
)]
fn with_own(all: &Vec<Reached>, i: usize, own: &Vec<Role>) -> Vec<Vec<Role>> {
    let mut out: Vec<Vec<Role>> = Vec::new();
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= all@.len(),
            forall|q: int| 0 <= q < out@.len() ==> comes_from(all@, i as int, k as int, own@, (#[trigger] out@[q])@),
            forall|p: int| 0 <= p < k && (#[trigger] all@[p]).plan == i ==> exists|q: int| 0 <= q < out@.len()
                && (#[trigger] out@[q])@ == all@[p].roles@ + own@,
        decreases all@.len() - k,
    ))]
    while k < all.len() {
        proof_decl! { let ghost before = out@; }
        if all[k].plan == i {
            out.push(both(&all[k].roles, own));
        }
        proof! {
            assert forall|q: int| 0 <= q < out@.len() implies comes_from(all@, i as int, k + 1, own@, (#[trigger] out@[q])@) by {
                if q < before.len() {
                    assert(comes_from(all@, i as int, k as int, own@, before[q]@));
                }
            }
            assert forall|p: int| 0 <= p < k + 1 && (#[trigger] all@[p]).plan == i implies exists|q: int| 0 <= q < out@.len()
                && (#[trigger] out@[q])@ == all@[p].roles@ + own@ by {
                if p < k {
                    let q = choose|q: int| 0 <= q < before.len() && (#[trigger] before[q])@ == all@[p].roles@ + own@;
                    assert(out@[q] == before[q]);
                } else {
                    assert(out@[before.len() as int]@ == all@[p].roles@ + own@);
                }
            }
        }
        k += 1;
    }
    proof! { reveal(are_those); }
    out
}

/// Position: what the part at a way in a named plan stands under, once for
/// each way to it from `main`. None where no way leads to it: then it means
/// nothing for an alert.
///
/// # Errors
///
/// [`TooMany`] when the plans of the module have more than
/// [`MOST_POSITIONS`] positions together.
#[verus_spec(r =>
    ensures
        match r {
            Ok(all) => forall|roles: Seq<Role>| #[trigger] formal::position(m@, At { plan: plan@, way: way_of(way@) }).contains(roles)
                <==> exists|q: int| 0 <= q < all@.len() && (#[trigger] all@[q])@ == roles,
            Err(_) => more_than(m@, MOST_POSITIONS as nat),
        },
)]
pub fn position(m: &Checked, plan: &str, way: &[usize]) -> Result<Vec<Vec<Role>>, TooMany> {
    let plans = &m.module().plans;
    proof_decl! {
        let ghost place = At { plan: plan@, way: way_of(way@) };
        let ghost was = m@;
    }
    let Some(i) = number_of(plans, plan) else {
        proof! {
            if at(was, place) is Some {
                let i = lemma_number(was, *plans, plan@);
            }
        }
        return Ok(Vec::new());
    };
    proof! {
        lemma_at(was, *plans, i as int, place.way);
        assert(plan_roots(*plans)[i as int] == part_of(Part::Plan(&plans@[i as int].1)));
    }
    let Some(own) = along(Part::Plan(&plans[i].1), way) else {
        return Ok(Vec::new());
    };
    proof_with! { Ghost(was) }
    let all = all_reached(plans)?;
    let out = with_own(&all, i, &own);
    proof! { lemma_those(was, plans@, all@, i as int, place, out@); }
    Ok(out)
}
