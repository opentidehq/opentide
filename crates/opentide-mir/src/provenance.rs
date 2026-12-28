//! Provenance: the sources whose events may stand behind the rows of a plan.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::brought::names_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::each_once;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{self as formal, At, Way, at, part_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::provenance::{self as sources, comes_along, draws_on};
use opentide_semantics::words::JoinKind;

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
use crate::part::{owns, part_of};
#[cfg(verus_keep_ghost)]
use crate::rules::first_names;
#[cfg(verus_keep_ghost)]
use crate::view::{named, named_plans_of, plan_of, step_of, steps_of};
use crate::walk::Found;
#[cfg(verus_keep_ghost)]
use crate::walk::{has, way_of};

/// A `source` or `alerts` node of a module: the plan it is in, and the way to
/// it there.
#[verus_verify]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Origin {
    /// The plan's name.
    pub plan: String,
    /// The numbers of the parts to go through, as [`parts`] lists them.
    pub way: Vec<usize>,
}

verus! {

/// Where it is, to the definition.
pub open spec fn place_of(of: Origin) -> At {
    At { plan: of.plan@, way: way_of(of.way@) }
}

/// `draws_on` before it asks what the last place is: whether some places lead
/// from one down to the last, through a `ref` at the end of each but that.
spec fn goes(m: means::Module, place: At, legs: Seq<At>) -> bool {
    &&& at(m, place) is Some
    &&& legs.len() > 0
    &&& legs[0].plan == place.plan
    &&& goes_down(at(m, place)->0, place.way, legs[0].way)
    &&& forall|i: int|
        0 < i < legs.len() ==> comes_along(
            formal::Part::Plan(m.plans[legs[i].plan]),
            (#[trigger] legs[i]).way,
        )
    &&& forall|i: int|
        0 <= i < legs.len() - 1 ==> at(m, #[trigger] legs[i]) == Some(ref_to(legs[i + 1].plan))
}

/// Whether a way goes on from another, to a part that brings its events to the
/// one there.
spec fn goes_down(top: formal::Part, above: Way, way: Way) -> bool {
    &&& way.len() >= above.len()
    &&& way.take(above.len() as int) == above
    &&& comes_along(top, way.skip(above.len() as int))
}

/// Whether the rows of a place draw on those of another.
spec fn draws(m: means::Module, place: At, here: At) -> bool {
    exists|legs: Seq<At>| #[trigger] goes(m, place, legs) && legs.last() == here
}

/// Whether they do on all rows of a plan with a name, through a `ref`.
spec fn draws_plan(m: means::Module, place: At, name: Seq<char>) -> bool {
    exists|here: At| #[trigger] draws(m, place, here) && at(m, here) == Some(ref_to(name))
}

/// Provenance in those words.
proof fn lemma_provenance(m: means::Module, place: At, source: At)
    ensures
        sources::provenance(m, place).contains(source) <==> draws(m, place, source) && (at(
            m,
            source,
        ) matches Some(formal::Part::Plan(p)) && names_of(p) is Some),
{
    if sources::provenance(m, place).contains(source) {
        let legs = choose|legs: Seq<At>| draws_on(m, place, legs, source);
        assert(goes(m, place, legs));
    }
    if draws(m, place, source) && (at(m, source) matches Some(formal::Part::Plan(p)) && names_of(
        p,
    ) is Some) {
        let legs = choose|legs: Seq<At>| #[trigger] goes(m, place, legs) && legs.last() == source;
        assert(draws_on(m, place, legs, source));
    }
}

/// Whether the parts of a plan are looked at from the place itself, or from
/// the top of a plan it draws on.
#[verifier::opaque]
spec fn starts(
    m: means::Module,
    place: At,
    name: Seq<char>,
    top: formal::Part,
    above: Way,
) -> bool {
    ||| name == place.plan && above == place.way && at(m, place) == Some(top)
    ||| above.len() == 0 && top == formal::Part::Plan(m.plans[name]) && draws_plan(m, place, name)
}

/// What a way goes down to from there is drawn on.
proof fn lemma_down(m: means::Module, place: At, here: At, top: formal::Part, above: Way)
    requires
        starts(m, place, here.plan, top, above),
        goes_down(top, above, here.way),
    ensures
        draws(m, place, here),
{
    reveal(starts);
    if here.plan == place.plan && above == place.way && at(m, place) == Some(top) {
        assert(goes(m, place, seq![here]));
        assert(seq![here].last() == here);
    } else {
        let from = choose|from: At| #[trigger]
            draws(m, place, from) && at(m, from) == Some(ref_to(here.plan));
        let before = choose|legs: Seq<At>| #[trigger] goes(m, place, legs) && legs.last() == from;
        let legs = before.push(here);
        assert(here.way.skip(0) =~= here.way);
        assert forall|i: int| 0 < i < legs.len() implies comes_along(
            formal::Part::Plan(m.plans[legs[i].plan]),
            (#[trigger] legs[i]).way,
        ) by {
            if i < before.len() {
                assert(legs[i] == before[i]);
            }
        }
        assert forall|i: int| 0 <= i < legs.len() - 1 implies at(m, #[trigger] legs[i]) == Some(
            ref_to(legs[i + 1].plan),
        ) by {
            assert(legs[i] == before[i]);
            if i < before.len() - 1 {
                assert(legs[i + 1] == before[i + 1]);
            }
        }
        assert(goes(m, place, legs));
        assert(legs.last() == here);
    }
}

/// Whether a list has a place.
spec fn listed(out: Seq<Origin>, here: At) -> bool {
    exists|q: int| 0 <= q < out.len() && place_of(#[trigger] out[q]) == here
}

/// Whether what a part leads to is in the lists: itself where it is a source,
/// and the plan that it names.
spec fn covered(
    plans: Vec<(String, Plan)>,
    i: int,
    of: Found<'_>,
    seen: Seq<usize>,
    out: Seq<Origin>,
) -> bool {
    &&& (part_of(of.part) matches formal::Part::Plan(p) && names_of(p) is Some) ==> listed(
        out,
        At { plan: plans@[i].0@, way: way_of(of.way@) },
    )
    &&& forall|j: int|
        0 <= j < plans@.len() && part_of(of.part) == ref_to((#[trigger] plans@[j]).0@)
            ==> seen.contains(j as usize)
}

/// Whether that holds for the first parts of a plan that a way goes down to.
spec fn followed(
    plans: Vec<(String, Plan)>,
    i: int,
    top: formal::Part,
    above: Way,
    own: Seq<Found<'_>>,
    n: int,
    seen: Seq<usize>,
    out: Seq<Origin>,
) -> bool {
    forall|k: int|
        0 <= k < n && goes_down(top, above, way_of((#[trigger] own[k]).way@)) ==> covered(
            plans,
            i,
            own[k],
            seen,
            out,
        )
}

/// Whether a list goes on from another.
spec fn goes_on<T>(before: Seq<T>, after: Seq<T>) -> bool {
    &&& before.len() <= after.len()
    &&& forall|q: int| 0 <= q < before.len() ==> #[trigger] after[q] == before[q]
}

/// What is in some lists is in longer ones.
proof fn lemma_longer(
    plans: Vec<(String, Plan)>,
    i: int,
    top: formal::Part,
    above: Way,
    own: Seq<Found<'_>>,
    n: int,
    was: (Seq<usize>, Seq<Origin>),
    seen: Seq<usize>,
    out: Seq<Origin>,
)
    requires
        goes_on(was.0, seen),
        goes_on(was.1, out),
        followed(plans, i, top, above, own, n, was.0, was.1),
    ensures
        followed(plans, i, top, above, own, n, seen, out),
{
    assert forall|j: usize| #[trigger] was.0.contains(j) implies seen.contains(j) by {
        let q = choose|q: int| 0 <= q < was.0.len() && was.0[q] == j;
        assert(seen[q] == j);
    }
    assert forall|here: At| #[trigger] listed(was.1, here) implies listed(out, here) by {
        let q = choose|q: int| 0 <= q < was.1.len() && place_of(#[trigger] was.1[q]) == here;
        assert(out[q] == was.1[q]);
    }
    assert forall|k: int|
        0 <= k < n && goes_down(top, above, way_of((#[trigger] own[k]).way@)) implies covered(
        plans,
        i,
        own[k],
        seen,
        out,
    ) by {
        assert(covered(plans, i, own[k], was.0, was.1));
    }
}

/// Whether the plans in a list are ones the place draws on, each once, and the
/// places in the other its sources.
spec fn sound(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    place: At,
    seen: Seq<usize>,
    out: Seq<Origin>,
) -> bool {
    &&& seen.no_duplicates()
    &&& forall|q: int|
        0 <= q < seen.len() ==> (#[trigger] seen[q]) < plans@.len() && draws_plan(
            m,
            place,
            plans@[seen[q] as int].0@,
        )
    &&& forall|q: int|
        0 <= q < out.len() ==> sources::provenance(m, place).contains(place_of(#[trigger] out[q]))
}

/// Numbers under a bound, each once, are no more than it.
proof fn lemma_few(of: Seq<usize>, most: nat)
    requires
        of.no_duplicates(),
        forall|q: int| 0 <= q < of.len() ==> #[trigger] of[q] < most,
    ensures
        of.len() <= most,
    decreases most,
{
    if most == 0 {
        if of.len() > 0 {
            assert(of[0] < 0);
        }
    } else if of.contains((most - 1) as usize) {
        let k = choose|k: int| 0 <= k < of.len() && of[k] == (most - 1) as usize;
        let rest = of.remove(k);
        assert forall|q: int| 0 <= q < rest.len() implies #[trigger] rest[q] < most - 1 by {
            let from = if q < k {
                q
            } else {
                q + 1
            };
            assert(rest[q] == of[from]);
            assert(of[from] != of[k]);
        }
        assert(rest.no_duplicates());
        lemma_few(rest, (most - 1) as nat);
    } else {
        assert forall|q: int| 0 <= q < of.len() implies #[trigger] of[q] < most - 1 by {
            assert(of.contains(of[q]));
        }
        lemma_few(of, (most - 1) as nat);
    }
}

/// Whether the first plans in a list are followed.
spec fn closed(
    plans: Vec<(String, Plan)>,
    parts: Seq<Vec<Found<'_>>>,
    seen: Seq<usize>,
    out: Seq<Origin>,
    n: int,
) -> bool {
    forall|q: int|
        0 <= q < n ==> followed(
            plans,
            #[trigger] seen[q] as int,
            plan_roots(plans)[seen[q] as int],
            Seq::empty(),
            parts[seen[q] as int]@,
            parts[seen[q] as int]@.len() as int,
            seen,
            out,
        )
}

/// Every way on goes down from the top.
proof fn lemma_top(top: formal::Part, way: Way)
    ensures
        goes_down(top, Seq::empty(), way) == comes_along(top, way),
{
    hide(comes_along);
    assert(way.skip(0) =~= way);
    assert(way.take(0) =~= Seq::empty());
}

/// All but the last of some places lead to it.
proof fn lemma_before(m: means::Module, place: At, legs: Seq<At>)
    requires
        goes(m, place, legs),
        legs.len() > 1,
    ensures
        goes(m, place, legs.drop_last()),
        at(m, legs.drop_last().last()) == Some(ref_to(legs.last().plan)),
        comes_along(formal::Part::Plan(m.plans[legs.last().plan]), legs.last().way),
{
    hide(comes_along);
    hide(goes_down);
    hide(at);
    let before = legs.drop_last();
    let n = legs.len() - 2;
    assert(before.last() == legs[n]);
    assert(at(m, legs[n]) == Some(ref_to(legs[n + 1].plan)));
    assert forall|i: int| 0 < i < before.len() implies comes_along(
        formal::Part::Plan(m.plans[before[i].plan]),
        (#[trigger] before[i]).way,
    ) by {
        assert(before[i] == legs[i]);
    }
    assert forall|i: int| 0 <= i < before.len() - 1 implies at(m, #[trigger] before[i]) == Some(
        ref_to(before[i + 1].plan),
    ) by {
        assert(at(m, legs[i]) == Some(ref_to(legs[i + 1].plan)));
    }
}

/// A part that is where it says is there in the module.
proof fn lemma_there(m: means::Module, plans: Vec<(String, Plan)>, i: int, found: Found<'_>)
    requires
        m.plans == named(named_plans_of(plans)),
        each_once(first_names(named_plans_of(plans))),
        0 <= i < plans@.len(),
        found.is_at(plan_roots(plans)[i]),
    ensures
        at(m, At { plan: plans@[i].0@, way: way_of(found.way@) }) == Some(part_of(found.part)),
{
    lemma_at(m, plans, i, way_of(found.way@));
}

/// What a way goes down to in a plan that is followed is in the lists.
proof fn lemma_found(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    parts: Seq<Vec<Found<'_>>>,
    i: int,
    top: formal::Part,
    above: Way,
    here: At,
    seen: Seq<usize>,
    out: Seq<Origin>,
)
    requires
        m.plans == named(named_plans_of(plans)),
        each_once(first_names(named_plans_of(plans))),
        gathered(plan_roots(plans), parts),
        0 <= i < plans@.len(),
        plans@[i].0@ == here.plan,
        followed(plans, i, top, above, parts[i]@, parts[i]@.len() as int, seen, out),
        goes_down(top, above, here.way),
        at(m, here) is Some,
    ensures
        (at(m, here) matches Some(formal::Part::Plan(p)) && names_of(p) is Some) ==> listed(
            out,
            here,
        ),
        forall|j: int|
            0 <= j < plans@.len() && at(m, here) == Some(ref_to((#[trigger] plans@[j]).0@))
                ==> seen.contains(j as usize),
{
    hide(part_at);
    hide(goes_down);
    hide(named_plans_of);
    lemma_at(m, plans, i, here.way);
    let own = parts[i]@;
    assert(crate::walk::has_all(plan_roots(plans)[i], own));
    assert(has(own, here.way));
    let k = choose|k: int| 0 <= k < own.len() && way_of((#[trigger] own[k]).way@) == here.way;
    assert(own[k].is_at(plan_roots(plans)[i]));
    assert(covered(plans, i, own[k], seen, out));
}

/// What the place draws on is in the lists once every plan in them is followed.
proof fn lemma_complete(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    parts: Seq<Vec<Found<'_>>>,
    place: At,
    start: int,
    seen: Seq<usize>,
    out: Seq<Origin>,
    legs: Seq<At>,
)
    requires
        m.plans == named(named_plans_of(plans)),
        each_once(first_names(named_plans_of(plans))),
        gathered(plan_roots(plans), parts),
        sound(m, plans, place, seen, out),
        0 <= start < plans@.len(),
        plans@[start].0@ == place.plan,
        at(m, place) is Some,
        followed(
            plans,
            start,
            at(m, place)->0,
            place.way,
            parts[start]@,
            parts[start]@.len() as int,
            seen,
            out,
        ),
        closed(plans, parts, seen, out, seen.len() as int),
        goes(m, place, legs),
        at(m, legs.last()) is Some,
    ensures
        (at(m, legs.last()) matches Some(formal::Part::Plan(p)) && names_of(p) is Some) ==> listed(
            out,
            legs.last(),
        ),
        forall|j: int|
            0 <= j < plans@.len() && at(m, legs.last()) == Some(ref_to((#[trigger] plans@[j]).0@))
                ==> seen.contains(j as usize),
    decreases legs.len(),
{
    hide(comes_along);
    hide(goes_down);
    hide(part_at);
    hide(named_plans_of);
    hide(covered);
    hide(draws_plan);
    hide(sources::provenance);
    let here = legs.last();
    let i = lemma_number(m, plans, here.plan);
    lemma_at(m, plans, i, here.way);
    if legs.len() == 1 {
        lemma_same_name(plans, i, start);
        lemma_found(m, plans, parts, i, at(m, place)->0, place.way, here, seen, out);
    } else {
        let before = legs.drop_last();
        lemma_before(m, place, legs);
        lemma_complete(m, plans, parts, place, start, seen, out, before);
        assert(plans@[i].0@ == here.plan);
        assert(seen.contains(i as usize));
        let q = choose|q: int| 0 <= q < seen.len() && seen[q] == i as usize;
        assert(plans@.len() == plans.len());
        assert(seen[q] as int == i);
        lemma_top(plan_roots(plans)[i], here.way);
        assert(plan_roots(plans)[i] == formal::Part::Plan(m.plans[here.plan]));
        lemma_found(m, plans, parts, i, plan_roots(plans)[i], Seq::empty(), here, seen, out);
    }
}

} // verus!

verus! {

/// Whether a part brings the rows of its part with a number, where that has
/// rows.
spec fn passes(of: formal::Part, i: int) -> bool {
    match of {
        formal::Part::Plan(p) => match p {
            means::Plan::Join { kind, .. } => i == 0 || !(kind is Semi || kind is Anti),
            means::Plan::Sequence { steps, .. } => i < steps.len() && !steps[i].forbid,
            _ => true,
        },
        formal::Part::Step(_) => true,
        _ => false,
    }
}

/// `brings` is that, and that the part has rows.
proof fn lemma_brings(of: formal::Part, i: int)
    ensures
        sources::brings(of, i) == (0 <= i < formal::parts(of).len() && (formal::parts(
            of,
        )[i].0 is Plan || formal::parts(of)[i].0 is Step) && passes(of, i)),
{
    hide(formal::parts);
}

} // verus!

/// The same of a plan node.
#[verus_spec(r =>
    ensures
        r == passes(formal::Part::Plan(plan_of(*of)), i as int),
)]
fn plan_passes(of: &Plan, i: usize) -> bool {
    match of {
        Plan::Join { kind, .. } => i == 0 || !matches!(kind, JoinKind::Semi | JoinKind::Anti),
        Plan::Sequence { steps, .. } => {
            if i >= steps.len() {
                return false;
            }
            proof! { assert(steps_of(*steps)[i as int] == step_of(steps@[i as int])); }
            !steps[i].forbid
        }
        _ => true,
    }
}

/// Whether the rows of a part's own part are what its rows come from, with
/// the events behind them: that part, where they are.
#[verus_spec(r =>
    ensures
        match r {
            Some(next) => sources::brings(part_of(of), i as int) && formal::parts(part_of(of))[i as int].0 == part_of(next),
            None => !sources::brings(part_of(of), i as int),
        },
)]
fn brought(of: Part<'_>, i: usize) -> Option<Part<'_>> {
    proof! { lemma_brings(part_of(of), i as int); }
    let passes = match of {
        Part::Plan(p) => plan_passes(p, i),
        Part::Step(_) => true,
        Part::Predicate(_) | Part::Term(_) => false,
    };
    if !passes {
        return None;
    }
    let own = parts(of);
    proof! { assert(owns(own@).len() == own@.len()); }
    if i >= own.len() {
        return None;
    }
    proof! { assert(owns(own@)[i as int].0 == part_of(own@[i as int].part)); }
    match own[i].part {
        Part::Plan(_) | Part::Step(_) => Some(own[i].part),
        Part::Predicate(_) | Part::Term(_) => None,
    }
}

/// The part at a way.
#[verus_spec(r =>
    ensures
        match r {
            Some(found) => part_at(part_of(of), way_of(way@)) == Some(part_of(found)),
            None => part_at(part_of(of), way_of(way@)) is None,
        },
)]
fn part_down<'a>(of: Part<'a>, way: &[usize]) -> Option<Part<'a>> {
    let mut here = of;
    let mut i: usize = 0;
    proof! { assert(way_of(way@).skip(0) =~= way_of(way@)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= way@.len(),
            part_at(part_of(of), way_of(way@)) == part_at(part_of(here), way_of(way@).skip(i as int)),
        decreases way@.len() - i,
    ))]
    while i < way.len() {
        let own = parts(here);
        proof! {
            let left = way_of(way@).skip(i as int);
            assert(left[0] == way@[i as int]);
            assert(left.skip(1) =~= way_of(way@).skip(i + 1));
            assert(owns(own@).len() == own@.len());
        }
        if way[i] >= own.len() {
            return None;
        }
        proof! { assert(owns(own@)[way@[i as int] as int].0 == part_of(own@[way@[i as int] as int].part)); }
        here = own[way[i]].part;
        i += 1;
    }
    Some(here)
}

/// Whether a way goes on from another, to a part that brings its events to
/// the one there.
#[verus_spec(r =>
    ensures
        r == goes_down(part_of(top), way_of(above@), way_of(way@)),
)]
fn goes_down_to(top: Part<'_>, above: &[usize], way: &[usize]) -> bool {
    if way.len() < above.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= above@.len() <= way@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] way@[k] == above@[k],
        decreases above@.len() - i,
    ))]
    while i < above.len() {
        if way[i] != above[i] {
            proof! {
                assert(way_of(way@).take(above@.len() as int)[i as int] == way@[i as int]);
                assert(way_of(above@)[i as int] == above@[i as int]);
            }
            return false;
        }
        i += 1;
    }
    proof! {
        assert(way_of(way@).take(above@.len() as int) =~= way_of(above@));
    }
    let mut here = top;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= way@.len(),
            comes_along(part_of(top), way_of(way@).skip(above@.len() as int))
                == comes_along(part_of(here), way_of(way@).skip(i as int)),
        decreases way@.len() - i,
    ))]
    while i < way.len() {
        proof! {
            let left = way_of(way@).skip(i as int);
            assert(left[0] == way@[i as int]);
            assert(left.skip(1) =~= way_of(way@).skip(i + 1));
        }
        let Some(next) = brought(here, way[i]) else {
            return false;
        };
        here = next;
        i += 1;
    }
    true
}

/// Whether a part is a source of events.
#[verus_spec(r =>
    ensures
        r == (part_of(of) matches formal::Part::Plan(p) && names_of(p) is Some),
)]
fn is_source(of: Part<'_>) -> bool {
    matches!(of, Part::Plan(Plan::Source { .. } | Plan::Alerts { .. }))
}

/// Adds a number where it is not there yet.
#[verus_spec(
    requires
        old(all)@.no_duplicates(),
    ensures
        final(all)@.no_duplicates(),
        goes_on(old(all)@, final(all)@),
        final(all)@.contains(one),
        forall|q: int| old(all)@.len() <= q < final(all)@.len() ==> #[trigger] final(all)@[q] == one,
)]
fn add(all: &mut Vec<usize>, one: usize) {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == old(all)@,
            all@.no_duplicates(),
            forall|q: int| 0 <= q < i ==> #[trigger] all@[q] != one,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if all[i] == one {
            return;
        }
        i += 1;
    }
    all.push(one);
    proof! { assert(all@[all@.len() - 1] == one); }
}

/// Adds a part that a place draws on where it is a source, and the plan that
/// it names.
#[verus_spec(
    with Ghost(m): Ghost<means::Module>, Ghost(place): Ghost<At>
    requires
        each_once(first_names(named_plans_of(*plans))),
        i < plans@.len(),
        at(m, At { plan: plans@[i as int].0@, way: way_of(found.way@) }) == Some(part_of(found.part)),
        draws(m, place, At { plan: plans@[i as int].0@, way: way_of(found.way@) }),
        sound(m, *plans, place, old(seen)@, old(out)@),
    ensures
        sound(m, *plans, place, final(seen)@, final(out)@),
        goes_on(old(seen)@, final(seen)@),
        goes_on(old(out)@, final(out)@),
        covered(*plans, i as int, *found, final(seen)@, final(out)@),
)]
fn look(
    plans: &Vec<(String, Plan)>,
    i: usize,
    found: &Found<'_>,
    seen: &mut Vec<usize>,
    out: &mut Vec<Origin>,
) {
    proof_decl! {
        let ghost here = At { plan: plans@[i as int].0@, way: way_of(found.way@) };
    }
    proof! { lemma_provenance(m, place, here); }
    if is_source(found.part) {
        out.push(Origin {
            plan: plans[i].0.clone(),
            way: found.way.clone(),
        });
        proof! { assert(place_of(out@[out@.len() - 1]) == here); }
    }
    let to = match plan_named(found.part) {
        Some(name) => number_of(plans, name),
        None => None,
    };
    if let Some(j) = to {
        proof! { assert(draws_plan(m, place, plans@[j as int].0@)); }
        add(seen, j);
    }
    proof! {
        assert forall|j: int| 0 <= j < plans@.len()
            && part_of(found.part) == ref_to((#[trigger] plans@[j]).0@)
            implies seen@.contains(j as usize) by {
            assert(ref_to(plans@[j].0@)->Plan_0->Ref_plan == plans@[j].0@);
            lemma_same_name(*plans, to->0 as int, j);
        }
    }
}

/// Adds the sources that a way goes down to in a plan, and the plans that the
/// parts there name.
#[verus_spec(
    with Ghost(m): Ghost<means::Module>, Ghost(place): Ghost<At>
    requires
        m.plans == named(named_plans_of(*plans)),
        each_once(first_names(named_plans_of(*plans))),
        i < plans@.len(),
        crate::walk::all_there(plan_roots(*plans)[i as int], own@),
        starts(m, place, plans@[i as int].0@, part_of(top), way_of(above@)),
        sound(m, *plans, place, old(seen)@, old(out)@),
    ensures
        sound(m, *plans, place, final(seen)@, final(out)@),
        goes_on(old(seen)@, final(seen)@),
        goes_on(old(out)@, final(out)@),
        followed(*plans, i as int, part_of(top), way_of(above@), own@, own@.len() as int, final(seen)@, final(out)@),
)]
fn follow(
    plans: &Vec<(String, Plan)>,
    i: usize,
    own: &Vec<Found<'_>>,
    top: Part<'_>,
    above: &[usize],
    seen: &mut Vec<usize>,
    out: &mut Vec<Origin>,
) {
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= own@.len(),
            i < plans@.len(),
            m.plans == named(named_plans_of(*plans)),
            each_once(first_names(named_plans_of(*plans))),
            crate::walk::all_there(plan_roots(*plans)[i as int], own@),
            starts(m, place, plans@[i as int].0@, part_of(top), way_of(above@)),
            sound(m, *plans, place, seen@, out@),
            goes_on(old(seen)@, seen@),
            goes_on(old(out)@, out@),
            followed(*plans, i as int, part_of(top), way_of(above@), own@, k as int, seen@, out@),
        decreases own@.len() - k,
    ))]
    while k < own.len() {
        let found = &own[k];
        proof_decl! {
            let ghost was = (seen@, out@);
            let ghost here = At { plan: plans@[i as int].0@, way: way_of(found.way@) };
        }
        // Only a source or a part that names a plan can add anything. To ask
        // where the others lead would take the way down to each of them.
        let may = is_source(found.part) || plan_named(found.part).is_some();
        if may && goes_down_to(top, above, found.way.as_slice()) {
            proof! {
                lemma_there(m, *plans, i as int, *found);
                lemma_down(m, place, here, part_of(top), way_of(above@));
            }
            proof_with! { Ghost(m), Ghost(place) }
            look(plans, i, found, seen, out);
        }
        proof! {
            lemma_longer(*plans, i as int, part_of(top), way_of(above@), own@, k as int, was, seen@, out@);
            if !may {
                assert(covered(*plans, i as int, own@[k as int], seen@, out@));
            }
        }
        k += 1;
    }
}

/// Provenance: the `source` and `alerts` nodes whose events may stand behind
/// the rows of the plan at a way in a named plan. None where nothing is there.
#[verus_spec(r =>
    ensures
        forall|source: At| #[trigger] sources::provenance(m@, At { plan: plan@, way: way_of(way@) }).contains(source)
            <==> exists|q: int| 0 <= q < r@.len() && place_of(#[trigger] r@[q]) == source,
)]
pub fn provenance(m: &Checked, plan: &str, way: &[usize]) -> Vec<Origin> {
    let plans = &m.module().plans;
    let mut out: Vec<Origin> = Vec::new();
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
        return out;
    };
    proof! {
        lemma_at(was, *plans, i as int, place.way);
        assert(plan_roots(*plans)[i as int] == part_of(Part::Plan(&plans@[i as int].1)));
    }
    let Some(top) = part_down(Part::Plan(&plans[i].1), way) else {
        return out;
    };
    let parts = of_plans(plans);
    let mut seen: Vec<usize> = Vec::new();
    proof! { reveal(starts); }
    proof_with! { Ghost(was), Ghost(place) }
    follow(plans, i, &parts[i], top, way, &mut seen, &mut out);
    let mut next: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= seen@.len(),
            i < plans@.len(),
            was.plans == named(named_plans_of(*plans)),
            each_once(first_names(named_plans_of(*plans))),
            gathered(plan_roots(*plans), parts@),
            sound(was, *plans, place, seen@, out@),
            followed(*plans, i as int, part_of(top), place.way, parts@[i as int]@, parts@[i as int]@.len() as int, seen@, out@),
            closed(*plans, parts@, seen@, out@, next as int),
        decreases plans@.len() - next,
    ))]
    while next < seen.len() {
        let j = seen[next];
        proof_decl! { let ghost before = (seen@, out@); }
        proof! {
            lemma_few(seen@, plans@.len());
            lemma_at(was, *plans, j as int, Seq::empty());
            assert(plan_roots(*plans)[j as int] == part_of(Part::Plan(&plans@[j as int].1)));
            assert(crate::walk::all_there(plan_roots(*plans)[j as int], parts@[j as int]@));
        }
        let none: Vec<usize> = Vec::new();
        proof! {
            assert(way_of(none@) =~= Seq::empty());
            reveal(starts);
        }
        proof_with! { Ghost(was), Ghost(place) }
        follow(
            plans,
            j,
            &parts[j],
            Part::Plan(&plans[j].1),
            none.as_slice(),
            &mut seen,
            &mut out,
        );
        proof! {
            lemma_longer(*plans, i as int, part_of(top), place.way, parts@[i as int]@,
                parts@[i as int]@.len() as int, before, seen@, out@);
            assert forall|q: int| 0 <= q < next + 1 implies followed(
                *plans, #[trigger] seen@[q] as int, plan_roots(*plans)[seen@[q] as int], Seq::empty(),
                parts@[seen@[q] as int]@, parts@[seen@[q] as int]@.len() as int, seen@, out@) by {
                assert(seen@[q] == before.0[q]);
                if q < next {
                    lemma_longer(*plans, seen@[q] as int, plan_roots(*plans)[seen@[q] as int], Seq::empty(),
                        parts@[seen@[q] as int]@, parts@[seen@[q] as int]@.len() as int, before, seen@, out@);
                }
            }
        }
        next += 1;
    }
    proof! {
        assert forall|source: At| #[trigger] sources::provenance(was, place).contains(source)
            implies listed(out@, source) by {
            lemma_provenance(was, place, source);
            let legs = choose|legs: Seq<At>| #[trigger] goes(was, place, legs) && legs.last() == source;
            lemma_complete(was, *plans, parts@, place, i as int, seen@, out@, legs);
        }
        assert forall|source: At| listed(out@, source)
            implies #[trigger] sources::provenance(was, place).contains(source) by {
            let q = choose|q: int| 0 <= q < out@.len() && place_of(#[trigger] out@[q]) == source;
        }
    }
    out
}
