//! What a term names must be given where it stands: a parameter, an element,
//! or the row of another side.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::given::{self as formal, gives_answer, gives_values, names_step, passes};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{self, aggregate_own, aggregate_parts};

use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::part::Own;
use crate::part::{Part, aggregate, aggregates, parts};
#[cfg(verus_keep_ghost)]
use crate::part::{owns, part_of};
#[cfg(verus_keep_ghost)]
use crate::view::*;
#[cfg(verus_keep_ghost)]
use crate::walk::way_of;

/// What a term reads that is neither the row's nor the run's.
#[verus_verify]
#[derive(Clone, Copy)]
pub enum Name<'a> {
    /// "A value `apply` or `scalar` passes in."
    Param(&'a String),
    /// "The element a list function, `some` or `every` is looking at."
    Element(&'a String),
    /// The row of a side of a join, or of a step.
    Side(&'a String),
}

verus! {

/// What it is to the definition.
pub open spec fn name_of(of: Name<'_>) -> formal::Name {
    match of {
        Name::Param(name) => formal::Name::Param(name@),
        Name::Element(name) => formal::Name::Element(name@),
        Name::Side(name) => formal::Name::Side(name@),
    }
}

} // verus!

/// The name a part reads itself.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        match r {
            Some(name) => formal::named(part_of(of)) == Some(name_of(name)),
            None => formal::named(part_of(of)) is None,
        },
)]
pub(crate) fn named_by(of: Part<'_>) -> Option<Name<'_>> {
    match of {
        Part::Term(of) => match of {
            Term::Param(name) => Some(Name::Param(name)),
            Term::Element(name) => Some(Name::Element(name)),
            Term::Field(_, Some(side)) | Term::Held(_, Some(side)) => Some(Name::Side(side)),
            _ => None,
        },
        _ => None,
    }
}

/// Whether some of these columns is that parameter.
#[verus_spec(r =>
    ensures
        r == passes(columns_of(*params), name_of(n)),
)]
fn is_passed(params: &Vec<(String, Term)>, n: Name<'_>) -> bool {
    let Name::Param(name) = n else {
        return false;
    };
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= params@.len(),
            n == Name::Param(name),
            forall|k: int| 0 <= k < i ==> (#[trigger] columns_of(*params)[k]).0 != name@,
        decreases params@.len() - i,
    ))]
    while i < params.len() {
        if params[i].0.as_str() == name.as_str() {
            proof! { assert(columns_of(*params)[i as int].0 == name@); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether the `where` of the step with this number may name a step so.
#[verus_spec(r =>
    requires
        nth < steps@.len(),
    ensures
        r == names_step(steps_of(*steps), nth as int, name_of(n)),
)]
fn is_step(steps: &Vec<Step>, nth: usize, n: Name<'_>) -> bool {
    let Name::Side(name) = n else {
        return false;
    };
    let every = steps[nth].forbid;
    proof! { assert(steps_of(*steps)[nth as int].forbid == every); }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= steps@.len(),
            nth < steps@.len(),
            n == Name::Side(name),
            every == steps_of(*steps)[nth as int].forbid,
            forall|k: int| 0 <= k < i ==> (#[trigger] steps_of(*steps)[k]).name != name@
                || steps_of(*steps)[k].forbid || !(k < nth || k > nth && every),
        decreases steps@.len() - i,
    ))]
    while i < steps.len() {
        let step = &steps[i];
        if (i < nth || i > nth && every) && !step.forbid && step.name.as_str() == name.as_str() {
            proof! {
                assert(steps_of(*steps)[i as int].name == name@);
                assert(!steps_of(*steps)[i as int].forbid);
            }
            return true;
        }
        i += 1;
    }
    false
}

/// How many parts an aggregate has, and how many come before its order.
#[verus_spec(r =>
    ensures
        r.0 == aggregate_own(means::Aggregate { order: None, ..aggregate_of(*of) }).len(),
        r.1 == aggregate_own(aggregate_of(*of)).len(),
)]
fn counted(of: &Aggregate) -> (usize, usize) {
    let mut own = Vec::new();
    aggregate(&mut own, of);
    proof! {
        assert(owns(Seq::<Own<'_>>::empty()) + aggregate_own(aggregate_of(*of)) =~= aggregate_own(aggregate_of(*of)));
        assert(owns(own@).len() == own@.len());
    }
    let one: usize = if of.of.is_some() { 1 } else { 0 };
    let other: usize = if of.condition.is_some() { 1 } else { 0 };
    (one + other, own.len())
}

/// Whether the part with this number, of those of some aggregates, is a term
/// of the `order` of a `list` or a `set`.
#[verus_spec(r =>
    ensures
        r == formal::orders_values(aggregates_of(*of), nth as int),
)]
fn orders_values(of: &Vec<Aggregate>, nth: usize) -> bool {
    let mut i: usize = 0;
    let mut left = nth;
    proof! { assert(aggregates_of(*of).skip(0) =~= aggregates_of(*of)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            aggregates_of(*of).len() == of@.len(),
            formal::orders_values(aggregates_of(*of), nth as int)
                == formal::orders_values(aggregates_of(*of).skip(i as int), left as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        let (before, own) = counted(&of[i]);
        proof! {
            let rest = aggregates_of(*of).skip(i as int);
            assert(rest[0] == aggregate_of(of@[i as int]));
            assert(rest.skip(1) =~= aggregates_of(*of).skip(i + 1));
            assert(agg_of(of@[i as int].agg) == aggregate_of(of@[i as int]).agg);
        }
        if left < own {
            return before <= left && matches!(of[i].agg, Agg::List | Agg::Distincts);
        }
        left -= own;
        i += 1;
    }
    false
}

/// Whether a part of some aggregates is given the values that are put in order.
#[verus_spec(r =>
    requires
        many >= aggregate_parts(aggregates_of(*aggs)).len(),
    ensures
        r == gives_values(aggregates_of(*aggs), many as nat, nth as int, name_of(n)),
)]
fn is_value(aggs: &Vec<Aggregate>, many: usize, nth: usize, n: Name<'_>) -> bool {
    let Name::Element(name) = n else {
        return false;
    };
    if name.as_str() != "value" {
        return false;
    }
    let mut own = Vec::new();
    aggregates(&mut own, aggs);
    proof! {
        let all = aggregate_parts(aggregates_of(*aggs));
        assert(owns(Seq::<Own<'_>>::empty()) + all =~= all);
        assert(owns(own@).len() == own@.len());
    }
    let before = many - own.len();
    if nth < before {
        proof! { lemma_none_before(aggregates_of(*aggs), nth - before); }
        return false;
    }
    orders_values(aggs, nth - before)
}

verus! {

/// No part has a number below 0.
proof fn lemma_none_before(of: Seq<means::Aggregate>, nth: int)
    requires
        nth < 0,
    ensures
        !formal::orders_values(of, nth),
{
    reveal_with_fuel(formal::orders_values, 2);
}

} // verus!

/// Whether a part of a box is given its answer.
#[verus_spec(r =>
    ensures
        r == gives_answer(opaque_of(*call), many as nat, nth as int, name_of(n)),
)]
fn is_answer(call: &Opaque, many: usize, nth: usize, n: Name<'_>) -> bool {
    let Name::Param(name) = n else {
        return false;
    };
    call.holds.is_some() && many > 0 && nth == many - 1 && name.as_str() == "answer"
}

/// Whether a name is an element's.
#[verus_spec(r =>
    ensures
        r == (name_of(n) == formal::Name::Element(name@)),
)]
fn is_element(name: &String, n: Name<'_>) -> bool {
    match n {
        Name::Element(it) => it.as_str() == name.as_str(),
        _ => false,
    }
}

/// Whether a name is a side of a join.
#[verus_spec(r =>
    ensures
        r == (name_of(n) == formal::Name::Side("left"@) || name_of(n) == formal::Name::Side("right"@)),
)]
fn is_side(n: Name<'_>) -> bool {
    match n {
        Name::Side(it) => it.as_str() == "left" || it.as_str() == "right",
        _ => false,
    }
}

/// Whether a plan node gives a name to its part with this number, or to a part
/// of that with the number `then`.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        many >= aggregates_among(plan_of(*of)),
    ensures
        r == formal::plan_gives(plan_of(*of), many as nat, nth as int, match then { Some(i) => Some(i as nat), None => None }, name_of(n)),
)]
fn plan_gives(of: &Plan, many: usize, nth: usize, then: Option<usize>, n: Name<'_>) -> bool {
    match of {
        Plan::Apply { params, .. } => nth == 1 && is_passed(params, n),
        Plan::Join { on, .. } => {
            proof! { assert(ends_of(*on).len() == on.len()); }
            nth >= 2 && (nth - 2) % 2 == 0 && (nth - 2) / 2 == on.len() && is_side(n)
        }
        Plan::Sequence { steps, .. } => {
            proof! { assert(steps_of(*steps).len() == steps.len()); }
            if nth >= steps.len() {
                return false;
            }
            proof! {
                assert(step_of(steps@[nth as int]).by == terms_of(steps@[nth as int].by));
                assert(steps_of(*steps)[nth as int].by.len() == steps@[nth as int].by.len());
            }
            match then {
                Some(then) => then > 0 && then - 1 == steps[nth].by.len() && is_step(steps, nth, n),
                None => false,
            }
        }
        Plan::Group { aggs, .. } | Plan::Window { aggs, .. } => is_value(aggs, many, nth, n),
        Plan::Opaque { call, .. } => is_answer(call, many, nth, n),
        _ => false,
    }
}

/// The same for a term.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        r == formal::term_gives(term_of(*of), many as nat, nth as int, name_of(n)),
)]
fn term_gives(of: &Term, many: usize, nth: usize, n: Name<'_>) -> bool {
    match of {
        Term::Opaque(call) => is_answer(call, many, nth, n),
        Term::Scalar(_, _, params) => nth == 0 && is_passed(params, n),
        Term::Call(f, args, _) => {
            proof! {
                assert(terms_of(*args).len() == args.len());
                assert(function_of(*f) is ListMap == (*f is ListMap));
            }
            nth == args.len() && names_element(f, n)
        }
        _ => false,
    }
}

/// Whether a name is that of the elements a function looks at.
#[verus_spec(r =>
    ensures
        r == match function_of(*of) {
            means::Function::ListMap { name, .. } | means::Function::ListFilter { name, .. } => name_of(n) == formal::Name::Element(name),
            _ => false,
        },
)]
fn names_element(of: &Function, n: Name<'_>) -> bool {
    match of {
        Function::ListMap { name, .. } | Function::ListFilter { name, .. } => is_element(name, n),
        _ => false,
    }
}

/// The same for a predicate.
#[verus_spec(r =>
    ensures
        r == formal::predicate_gives(predicate_of(*of), nth as int, name_of(n)),
)]
fn predicate_gives(of: &Predicate, nth: usize, n: Name<'_>) -> bool {
    match of {
        Predicate::Some(_, name, _) | Predicate::Every(_, name, _) => {
            nth == 1 && is_element(name, n)
        }
        _ => false,
    }
}

verus! {

/// How many parts of a node are its aggregates'.
pub open spec fn aggregates_among(p: means::Plan) -> nat {
    match p {
        means::Plan::Group { aggs, .. } | means::Plan::Window { aggs, .. } => aggregate_parts(
            aggs,
        ).len(),
        _ => 0,
    }
}

} // verus!

/// Whether a part gives a name to the part of its own that a way starts with.
#[verus_spec(r =>
    requires
        many == part::parts(part_of(of)).len(),
        from < way@.len(),
    ensures
        r == formal::gives(part_of(of), way_of(way@).skip(from as int), name_of(n)),
)]
fn gives(of: Part<'_>, many: usize, way: &Vec<usize>, from: usize, n: Name<'_>) -> bool {
    let nth = way[from];
    let then = if way.len() - from > 1 {
        Some(way[from + 1])
    } else {
        None
    };
    match of {
        Part::Plan(of) => plan_gives(of, many, nth, then, n),
        Part::Term(of) => term_gives(of, many, nth, n),
        Part::Predicate(of) => predicate_gives(of, nth, n),
        Part::Step(_) => false,
    }
}

/// Whether something on a way gives a name to what it leads to.
#[verus_spec(r =>
    ensures
        r == formal::given_on(part_of(of), way_of(way@), name_of(n)),
)]
pub(crate) fn is_given(of: Part<'_>, way: &Vec<usize>, n: Name<'_>) -> bool {
    let mut at = of;
    let mut from: usize = 0;
    proof! { assert(way_of(way@).skip(0) =~= way_of(way@)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= way@.len(),
            formal::given_on(part_of(of), way_of(way@), name_of(n))
                == formal::given_on(part_of(at), way_of(way@).skip(from as int), name_of(n)),
        decreases way@.len() - from,
    ))]
    while from < way.len() {
        let own = parts(at);
        proof! {
            let rest = way_of(way@).skip(from as int);
            assert(rest[0] == way@[from as int] as nat);
            assert(rest.skip(1) =~= way_of(way@).skip(from + 1));
            assert(owns(own@).len() == own@.len());
        }
        if way[from] >= own.len() {
            return false;
        }
        if gives(at, own.len(), way, from, n) {
            return true;
        }
        proof! { assert(owns(own@)[way@[from as int] as int].0 == part_of(own@[way@[from as int] as int].part)); }
        at = own[way[from]].part;
        from += 1;
    }
    false
}
