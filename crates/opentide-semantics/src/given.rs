//! What a term names must be given where it stands: a parameter, an element,
//! or the row of another side (specs/mir.md, "JSON form").
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::formed::alert_parts;
use crate::module::*;
use crate::part::*;
use crate::value::Text;
use crate::words::*;

verus! {

/// What a term reads that is neither the row's nor the run's.
pub ghost enum Name {
    /// "A value `apply` or `scalar` passes in."
    Param(Text),
    /// "The element a list function, `some` or `every` is looking at."
    Element(Text),
    /// The row of a side of a join, or of a step.
    Side(Text),
}

/// The name a part reads itself.
pub open spec fn named(of: Part) -> Option<Name> {
    match of {
        Part::Term(Term::Param(name)) => Some(Name::Param(name)),
        Part::Term(Term::Element(name)) => Some(Name::Element(name)),
        Part::Term(Term::Field(_, Some(side)) | Term::Held(_, Some(side))) => Some(
            Name::Side(side),
        ),
        _ => None,
    }
}

/// Whether some of these columns is that parameter.
pub open spec fn passes(params: Seq<(Text, Term)>, n: Name) -> bool {
    exists|i: int| 0 <= i < params.len() && n == Name::Param((#[trigger] params[i]).0)
}

/// Whether the part with this number, of those of some aggregates, is a term
/// of the `order` of a `list` or a `set`.
pub open spec fn orders_values(of: Seq<Aggregate>, nth: int) -> bool
    decreases of.len(),
{
    if of.len() == 0 {
        false
    } else {
        let own = aggregate_own(of[0]).len();
        let before = aggregate_own(Aggregate { order: None, ..of[0] }).len();
        if nth < own {
            before <= nth && (of[0].agg is List || of[0].agg is Distincts)
        } else {
            orders_values(of.skip(1), nth - own)
        }
    }
}

/// Whether a part of some aggregates, `many` parts of which `nth` is one, is
/// given the values that are put in order.
pub open spec fn gives_values(aggs: Seq<Aggregate>, many: nat, nth: int, n: Name) -> bool {
    n == Name::Element("value"@) && orders_values(aggs, nth - (many - aggregate_parts(aggs).len()))
}

/// Whether a part of a box is what always holds of its answer, its last, and
/// so given the answer.
pub open spec fn gives_answer(call: Opaque, many: nat, nth: int, n: Name) -> bool {
    call.holds is Some && nth == many - 1 && n == Name::Param("answer"@)
}

/// Whether the `where` of the step with this number may name another step so:
/// "`where` reads the step's row, and with `\"of\"` the steps listed before it,
/// or for a forbidden step all others. A forbidden step has no row, so no
/// `where` may name one, nor the step it is of."
pub open spec fn names_step(steps: Seq<Step>, nth: int, n: Name) -> bool {
    exists|i: int|
        0 <= i < steps.len() && n == Name::Side((#[trigger] steps[i]).name) && !steps[i].forbid && (
        i < nth || i > nth && steps[nth].forbid)
}

/// Whether a plan node gives a name to its part with this number, or to a part
/// of that with the number `then`.
pub open spec fn plan_gives(p: Plan, many: nat, nth: int, then: Option<nat>, n: Name) -> bool {
    match p {
        Plan::Apply { params, .. } => nth == 1 && passes(params, n),
        Plan::Join { on, .. } => nth == 2 + 2 * on.len() && (n == Name::Side("left"@) || n
            == Name::Side("right"@)),
        Plan::Sequence { steps, .. } => nth < steps.len() && then == Some(1 + steps[nth].by.len())
            && names_step(steps, nth, n),
        Plan::Group { aggs, .. } | Plan::Window { aggs, .. } => gives_values(aggs, many, nth, n),
        Plan::Opaque { call, .. } => gives_answer(call, many, nth, n),
        _ => false,
    }
}

/// The same for a term.
pub open spec fn term_gives(x: Term, many: nat, nth: int, n: Name) -> bool {
    match x {
        Term::Opaque(call) => gives_answer(call, many, nth, n),
        Term::Scalar(_, _, params) => nth == 0 && passes(params, n),
        Term::Call(f, args, _) => nth == args.len() && (match f {
            Function::ListMap { name, .. } | Function::ListFilter { name, .. } => n
                == Name::Element(name),
            _ => false,
        }),
        _ => false,
    }
}

/// The same for a predicate.
pub open spec fn predicate_gives(p: Predicate, nth: int, n: Name) -> bool {
    match p {
        Predicate::Some(_, name, _) | Predicate::Every(_, name, _) => nth == 1 && n
            == Name::Element(name),
        _ => false,
    }
}

/// Whether a part, of `many` parts of its own, gives a name to the one that a
/// way starts with, or to a part of it on that way.
pub open spec fn gives_of(of: Part, many: nat, way: Way, n: Name) -> bool {
    let nth = way[0] as int;
    match of {
        Part::Plan(p) => plan_gives(
            p,
            many,
            nth,
            if way.len() > 1 {
                Some(way[1])
            } else {
                None
            },
            n,
        ),
        Part::Term(x) => term_gives(x, many, nth, n),
        Part::Predicate(p) => predicate_gives(p, nth, n),
        Part::Step(_) => false,
    }
}

/// Whether a part gives a name to the part of its own that a way starts with.
pub open spec fn gives(of: Part, way: Way, n: Name) -> bool {
    gives_of(of, parts(of).len(), way, n)
}

/// Whether something on a way gives a name to what it leads to.
pub open spec fn given_on(of: Part, way: Way, n: Name) -> bool
    decreases way.len(),
{
    way.len() > 0 && way[0] < parts(of).len() && (gives(of, way, n) || given_on(
        parts(of)[way[0] as int].0,
        way.skip(1),
        n,
    ))
}

/// Whether a part needs a name, when the named plans need those of `free`: "a
/// plan that a `ref` names is given what is given at the `ref`, but one in
/// `once` is evaluated by itself".
pub open spec fn needs(m: Module, free: Map<Text, ISet<Name>>, of: Part, n: Name) -> bool {
    ||| named(of) == Some(n)
    ||| of matches Part::Plan(Plan::Ref { plan }) && !m.once.contains(plan) && free[plan].contains(
        n,
    )
}

/// Whether nothing is given to a plan: `main`, "one in `once`", "and the plan
/// a guardrail counts".
pub open spec fn stands_alone(m: Module, plan: Text) -> bool {
    ||| plan == entry()
    ||| m.once.contains(plan)
    ||| m.alert matches Some(rule) && exists|i: int|
        0 <= i < rule.guardrails.len() && (#[trigger] rule.guardrails[i]).2 == Some(plan)
}

/// Whether `free` holds every name that each named plan reads and does not
/// give.
pub open spec fn is_free(m: Module, free: Map<Text, ISet<Name>>) -> bool {
    forall|place: At, n: Name|
        #![trigger at(m, place), free[place.plan].contains(n)]
        match at(m, place) {
            Some(of) => needs(m, free, of, n) && !given_on(
                Part::Plan(m.plans[place.plan]),
                place.way,
                n,
            ) ==> free[place.plan].contains(n),
            None => true,
        }
}

/// "What a term names MUST be given where the term stands."
pub open spec fn names_are_given(m: Module) -> bool {
    exists|free: Map<Text, ISet<Name>>|
        {
            &&& #[trigger] is_free(m, free)
            &&& forall|plan: Text, n: Name|
                stands_alone(m, plan) ==> !(#[trigger] free[plan].contains(n))
            &&& m.alert matches Some(rule) ==> forall|i: int, way: Way, n: Name|
                #![trigger given_on(alert_parts(rule)[i].0, way, n)]
                0 <= i < alert_parts(rule).len() ==> match part_at(alert_parts(rule)[i].0, way) {
                    Some(of) => needs(m, free, of, n) ==> given_on(alert_parts(rule)[i].0, way, n),
                    None => true,
                }
        }
}

} // verus!
