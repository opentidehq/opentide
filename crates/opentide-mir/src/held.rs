//! What an evaluation reads is a part of a well-formed module (specs/mir.md,
//! "Validity"), so each rule that `check` holds a part to is true of it.
use vstd::prelude::*;

use opentide_semantics::formed::{alert_parts, holds_part, part_holds, well_formed};
use opentide_semantics::module as means;
use opentide_semantics::part::{
    At, Part, Parts, Role, Way, each_argument, each_case, each_pair, each_row, each_update,
    key_terms, one_predicate, one_term, part_at, parts, plan, plans_under, set_terms,
    some_predicates, some_steps, some_terms,
};
use opentide_semantics::provenance::lemma_part_at;

use crate::module::*;
use crate::scope::Here;
use crate::view::*;

verus! {

/// Whether these are parts of a well-formed module.
#[verifier::opaque]
pub open spec fn are_parts(m: means::Module, of: Parts) -> bool {
    &&& well_formed(m)
    &&& forall|i: int| 0 <= i < of.len() ==> holds_part(m, (#[trigger] of[i]).0)
}

/// Whether these are parts of the module that runs, which is well formed.
pub open(crate) spec fn all_held(w: Here, of: Parts) -> bool {
    are_parts(module_of(*w.module), of)
}

/// The parts of a part of a module are parts of it.
proof fn lemma_deeper(m: means::Module, of: Part, i: int)
    requires
        holds_part(m, of),
        0 <= i < parts(of).len(),
    ensures
        holds_part(m, parts(of)[i].0),
{
    if exists|place: At| #[trigger] opentide_semantics::part::at(m, place) == Some(of) {
        let place = choose|place: At| #[trigger] opentide_semantics::part::at(m, place) == Some(of);
        lemma_part_at(Part::Plan(m.plans[place.plan]), place.way, i as nat);
        let next = At { plan: place.plan, way: place.way.push(i as nat) };
        assert(opentide_semantics::part::at(m, next) == Some(parts(of)[i].0));
    } else {
        let rule = m.alert->0;
        let (k, way) = choose|k: int, way: Way|
            0 <= k < alert_parts(rule).len() && #[trigger] part_at(alert_parts(rule)[k].0, way) == Some(
                of,
            );
        lemma_part_at(alert_parts(rule)[k].0, way, i as nat);
        assert(part_at(alert_parts(rule)[k].0, way.push(i as nat)) == Some(parts(of)[i].0));
    }
}

/// A part follows the rules of its kind, and what it holds is held too.
pub proof fn lemma_opened(m: means::Module, of: Part, roles: Seq<Role>)
    requires
        are_parts(m, seq![(of, roles)]),
    ensures
        are_parts(m, parts(of)),
        part_holds(m, of),
{
    reveal(are_parts);
    assert(seq![(of, roles)][0].0 == of);
    assert forall|i: int| 0 <= i < parts(of).len() implies holds_part(
        m,
        (#[trigger] parts(of)[i]).0,
    ) by {
        lemma_deeper(m, of, i);
    }
}

/// So of each of two lists.
pub broadcast proof fn lemma_both(m: means::Module, a: Parts, b: Parts)
    ensures
        #[trigger] are_parts(m, a + b) <==> are_parts(m, a) && are_parts(m, b),
{
    reveal(are_parts);
    if are_parts(m, a + b) {
        assert forall|i: int| 0 <= i < a.len() implies holds_part(m, (#[trigger] a[i]).0) by {
            assert((a + b)[i] == a[i]);
        }
        assert forall|i: int| 0 <= i < b.len() implies holds_part(m, (#[trigger] b[i]).0) by {
            assert((a + b)[a.len() + i] == b[i]);
        }
    }
}

/// And of each of many.
pub proof fn lemma_flat(m: means::Module, all: Seq<Parts>, k: int)
    requires
        are_parts(m, all.flatten()),
        0 <= k < all.len(),
    ensures
        are_parts(m, all[k]),
    decreases all.len(),
{
    broadcast use lemma_both;

    if k == 0 {
        assert(all.flatten() == all.first() + all.drop_first().flatten());
    } else {
        assert(all.flatten() == all.first() + all.drop_first().flatten());
        lemma_flat(m, all.drop_first(), k - 1);
    }
}

/// One of a list alone.
pub proof fn lemma_one(m: means::Module, all: Parts, k: int, one: Part, roles: Seq<Role>)
    requires
        are_parts(m, all),
        0 <= k < all.len(),
        all[k].0 == one,
    ensures
        are_parts(m, seq![(one, roles)]),
{
    reveal(are_parts);
}

/// A plan is the same part whatever it stands under.
pub broadcast proof fn lemma_plan_held(m: means::Module, p: means::Plan, roles: Seq<Role>)
    ensures
        #[trigger] are_parts(m, seq![(Part::Plan(p), roles)]) <==> are_parts(m, plan(p)),
{
    reveal(are_parts);
    let (a, b) = (seq![(Part::Plan(p), roles)], plan(p));
    assert(a[0].0 == b[0].0);
    if are_parts(m, a) {
        assert(holds_part(m, a[0].0));
    }
}

/// Each of some terms.
pub broadcast proof fn lemma_each_term(m: means::Module, xs: Vec<Term>, i: int)
    requires
        #[trigger] are_parts(m, some_terms(terms_of(xs))),
        0 <= i < xs@.len(),
    ensures
        are_parts(m, one_term(term_of(#[trigger] xs@[i]))),
{
    lemma_one(m, some_terms(terms_of(xs)), i, Part::Term(term_of(xs@[i])), Seq::empty());
}

/// Each of some predicates.
pub broadcast proof fn lemma_each_predicate(m: means::Module, ps: Vec<Predicate>, i: int)
    requires
        #[trigger] are_parts(m, some_predicates(predicates_of(ps))),
        0 <= i < ps@.len(),
    ensures
        are_parts(m, one_predicate(predicate_of(#[trigger] ps@[i]))),
{
    lemma_one(
        m,
        some_predicates(predicates_of(ps)),
        i,
        Part::Predicate(predicate_of(ps@[i])),
        Seq::empty(),
    );
}

/// Each of some plans.
pub broadcast proof fn lemma_each_plan(m: means::Module, xs: Vec<Plan>, roles: Seq<Role>, i: int)
    requires
        #[trigger] are_parts(m, plans_under(plans_of(xs), roles)),
        0 <= i < xs@.len(),
    ensures
        are_parts(m, plan(plan_of(#[trigger] xs@[i]))),
{
    lemma_one(
        m,
        plans_under(plans_of(xs), roles),
        i,
        Part::Plan(plan_of(xs@[i])),
        Seq::empty(),
    );
}

/// The term of each column.
pub broadcast proof fn lemma_each_column(m: means::Module, set: Vec<(String, Term)>, i: int)
    requires
        #[trigger] are_parts(m, set_terms(columns_of(set))),
        0 <= i < set@.len(),
    ensures
        are_parts(m, one_term(term_of((#[trigger] set@[i]).1))),
{
    lemma_one(m, set_terms(columns_of(set)), i, Part::Term(term_of(set@[i].1)), Seq::empty());
}

/// The term of each key.
pub broadcast proof fn lemma_each_key(m: means::Module, keys: Vec<OrderKey>, i: int)
    requires
        #[trigger] are_parts(m, key_terms(order_of(keys))),
        0 <= i < keys@.len(),
    ensures
        are_parts(m, one_term(term_of((#[trigger] keys@[i]).by))),
{
    lemma_one(m, key_terms(order_of(keys)), i, Part::Term(term_of(keys@[i].by)), Seq::empty());
}

/// Each step.
pub broadcast proof fn lemma_each_step(m: means::Module, steps: Vec<Step>, i: int)
    requires
        #[trigger] are_parts(m, some_steps(steps_of(steps))),
        0 <= i < steps@.len(),
    ensures
        are_parts(m, parts(Part::Step(step_of(#[trigger] steps@[i])))),
        part_holds(m, Part::Step(step_of(steps@[i]))),
{
    let of = Part::Step(step_of(steps@[i]));
    lemma_one(m, some_steps(steps_of(steps)), i, of, Seq::empty());
    lemma_opened(m, of, Seq::empty());
}

/// The predicate and the terms of each update.
pub broadcast proof fn lemma_each_update(
    m: means::Module,
    of: Vec<(Predicate, Vec<(String, Term)>)>,
    i: int,
)
    requires
        #[trigger] are_parts(m, each_update(updates_of(of)).flatten()),
        0 <= i < of@.len(),
    ensures
        are_parts(m, one_predicate(predicate_of((#[trigger] of@[i]).0))),
        are_parts(m, set_terms(columns_of(of@[i].1))),
{
    broadcast use lemma_both;

    lemma_flat(m, each_update(updates_of(of)), i);
    assert(each_update(updates_of(of))[i] == one_predicate(predicate_of(of@[i].0)) + set_terms(
        columns_of(of@[i].1),
    ));
}

/// Both terms of each pair.
pub broadcast proof fn lemma_each_pair(m: means::Module, of: Vec<(Term, Term)>, i: int)
    requires
        #[trigger] are_parts(m, each_pair(ends_of(of)).flatten()),
        0 <= i < of@.len(),
    ensures
        are_parts(m, one_term(term_of((#[trigger] of@[i]).0))),
        are_parts(m, one_term(term_of(of@[i].1))),
{
    broadcast use lemma_both;

    lemma_flat(m, each_pair(ends_of(of)), i);
    assert(each_pair(ends_of(of))[i] == one_term(term_of(of@[i].0)) + one_term(term_of(of@[i].1)));
}

/// The predicate and the term of each case.
pub broadcast proof fn lemma_each_case(m: means::Module, of: Vec<(Predicate, Term)>, i: int)
    requires
        #[trigger] are_parts(m, each_case(cases_of(of)).flatten()),
        0 <= i < of@.len(),
    ensures
        are_parts(m, one_predicate(predicate_of((#[trigger] of@[i]).0))),
        are_parts(m, one_term(term_of(of@[i].1))),
{
    broadcast use lemma_both;

    lemma_flat(m, each_case(cases_of(of)), i);
    assert(each_case(cases_of(of))[i] == one_predicate(predicate_of(of@[i].0)) + one_term(
        term_of(of@[i].1),
    ));
}

/// The terms of each row.
pub broadcast proof fn lemma_each_row(m: means::Module, rows: Vec<Vec<Term>>, i: int)
    requires
        #[trigger] are_parts(m, each_row(rows_of(rows)).flatten()),
        0 <= i < rows@.len(),
    ensures
        are_parts(m, some_terms(terms_of(#[trigger] rows@[i]))),
{
    lemma_flat(m, each_row(rows_of(rows)), i);
    assert(each_row(rows_of(rows))[i] == some_terms(terms_of(rows@[i])));
}

/// The term of each argument.
pub broadcast proof fn lemma_each_argument(m: means::Module, of: Vec<Argument>, i: int)
    requires
        #[trigger] are_parts(m, each_argument(arguments_of(of)).flatten()),
        0 <= i < of@.len(),
    ensures
        (#[trigger] of@[i]) matches Argument::Term(_, x) ==> are_parts(m, one_term(term_of(x))),
{
    lemma_flat(m, each_argument(arguments_of(of)), i);
    assert(each_argument(arguments_of(of))[i] == opentide_semantics::part::argument_own(
        argument_of(of@[i]),
    ));
}

/// Each aggregate's own.
pub broadcast proof fn lemma_each_aggregate(m: means::Module, of: Vec<Aggregate>, i: int)
    requires
        #[trigger] are_parts(m, opentide_semantics::part::aggregate_parts(aggregates_of(of))),
        0 <= i < of@.len(),
    ensures
        are_parts(m, opentide_semantics::part::aggregate_own(aggregate_of(#[trigger] of@[i]))),
{
    lemma_flat(m, opentide_semantics::part::each_aggregate(aggregates_of(of)), i);
    assert(opentide_semantics::part::each_aggregate(aggregates_of(of))[i]
        == opentide_semantics::part::aggregate_own(aggregate_of(of@[i])));
}

/// What the evaluator uses of these.
pub broadcast group held {
    lemma_both,
    lemma_plan_held,
    lemma_each_term,
    lemma_each_predicate,
    lemma_each_plan,
    lemma_each_column,
    lemma_each_key,
    lemma_each_step,
    lemma_each_update,
    lemma_each_pair,
    lemma_each_case,
    lemma_each_row,
    lemma_each_argument,
    lemma_each_aggregate,
}

} // verus!
