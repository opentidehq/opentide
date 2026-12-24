//! A part of a plan is smaller than the plan, which is why a proof that goes
//! from a plan to its parts ends.

use vstd::prelude::*;

use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::part::*;
use crate::part::{Part, Parts};
use crate::value::*;

verus! {

/// Whether a part is smaller than a plan.
pub open spec fn smaller(of: Part, p: Plan) -> bool {
    match of {
        Part::Term(x) => is_smaller_than(x, p),
        Part::Predicate(q) => is_smaller_than(q, p),
        Part::Plan(q) => is_smaller_than(q, p),
        Part::Step(s) => is_smaller_than(s, p),
    }
}

/// Whether all of these are.
#[verifier::opaque]
pub open spec fn all_smaller(of: Parts, p: Plan) -> bool {
    forall|i: int| 0 <= i < of.len() ==> smaller((#[trigger] of[i]).0, p)
}

broadcast proof fn smaller_and(a: Parts, b: Parts, p: Plan)
    requires
        all_smaller(a, p),
        all_smaller(b, p),
    ensures
        #[trigger] all_smaller(a + b, p),
{
    reveal(all_smaller);
    assert forall|i: int| 0 <= i < (a + b).len() implies smaller((#[trigger] (a + b)[i]).0, p) by {
        if i < a.len() {
            assert((a + b)[i] == a[i]);
        } else {
            assert((a + b)[i] == b[i - a.len()]);
        }
    }
}

proof fn smaller_flat(of: Seq<Parts>, p: Plan)
    requires
        forall|i: int| 0 <= i < of.len() ==> all_smaller(#[trigger] of[i], p),
    ensures
        all_smaller(of.flatten(), p),
    decreases of.len(),
{
    reveal(all_smaller);
    if of.len() > 0 {
        let rest = of.drop_first();
        assert forall|i: int| 0 <= i < rest.len() implies all_smaller(#[trigger] rest[i], p) by {
            assert(rest[i] == of[i + 1]);
        }
        smaller_flat(rest, p);
        smaller_and(of.first(), rest.flatten(), p);
        assert(of.first() == of[0]);
    }
}

broadcast proof fn smaller_none(p: Plan)
    ensures
        #[trigger] all_smaller(Seq::empty(), p),
{
    reveal(all_smaller);
}

broadcast proof fn smaller_term(x: Term, p: Plan)
    requires
        is_smaller_than(x, p),
    ensures
        #[trigger] all_smaller(one_term(x), p),
{
    reveal(all_smaller);
}

broadcast proof fn smaller_maybe_term(x: Option<Term>, p: Plan)
    requires
        is_smaller_than(x, p),
    ensures
        #[trigger] all_smaller(maybe_term(x), p),
{
    reveal(all_smaller);
}

broadcast proof fn smaller_predicate(q: Predicate, p: Plan)
    requires
        is_smaller_than(q, p),
    ensures
        #[trigger] all_smaller(one_predicate(q), p),
{
    reveal(all_smaller);
}

broadcast proof fn smaller_maybe_predicate(q: Option<Predicate>, p: Plan)
    requires
        is_smaller_than(q, p),
    ensures
        #[trigger] all_smaller(maybe_predicate(q), p),
{
    reveal(all_smaller);
}

broadcast proof fn smaller_plan(q: Plan, role: Seq<Role>, p: Plan)
    requires
        is_smaller_than(q, p),
    ensures
        #[trigger] all_smaller(seq![(Part::Plan(q), role)], p),
{
    reveal(all_smaller);
}

broadcast proof fn smaller_terms(of: Seq<Term>, p: Plan)
    requires
        is_smaller_than(of, p),
    ensures
        #[trigger] all_smaller(some_terms(of), p),
{
    reveal(all_smaller);
    assert forall|i: int| 0 <= i < of.len() implies smaller(
        (#[trigger] some_terms(of)[i]).0,
        p,
    ) by {
        assert(is_smaller_than(of[i], of));
    }
}

broadcast proof fn smaller_keys(of: Seq<OrderKey>, p: Plan)
    requires
        is_smaller_than(of, p),
    ensures
        #[trigger] all_smaller(key_terms(of), p),
{
    reveal(all_smaller);
    assert forall|i: int| 0 <= i < of.len() implies smaller((#[trigger] key_terms(of)[i]).0, p) by {
        assert(is_smaller_than(of[i], of));
    }
}

broadcast proof fn smaller_sets(of: Seq<(Text, Term)>, p: Plan)
    requires
        is_smaller_than(of, p),
    ensures
        #[trigger] all_smaller(set_terms(of), p),
{
    reveal(all_smaller);
    assert forall|i: int| 0 <= i < of.len() implies smaller((#[trigger] set_terms(of)[i]).0, p) by {
        assert(is_smaller_than(of[i], of));
        assert(is_smaller_than(of[i].1, of[i]));
    }
}

broadcast proof fn smaller_steps(of: Seq<Step>, p: Plan)
    requires
        is_smaller_than(of, p),
    ensures
        #[trigger] all_smaller(some_steps(of), p),
{
    reveal(all_smaller);
    assert forall|i: int| 0 <= i < of.len() implies smaller(
        (#[trigger] some_steps(of)[i]).0,
        p,
    ) by {
        assert(is_smaller_than(of[i], of));
    }
}

broadcast proof fn smaller_plans(of: Seq<Plan>, roles: Seq<Role>, p: Plan)
    requires
        is_smaller_than(of, p),
    ensures
        #[trigger] all_smaller(plans_under(of, roles), p),
{
    reveal(all_smaller);
    assert forall|i: int| 0 <= i < of.len() implies smaller(
        (#[trigger] plans_under(of, roles)[i]).0,
        p,
    ) by {
        assert(is_smaller_than(of[i], of));
    }
}

broadcast proof fn smaller_order(order: Choice<Seq<OrderKey>>, p: Plan)
    requires
        is_smaller_than(order, p),
    ensures
        #[trigger] all_smaller(order_terms(order), p),
{
    broadcast use {smaller_keys, smaller_none};

    match order {
        Choice::Set(keys) => {
            assert(is_smaller_than(keys, order));
        },
        Choice::Open(open) => {
            assert(is_smaller_than(open, order));
            if let Some(all) = open.candidates {
                assert(is_smaller_than(open.candidates, open));
                assert(is_smaller_than(all, open.candidates));
                assert forall|i: int| 0 <= i < all.len() implies all_smaller(
                    #[trigger] each_order(all)[i],
                    p,
                ) by {
                    assert(is_smaller_than(all[i], all));
                    assert(each_order(all)[i] == key_terms(all[i]));
                }
                smaller_flat(each_order(all), p);
            }
        },
    }
}

broadcast proof fn smaller_aggregates(of: Seq<Aggregate>, p: Plan)
    requires
        is_smaller_than(of, p),
    ensures
        #[trigger] all_smaller(aggregate_parts(of), p),
{
    broadcast use {smaller_and, smaller_none, smaller_maybe_term, smaller_order};

    assert forall|i: int| 0 <= i < of.len() implies all_smaller(
        #[trigger] each_aggregate(of)[i],
        p,
    ) by {
        let a = of[i];
        assert(is_smaller_than(a, of));
        assert(is_smaller_than(a.of, a));
        assert(each_aggregate(of)[i] == aggregate_own(a));
        if let Some(q) = a.condition {
            assert(is_smaller_than(a.condition, a));
            assert(is_smaller_than(q, a.condition));
            assert(all_smaller(seq![(Part::Predicate(q), seq![Role::Optional])], p)) by {
                reveal(all_smaller);
            }
        }
        if let Some(order) = a.order {
            assert(is_smaller_than(a.order, a));
            assert(is_smaller_than(order, a.order));
        }
    }
    smaller_flat(each_aggregate(of), p);
}

broadcast proof fn smaller_call(call: Opaque, p: Plan)
    requires
        is_smaller_than(call, p),
    ensures
        #[trigger] all_smaller(call_parts(call), p),
{
    broadcast use {smaller_and, smaller_none, smaller_term, smaller_predicate};

    let of = call.args;
    assert(is_smaller_than(of, call));
    assert forall|i: int| 0 <= i < of.len() implies all_smaller(
        #[trigger] each_argument(of)[i],
        p,
    ) by {
        assert(is_smaller_than(of[i], of));
        assert(each_argument(of)[i] == argument_own(of[i]));
        if let Argument::Term(_, x) = of[i] {
            assert(is_smaller_than(x, of[i]));
        }
    }
    smaller_flat(each_argument(of), p);
    if let Some(q) = call.holds {
        assert(is_smaller_than(call.holds, call));
        assert(is_smaller_than(*q, call.holds));
    }
}

broadcast proof fn smaller_updates(of: Seq<(Predicate, Seq<(Text, Term)>)>, p: Plan)
    requires
        is_smaller_than(of, p),
    ensures
        #[trigger] all_smaller(each_update(of).flatten(), p),
{
    broadcast use {smaller_and, smaller_predicate, smaller_sets};

    assert forall|i: int| 0 <= i < of.len() implies all_smaller(
        #[trigger] each_update(of)[i],
        p,
    ) by {
        assert(is_smaller_than(of[i], of));
        assert(is_smaller_than(of[i].0, of[i]));
        assert(is_smaller_than(of[i].1, of[i]));
        assert(each_update(of)[i] == one_predicate(of[i].0) + set_terms(of[i].1));
    }
    smaller_flat(each_update(of), p);
}

broadcast proof fn smaller_pairs(of: Seq<(Term, Term)>, p: Plan)
    requires
        is_smaller_than(of, p),
    ensures
        #[trigger] all_smaller(each_pair(of).flatten(), p),
{
    broadcast use {smaller_and, smaller_term};

    assert forall|i: int| 0 <= i < of.len() implies all_smaller(#[trigger] each_pair(of)[i], p) by {
        assert(is_smaller_than(of[i], of));
        assert(is_smaller_than(of[i].0, of[i]));
        assert(is_smaller_than(of[i].1, of[i]));
        assert(each_pair(of)[i] == one_term(of[i].0) + one_term(of[i].1));
    }
    smaller_flat(each_pair(of), p);
}

broadcast proof fn smaller_rows(of: Seq<Seq<Term>>, p: Plan)
    requires
        is_smaller_than(of, p),
    ensures
        #[trigger] all_smaller(each_row(of).flatten(), p),
{
    broadcast use smaller_terms;

    assert forall|i: int| 0 <= i < of.len() implies all_smaller(#[trigger] each_row(of)[i], p) by {
        assert(is_smaller_than(of[i], of));
        assert(each_row(of)[i] == some_terms(of[i]));
    }
    smaller_flat(each_row(of), p);
}

broadcast proof fn smaller_reach(reach: Reach, p: Plan)
    requires
        is_smaller_than(reach, p),
    ensures
        #[trigger] all_smaller(reach_terms(reach), p),
{
    broadcast use {smaller_and, smaller_none, smaller_term};

    if let Reach::Between(from, to) = reach {
        assert(is_smaller_than(from, reach));
        assert(is_smaller_than(to, reach));
    }
}

broadcast proof fn smaller_frame(frame: Frame, p: Plan)
    requires
        is_smaller_than(frame, p),
    ensures
        #[trigger] all_smaller(frame_terms(frame), p),
{
    broadcast use {smaller_none, smaller_term};

    if let Frame::Span { of, .. } = frame {
        assert(is_smaller_than(of, frame));
    }
}

broadcast proof fn smaller_until(until: Option<Until>, p: Plan)
    requires
        is_smaller_than(until, p),
    ensures
        #[trigger] all_smaller(until_parts(until), p),
{
    broadcast use {smaller_and, smaller_none, smaller_plan, smaller_terms};

    if let Some(u) = until {
        assert(is_smaller_than(u, until));
        assert(is_smaller_than(*u.input, u));
        assert(is_smaller_than(u.by, u));
    }
}

/// Every part of a plan is.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_smaller(p: Plan, i: int)
    requires
        0 <= i < parts(Part::Plan(p)).len(),
    ensures
        smaller(parts(Part::Plan(p))[i].0, p),
{
    hide(one_term);
    hide(maybe_term);
    hide(one_predicate);
    hide(maybe_predicate);
    hide(some_terms);
    hide(key_terms);
    hide(set_terms);
    hide(some_steps);
    hide(plans_under);
    hide(order_terms);
    hide(aggregate_parts);
    hide(call_parts);
    hide(each_update);
    hide(each_pair);
    hide(each_row);
    hide(reach_terms);
    hide(frame_terms);
    hide(until_parts);
    broadcast use {
        smaller_and,
        smaller_none,
        smaller_term,
        smaller_maybe_term,
        smaller_predicate,
        smaller_maybe_predicate,
        smaller_plan,
        smaller_terms,
        smaller_sets,
        smaller_steps,
        smaller_plans,
        smaller_order,
        smaller_aggregates,
        smaller_call,
        smaller_updates,
        smaller_pairs,
        smaller_rows,
        smaller_reach,
        smaller_frame,
        smaller_until,
    };

    let all = parts(Part::Plan(p));
    assert(all_smaller(all, p)) by {
        match p {
            Plan::Group { keys, .. } => {
                assert(is_smaller_than(keys.terms, keys));
            },
            Plan::Window { partition, .. }
            | Plan::Session { partition, .. }
            | Plan::Scan { partition, .. } => {
                assert(is_smaller_than(partition.terms, partition));
            },
            Plan::Keep { per, .. } => {
                assert(is_smaller_than(per.terms, per));
            },
            Plan::Join { left, right, kind, .. } => {
                assert(seq![
                    (Part::Plan(*left), left_role(kind)),
                    (Part::Plan(*right), right_role(kind)),
                ] =~= seq![(Part::Plan(*left), left_role(kind))] + seq![
                    (Part::Plan(*right), right_role(kind)),
                ]);
            },
            _ => {},
        }
    }
    reveal(all_smaller);
}

} // verus!
