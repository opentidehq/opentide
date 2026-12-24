//! A part of a module is finite: every way in it ends. It is why a walk over
//! a module's parts comes to an end, which the definition, whose ways are
//! numbers, doesn't say by itself.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::module::*;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::*;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

verus! {

/// Whether no way in a part is longer.
pub open spec fn within(of: Part, n: nat) -> bool {
    forall|way: Way| #[trigger] part_at(of, way) is Some ==> way.len() <= n
}

/// Whether its ways have a most.
pub open spec fn finite(of: Part) -> bool {
    exists|n: nat| #[trigger] within(of, n)
}

/// The length of its longest way.
pub closed spec fn tall(of: Part) -> nat {
    choose|n: nat| within(of, n) && forall|less: nat| #[trigger] within(of, less) ==> n <= less
}

/// Whether all of some parts are finite.
pub open spec fn all_finite(of: Parts) -> bool {
    forall|i: int| 0 <= i < of.len() ==> finite((#[trigger] of[i]).0)
}

/// Whether each of several lists is.
pub open spec fn each_finite(of: Seq<Parts>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> all_finite(#[trigger] of[i])
}

/// There is a least one.
proof fn lemma_least(of: Part, n: nat)
    requires
        within(of, n),
    ensures
        exists|k: nat| within(of, k) && forall|less: nat| #[trigger] within(of, less) ==> k <= less,
    decreases n,
{
    if exists|less: nat| #[trigger] within(of, less) && less < n {
        let less = choose|less: nat| #[trigger] within(of, less) && less < n;
        lemma_least(of, less);
    } else {
        assert(within(of, n) && forall|less: nat| #[trigger] within(of, less) ==> n <= less);
    }
}

/// A part's own parts are less tall than it.
pub proof fn lemma_tall(of: Part)
    ensures
        forall|i: int| 0 <= i < parts(of).len() ==> tall(#[trigger] parts(of)[i].0) < tall(of),
{
    lemma_part(of);
    lemma_least(of, choose|n: nat| #[trigger] within(of, n));
    let n = tall(of);
    assert forall|i: int| 0 <= i < parts(of).len() implies tall(#[trigger] parts(of)[i].0) < n by {
        let own = parts(of)[i].0;
        assert forall|way: Way| #[trigger] part_at(own, way) is Some implies way.len() + 1 <= n by {
            let whole = seq![i as nat] + way;
            assert(whole.skip(1) =~= way);
            assert(part_at(of, whole) == part_at(own, way));
        }
        assert(part_at(own, Seq::empty()) is Some);
        assert(within(own, (n - 1) as nat));
        lemma_least(own, (n - 1) as nat);
    }
}

/// A part is finite when its own are.
proof fn lemma_of_finite(of: Part)
    requires
        all_finite(parts(of)),
    ensures
        finite(of),
{
    let n = lemma_most(parts(of));
    assert forall|way: Way| #[trigger] part_at(of, way) is Some implies way.len() <= n + 1 by {
        if way.len() > 0 {
            assert(within(parts(of)[way[0] as int].0, n));
            assert(part_at(parts(of)[way[0] as int].0, way.skip(1)) is Some);
        }
    }
    assert(within(of, n + 1));
}

/// One length for all of some finite parts.
proof fn lemma_most(of: Parts) -> (n: nat)
    requires
        all_finite(of),
    ensures
        forall|i: int| 0 <= i < of.len() ==> within((#[trigger] of[i]).0, n),
    decreases of.len(),
{
    if of.len() == 0 {
        0
    } else {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies finite((#[trigger] rest[i]).0) by {
            assert(rest[i] == of[i]);
        }
        let a = lemma_most(rest);
        assert(finite(of[of.len() - 1].0));
        let b = choose|n: nat| #[trigger] within(of.last().0, n);
        let n = if a > b {
            a
        } else {
            b
        };
        assert forall|i: int| 0 <= i < of.len() implies within((#[trigger] of[i]).0, n) by {
            if i < rest.len() {
                assert(rest[i] == of[i]);
                assert(within(rest[i].0, a));
            }
        }
        n
    }
}

/// Lists of finite parts one after another.
proof fn lemma_joined()
    ensures
        all_finite(Seq::empty()),
        forall|a: Parts, b: Parts| all_finite(a) && all_finite(b) ==> #[trigger] all_finite(a + b),
{
    assert forall|a: Parts, b: Parts| all_finite(a) && all_finite(b) implies #[trigger] all_finite(
        a + b,
    ) by {
        assert forall|i: int| 0 <= i < (a + b).len() implies finite((#[trigger] (a + b)[i]).0) by {
            if i < a.len() {
                assert((a + b)[i] == a[i]);
            } else {
                assert((a + b)[i] == b[i - a.len()]);
            }
        }
    }
}

/// The same for several.
proof fn lemma_flat(of: Seq<Parts>)
    requires
        each_finite(of),
    ensures
        all_finite(of.flatten()),
    decreases of.len(),
{
    lemma_joined();
    if of.len() > 0 {
        let rest = of.drop_first();
        assert forall|i: int| 0 <= i < rest.len() implies all_finite(#[trigger] rest[i]) by {
            assert(rest[i] == of[i + 1]);
        }
        lemma_flat(rest);
        assert(all_finite(of[0]));
        assert(of.flatten() == of.first() + rest.flatten());
    } else {
        assert(of.flatten() =~= Seq::empty());
    }
}

/// Every part is finite.
pub proof fn lemma_part(of: Part)
    ensures
        finite(of),
{
    match of {
        Part::Plan(p) => lemma_plan(p),
        Part::Step(s) => lemma_step(s),
        Part::Predicate(p) => lemma_predicate(p),
        Part::Term(x) => lemma_term(x),
    }
}

proof fn lemma_step(s: Step)
    ensures
        finite(Part::Step(s)),
    decreases s,
{
    lemma_joined();
    lemma_plan(*s.input);
    lemma_terms(s.by);
    lemma_maybe_predicate(s.condition);
    lemma_of_finite(Part::Step(s));
}

proof fn lemma_terms(of: Seq<Term>)
    ensures
        all_finite(some_terms(of)),
    decreases of,
{
    assert forall|i: int| 0 <= i < of.len() implies finite((#[trigger] some_terms(of)[i]).0) by {
        lemma_term(of[i]);
    }
}

proof fn lemma_columns(of: Seq<(Text, Term)>)
    ensures
        all_finite(set_terms(of)),
    decreases of,
{
    assert forall|i: int| 0 <= i < of.len() implies finite((#[trigger] set_terms(of)[i]).0) by {
        lemma_term(of[i].1);
    }
}

proof fn lemma_predicates(of: Seq<Predicate>)
    ensures
        all_finite(some_predicates(of)),
    decreases of,
{
    assert forall|i: int| 0 <= i < of.len() implies finite(
        (#[trigger] some_predicates(of)[i]).0,
    ) by {
        lemma_predicate(of[i]);
    }
}

proof fn lemma_maybe_term(of: Option<Term>)
    ensures
        all_finite(maybe_term(of)),
    decreases of,
{
    if let Some(x) = of {
        lemma_term(x);
    }
}

proof fn lemma_maybe_predicate(of: Option<Predicate>)
    ensures
        all_finite(maybe_predicate(of)),
    decreases of,
{
    if let Some(p) = of {
        lemma_predicate(p);
    }
}

proof fn lemma_keys(of: Seq<OrderKey>)
    ensures
        all_finite(key_terms(of)),
    decreases of,
{
    assert forall|i: int| 0 <= i < of.len() implies finite((#[trigger] key_terms(of)[i]).0) by {
        lemma_term(of[i].by);
    }
}

proof fn lemma_order(of: Choice<Seq<OrderKey>>)
    ensures
        all_finite(order_terms(of)),
    decreases of,
{
    match of {
        Choice::Set(keys) => lemma_keys(keys),
        Choice::Open(open) => if let Some(all) = open.candidates {
            assert forall|i: int| 0 <= i < all.len() implies all_finite(
                #[trigger] each_order(all)[i],
            ) by {
                lemma_keys(all[i]);
            }
            lemma_flat(each_order(all));
        },
    }
}

proof fn lemma_aggregates(of: Seq<Aggregate>)
    ensures
        all_finite(aggregate_parts(of)),
    decreases of,
{
    lemma_joined();
    assert forall|i: int| 0 <= i < of.len() implies all_finite(
        #[trigger] each_aggregate(of)[i],
    ) by {
        lemma_maybe_term(of[i].of);
        if let Some(p) = of[i].condition {
            lemma_predicate(p);
        }
        if let Some(order) = of[i].order {
            lemma_order(order);
        }
    }
    lemma_flat(each_aggregate(of));
}

proof fn lemma_call(of: Opaque)
    ensures
        all_finite(call_parts(of)),
    decreases of,
{
    lemma_joined();
    assert forall|i: int| 0 <= i < of.args.len() implies all_finite(
        #[trigger] each_argument(of.args)[i],
    ) by {
        if let Argument::Term(_, x) = of.args[i] {
            lemma_term(x);
        }
    }
    lemma_flat(each_argument(of.args));
    if let Some(p) = of.holds {
        lemma_predicate(*p);
    }
}

proof fn lemma_plans(of: Seq<Plan>, roles: Seq<Role>)
    ensures
        all_finite(plans_under(of, roles)),
    decreases of,
{
    assert forall|i: int| 0 <= i < of.len() implies finite(
        (#[trigger] plans_under(of, roles)[i]).0,
    ) by {
        lemma_plan(of[i]);
    }
}

proof fn lemma_steps(of: Seq<Step>)
    ensures
        all_finite(some_steps(of)),
    decreases of,
{
    assert forall|i: int| 0 <= i < of.len() implies finite((#[trigger] some_steps(of)[i]).0) by {
        lemma_step(of[i]);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_plan(p: Plan)
    ensures
        finite(Part::Plan(p)),
    decreases p,
{
    lemma_joined();
    match p {
        Plan::Source { window, .. } | Plan::Alerts { window, .. } => {
            if let Reach::Between(from, to) = window {
                lemma_term(from);
                lemma_term(to);
            }
        },
        Plan::Reference { .. } | Plan::Ref { .. } => {},
        Plan::Values { rows, .. } => {
            assert forall|i: int| 0 <= i < rows.len() implies all_finite(
                #[trigger] each_row(rows)[i],
            ) by {
                lemma_terms(rows[i]);
            }
            lemma_flat(each_row(rows));
        },
        Plan::Filter { input, condition } => {
            lemma_plan(*input);
            lemma_predicate(condition);
        },
        Plan::Map { input, set, .. } => {
            lemma_plan(*input);
            lemma_columns(set);
        },
        Plan::Expand { input, .. } | Plan::Write { input, .. } => {
            lemma_plan(*input);
        },
        Plan::Hop { input, time, origin, .. } => {
            lemma_plan(*input);
            lemma_term(time);
            lemma_maybe_term(origin);
        },
        Plan::Union { inputs, .. } => {
            lemma_plans(inputs, seq![Role::Branch]);
            lemma_plans(inputs, Seq::empty());
        },
        Plan::Group { input, keys, aggs, .. } => {
            lemma_plan(*input);
            lemma_terms(keys.terms);
            lemma_aggregates(aggs);
        },
        Plan::Window { input, partition, order, frame, before, after, aggs } => {
            lemma_plan(*input);
            lemma_terms(partition.terms);
            lemma_order(order);
            if let Frame::Span { of, .. } = frame {
                lemma_term(of);
            }
            lemma_maybe_predicate(before);
            lemma_maybe_predicate(after);
            lemma_aggregates(aggs);
        },
        Plan::Session { input, partition, order, time, starts, ends, .. } => {
            lemma_plan(*input);
            lemma_terms(partition.terms);
            lemma_order(order);
            lemma_term(time);
            lemma_maybe_predicate(starts);
            lemma_maybe_predicate(ends);
        },
        Plan::Scan { input, partition, order, state, steps, emit } => {
            lemma_plan(*input);
            lemma_terms(partition.terms);
            lemma_order(order);
            lemma_columns(state);
            assert forall|i: int| 0 <= i < steps.len() implies all_finite(
                #[trigger] each_update(steps)[i],
            ) by {
                lemma_predicate(steps[i].0);
                lemma_columns(steps[i].1);
            }
            lemma_flat(each_update(steps));
            lemma_predicate(emit);
        },
        Plan::Fill { input, from, to, set, .. } => {
            lemma_plan(*input);
            lemma_term(from);
            lemma_term(to);
            lemma_columns(set);
        },
        Plan::Keep { input, per, order, .. } => {
            lemma_plan(*input);
            lemma_terms(per.terms);
            lemma_order(order);
        },
        Plan::Join { left, right, on, condition, .. } => {
            lemma_plan(*left);
            lemma_plan(*right);
            assert forall|i: int| 0 <= i < on.len() implies all_finite(
                #[trigger] each_pair(on)[i],
            ) by {
                lemma_term(on[i].0);
                lemma_term(on[i].1);
            }
            lemma_flat(each_pair(on));
            lemma_maybe_predicate(condition);
        },
        Plan::Sequence { steps, order, until, .. } => {
            lemma_steps(steps);
            lemma_order(order);
            if let Some(u) = until {
                lemma_plan(*u.input);
                lemma_terms(u.by);
            }
        },
        Plan::Path { link, from, to, time, start, end, .. } => {
            lemma_plan(*link);
            lemma_term(from);
            lemma_term(to);
            lemma_maybe_term(time);
            lemma_maybe_predicate(start);
            lemma_maybe_predicate(end);
        },
        Plan::Apply { input, params, plan: inner, .. } => {
            lemma_plan(*input);
            lemma_plan(*inner);
            lemma_columns(params);
        },
        Plan::Opaque { call, inputs, .. } => {
            lemma_plans(inputs, seq![Role::Optional]);
            lemma_plans(inputs, Seq::empty());
            lemma_call(call);
        },
    }
    assert(all_finite(plan_parts(p)));
    lemma_of_finite(Part::Plan(p));
}

#[verifier::spinoff_prover]
proof fn lemma_term(x: Term)
    ensures
        finite(Part::Term(x)),
    decreases x,
{
    lemma_joined();
    match x {
        Term::Call(f, args, _) => {
            lemma_terms(args);
            match f {
                Function::ListMap { make, .. } => lemma_term(*make),
                Function::ListFilter { condition, .. } => lemma_predicate(*condition),
                Function::Bin { origin: Some(origin), .. } => lemma_term(*origin),
                _ => {},
            }
        },
        Term::Choose(cases, otherwise) => {
            assert forall|i: int| 0 <= i < cases.len() implies all_finite(
                #[trigger] each_case(cases)[i],
            ) by {
                lemma_predicate(cases[i].0);
                lemma_term(cases[i].1);
            }
            lemma_flat(each_case(cases));
            if let Some(x) = otherwise {
                lemma_term(*x);
            }
        },
        Term::Bool(p) => lemma_predicate(*p),
        Term::Scalar(p, _, params) => {
            lemma_plan(*p);
            lemma_columns(params);
        },
        Term::Opaque(call) => lemma_call(call),
        Term::Open(open) => if let Some(of) = open.candidates {
            lemma_terms(of);
        },
        _ => {},
    }
    assert(all_finite(term_parts(x)));
    lemma_of_finite(Part::Term(x));
}

#[verifier::spinoff_prover]
proof fn lemma_predicate(p: Predicate)
    ensures
        finite(Part::Predicate(p)),
    decreases p,
{
    lemma_joined();
    match p {
        Predicate::All(of) | Predicate::Any(of) => lemma_predicates(of),
        Predicate::Not(p) | Predicate::Settle(p) => lemma_predicate(*p),
        Predicate::Lit(_) => {},
        Predicate::Present(x, _) | Predicate::Truth(x) => lemma_term(x),
        Predicate::Some(x, _, p) | Predicate::Every(x, _, p) => {
            lemma_term(x);
            lemma_predicate(*p);
        },
        Predicate::Test(t) => {
            lemma_term(t.test);
            lemma_terms(t.values);
        },
        Predicate::Open(open) => if let Some(of) = open.candidates {
            lemma_predicates(of);
        },
    }
    assert(all_finite(predicate_parts(p)));
    lemma_of_finite(Part::Predicate(p));
}

} // verus!
