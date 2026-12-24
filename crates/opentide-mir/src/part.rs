//! The parts of a part, as `opentide_semantics::part` lists them: what every
//! walk over a module goes by.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{
    alert_parts, cap_terms, deciding, dedup_terms, maybe_terms, suppression_terms,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
use opentide_semantics::part::Role;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{self as formal, Parts};
use opentide_semantics::words::{BoxRows, JoinKind, OnEmpty};

use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::view::*;

/// A part of a module.
#[verus_verify]
#[derive(Clone, Copy)]
pub enum Part<'a> {
    /// A plan node.
    Plan(&'a Plan),
    /// A step of a sequence.
    Step(&'a Step),
    /// A predicate.
    Predicate(&'a Predicate),
    /// A term.
    Term(&'a Term),
}

/// A part, and what it stands under in the one that holds it.
#[verus_verify]
#[derive(Clone, Copy)]
pub struct Own<'a> {
    /// The part.
    pub part: Part<'a>,
    /// "What the part stands under", where that is anything.
    pub role: Option<Role>,
}

verus! {

/// What it is to the definition.
pub open spec fn part_of(of: Part<'_>) -> formal::Part {
    match of {
        Part::Plan(p) => formal::Part::Plan(plan_of(*p)),
        Part::Step(s) => formal::Part::Step(step_of(*s)),
        Part::Predicate(p) => formal::Part::Predicate(predicate_of(*p)),
        Part::Term(x) => formal::Part::Term(term_of(*x)),
    }
}

/// What it stands under, as the definition has it.
pub open spec fn under(role: Option<Role>) -> Seq<Role> {
    match role {
        Some(role) => seq![role],
        None => Seq::empty(),
    }
}

/// Some parts, each as the definition has it.
pub open spec fn owns(of: Seq<Own<'_>>) -> Parts {
    of.map_values(|o: Own<'_>| (part_of(o.part), under(o.role)))
}

/// The parts of the first of several.
pub open spec fn first(of: Seq<Parts>, n: int) -> Parts {
    of.take(n).flatten()
}

/// Of none, none; and of all, all.
proof fn lemma_none(of: Seq<Parts>)
    ensures
        first(of, 0) == Seq::<(formal::Part, Seq<Role>)>::empty(),
        forall|n: int| n == of.len() ==> #[trigger] first(of, n) == of.flatten(),
{
    assert(of.take(0) =~= Seq::empty());
    assert(of.take(of.len() as int) =~= of);
}

/// What is added to nothing is all there is, and nothing adds nothing.
proof fn lemma_alone(nothing: Parts)
    requires
        nothing.len() == 0,
    ensures
        forall|of: Parts| #[trigger] (nothing + of) == of,
        forall|of: Parts| #[trigger] (of + Seq::empty()) == of,
        nothing == Seq::<(formal::Part, Seq<Role>)>::empty(),
{
    assert forall|of: Parts| #[trigger] (nothing + of) == of by {
        assert(nothing + of =~= of);
    }
    assert forall|of: Parts| #[trigger] (of + Seq::empty()) == of by {
        assert(of + Seq::empty() =~= of);
    }
    assert(nothing =~= Seq::empty());
}

/// The parts of the last of several come last.
pub(crate) proof fn lemma_flat<T>(of: Seq<Seq<T>>, n: int)
    requires
        0 <= n < of.len(),
    ensures
        of.take(n + 1).flatten() == of.take(n).flatten() + of[n],
        of.take(0).flatten() == Seq::<T>::empty(),
        of.take(of.len() as int) == of,
{
    assert(of.take(n + 1) =~= of.take(n).push(of[n]));
    of.take(n).lemma_flatten_push(of[n]);
    assert(of.take(0) =~= Seq::empty());
    assert(of.take(of.len() as int) =~= of);
}

} // verus!

/// A function that adds parts to a list: which, as the definition has them.
macro_rules! adds {
    ($(#[$doc:meta])* $name:ident($all:ident, $of:ident: $t:ty $(, $x:ident: $xt:ty)*) => $spec:expr, $body:block) => {
        $(#[$doc])*
        #[verus_spec(
            ensures
                owns(final($all)@) == owns(old($all)@) + $spec,
        )]
        pub(crate) fn $name<'a>($all: &mut Vec<Own<'a>>, $of: &'a $t $(, $x: $xt)*) $body
    };
}

#[verus_spec(
    ensures
        owns(final(all)@) == owns(old(all)@).push((part_of(part), under(role))),
)]
fn add<'a>(all: &mut Vec<Own<'a>>, part: Part<'a>, role: Option<Role>) {
    all.push(Own { part, role });
    proof! { assert(owns(all@) =~= owns(old(all)@).push((part_of(part), under(role)))); }
}

adds! {
    /// A plan node.
    plan(all, of: Plan, role: Option<Role>) => seq![(formal::Part::Plan(plan_of(*of)), under(role))], {
        add(all, Part::Plan(of), role);
    }
}
adds! {
    /// A term.
    term(all, of: Term) => formal::one_term(term_of(*of)), {
        add(all, Part::Term(of), None);
    }
}
adds! {
    /// A predicate.
    predicate(all, of: Predicate, role: Option<Role>) =>
    seq![(formal::Part::Predicate(predicate_of(*of)), under(role))], {
        add(all, Part::Predicate(of), role);
    }
}
adds! {
    /// A term that may be left out.
    maybe_term(all, of: Option<Term>) => formal::maybe_term(match *of { Some(x) => Some(term_of(x)), None => None }), {
        if let Some(x) = of {
            term(all, x);
        }
    }
}
adds! {
    /// A predicate that may be left out.
    maybe_predicate(all, of: Option<Predicate>) =>
    formal::maybe_predicate(match *of { Some(p) => Some(predicate_of(p)), None => None }), {
        if let Some(p) = of {
            predicate(all, p, None);
        }
    }
}
/// Terms.
#[verus_spec(
    ensures
        owns(final(all)@) == owns(old(all)@) + formal::some_terms(terms_of(*of)),
)]
fn terms<'a>(all: &mut Vec<Own<'a>>, of: &'a Vec<Term>) {
    let mut i: usize = 0;
    proof! { assert((formal::some_terms(terms_of(*of))).take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            (formal::some_terms(terms_of(*of))).len() == of@.len(),
            owns(all@) == owns(old(all)@) + (formal::some_terms(terms_of(*of))).take(i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        term(all, &of[i]);
        i += 1;
        proof! { assert((formal::some_terms(terms_of(*of))).take(i as int) =~= (formal::some_terms(terms_of(*of))).take(i - 1).push((formal::some_terms(terms_of(*of)))[i - 1])); }
    }
    proof! { assert((formal::some_terms(terms_of(*of))).take(i as int) =~= formal::some_terms(terms_of(*of))); }
}
/// The terms of columns.
#[verus_spec(
    ensures
        owns(final(all)@) == owns(old(all)@) + formal::set_terms(columns_of(*of)),
)]
fn columns<'a>(all: &mut Vec<Own<'a>>, of: &'a Vec<(String, Term)>) {
    let mut i: usize = 0;
    proof! { assert((formal::set_terms(columns_of(*of))).take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            (formal::set_terms(columns_of(*of))).len() == of@.len(),
            owns(all@) == owns(old(all)@) + (formal::set_terms(columns_of(*of))).take(i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        term(all, &of[i].1);
        i += 1;
        proof! { assert((formal::set_terms(columns_of(*of))).take(i as int) =~= (formal::set_terms(columns_of(*of))).take(i - 1).push((formal::set_terms(columns_of(*of)))[i - 1])); }
    }
    proof! { assert((formal::set_terms(columns_of(*of))).take(i as int) =~= formal::set_terms(columns_of(*of))); }
}
/// Predicates.
#[verus_spec(
    ensures
        owns(final(all)@) == owns(old(all)@) + formal::some_predicates(predicates_of(*of)),
)]
fn predicates<'a>(all: &mut Vec<Own<'a>>, of: &'a Vec<Predicate>) {
    let mut i: usize = 0;
    proof! { assert((formal::some_predicates(predicates_of(*of))).take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            (formal::some_predicates(predicates_of(*of))).len() == of@.len(),
            owns(all@) == owns(old(all)@) + (formal::some_predicates(predicates_of(*of))).take(i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        predicate(all, &of[i], None);
        i += 1;
        proof! { assert((formal::some_predicates(predicates_of(*of))).take(i as int) =~= (formal::some_predicates(predicates_of(*of))).take(i - 1).push((formal::some_predicates(predicates_of(*of)))[i - 1])); }
    }
    proof! { assert((formal::some_predicates(predicates_of(*of))).take(i as int) =~= formal::some_predicates(predicates_of(*of))); }
}
/// Plans that all stand under the same.
#[verus_spec(
    ensures
        owns(final(all)@) == owns(old(all)@) + formal::plans_under(plans_of(*of), under(role)),
)]
fn plans<'a>(all: &mut Vec<Own<'a>>, of: &'a Vec<Plan>, role: Option<Role>) {
    let mut i: usize = 0;
    proof! { assert((formal::plans_under(plans_of(*of), under(role))).take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            (formal::plans_under(plans_of(*of), under(role))).len() == of@.len(),
            owns(all@) == owns(old(all)@) + (formal::plans_under(plans_of(*of), under(role))).take(i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        plan(all, &of[i], role);
        i += 1;
        proof! { assert((formal::plans_under(plans_of(*of), under(role))).take(i as int) =~= (formal::plans_under(plans_of(*of), under(role))).take(i - 1).push((formal::plans_under(plans_of(*of), under(role)))[i - 1])); }
    }
    proof! { assert((formal::plans_under(plans_of(*of), under(role))).take(i as int) =~= formal::plans_under(plans_of(*of), under(role))); }
}
/// The terms of the keys of an order.
#[verus_spec(
    ensures
        owns(final(all)@) == owns(old(all)@) + formal::key_terms(order_of(*of)),
)]
fn keys<'a>(all: &mut Vec<Own<'a>>, of: &'a Vec<OrderKey>) {
    let mut i: usize = 0;
    proof! { assert((formal::key_terms(order_of(*of))).take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            (formal::key_terms(order_of(*of))).len() == of@.len(),
            owns(all@) == owns(old(all)@) + (formal::key_terms(order_of(*of))).take(i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        term(all, &of[i].by);
        i += 1;
        proof! { assert((formal::key_terms(order_of(*of))).take(i as int) =~= (formal::key_terms(order_of(*of))).take(i - 1).push((formal::key_terms(order_of(*of)))[i - 1])); }
    }
    proof! { assert((formal::key_terms(order_of(*of))).take(i as int) =~= formal::key_terms(order_of(*of))); }
}
/// Steps, of which a forbidden one stops an alert.
#[verus_spec(
    ensures
        owns(final(all)@) == owns(old(all)@) + formal::some_steps(steps_of(*of)),
)]
fn steps<'a>(all: &mut Vec<Own<'a>>, of: &'a Vec<Step>) {
    let mut i: usize = 0;
    proof! { assert((formal::some_steps(steps_of(*of))).take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            (formal::some_steps(steps_of(*of))).len() == of@.len(),
            owns(all@) == owns(old(all)@) + (formal::some_steps(steps_of(*of))).take(i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        add(
            all,
            Part::Step(&of[i]),
            if of[i].forbid {
                Some(Role::Forbidden)
            } else {
                None
            },
        );
        i += 1;
        proof! { assert((formal::some_steps(steps_of(*of))).take(i as int) =~= (formal::some_steps(steps_of(*of))).take(i - 1).push((formal::some_steps(steps_of(*of)))[i - 1])); }
    }
    proof! { assert((formal::some_steps(steps_of(*of))).take(i as int) =~= formal::some_steps(steps_of(*of))); }
}
/// The terms of the keys of several orders.
#[verus_spec(
    ensures
        owns(final(all)@) == owns(old(all)@) + formal::each_order(orders_of(*of)).flatten(),
)]
fn orders<'a>(all: &mut Vec<Own<'a>>, of: &'a Vec<Vec<OrderKey>>) {
    let mut i: usize = 0;
    proof! { lemma_none(formal::each_order(orders_of(*of))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            formal::each_order(orders_of(*of)).len() == of@.len(),
            owns(all@) == owns(old(all)@) + first(formal::each_order(orders_of(*of)), i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { lemma_flat(formal::each_order(orders_of(*of)), i as int); }
        keys(all, &of[i]);
        i += 1;
    }
}
/// The terms of rows.
#[verus_spec(
    ensures
        owns(final(all)@) == owns(old(all)@) + formal::each_row(rows_of(*of)).flatten(),
)]
fn rows<'a>(all: &mut Vec<Own<'a>>, of: &'a Vec<Vec<Term>>) {
    let mut i: usize = 0;
    proof! { lemma_none(formal::each_row(rows_of(*of))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            formal::each_row(rows_of(*of)).len() == of@.len(),
            owns(all@) == owns(old(all)@) + first(formal::each_row(rows_of(*of)), i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { lemma_flat(formal::each_row(rows_of(*of)), i as int); }
        terms(all, &of[i]);
        i += 1;
    }
}
adds! {
    /// The terms of an order, of each candidate where it is open.
    order(all, of: Choice<Vec<OrderKey>>) => formal::order_terms(ordering_of(*of)), {
        match of {
            Choice::Set(of) => keys(all, of),
            Choice::Open(open) => {
                if let Some(of) = &open.candidates {
                    orders(all, of);
                }
            }
        }
    }
}
adds! {
    /// The terms of an aggregate, and its predicate.
    aggregate(all, of: Aggregate) => formal::aggregate_own(aggregate_of(*of)), {
        maybe_term(all, &of.of);
        if let Some(p) = &of.condition {
            predicate(all, p, Some(Role::Optional));
        }
        if let Some(o) = &of.order {
            order(all, o);
        }
    }
}
/// Those of some aggregates.
#[verus_spec(
    ensures
        owns(final(all)@) == owns(old(all)@) + formal::each_aggregate(aggregates_of(*of)).flatten(),
)]
pub(crate) fn aggregates<'a>(all: &mut Vec<Own<'a>>, of: &'a Vec<Aggregate>) {
    let mut i: usize = 0;
    proof! { lemma_none(formal::each_aggregate(aggregates_of(*of))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            formal::each_aggregate(aggregates_of(*of)).len() == of@.len(),
            owns(all@) == owns(old(all)@) + first(formal::each_aggregate(aggregates_of(*of)), i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { lemma_flat(formal::each_aggregate(aggregates_of(*of)), i as int); }
        aggregate(all, &of[i]);
        i += 1;
    }
}
adds! {
    /// The term of an argument.
    argument(all, of: Argument) => formal::argument_own(argument_of(*of)), {
        if let Argument::Term(_, x) = of {
            term(all, x);
        }
    }
}
/// Those of some arguments.
#[verus_spec(
    ensures
        owns(final(all)@) == owns(old(all)@) + formal::each_argument(arguments_of(*of)).flatten(),
)]
fn arguments<'a>(all: &mut Vec<Own<'a>>, of: &'a Vec<Argument>) {
    let mut i: usize = 0;
    proof! { lemma_none(formal::each_argument(arguments_of(*of))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            formal::each_argument(arguments_of(*of)).len() == of@.len(),
            owns(all@) == owns(old(all)@) + first(formal::each_argument(arguments_of(*of)), i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { lemma_flat(formal::each_argument(arguments_of(*of)), i as int); }
        argument(all, &of[i]);
        i += 1;
    }
}
adds! {
    /// The terms of a box's arguments, and what always holds of its answer.
    call(all, of: Opaque) => formal::call_parts(opaque_of(*of)), {
        arguments(all, &of.args);
        if let Some(p) = &of.holds {
            predicate(all, p, None);
        }
    }
}
/// The predicate and the terms of each step of a scan.
#[verus_spec(
    ensures
        owns(final(all)@) == owns(old(all)@) + formal::each_update(updates_of(*of)).flatten(),
)]
fn updates<'a>(all: &mut Vec<Own<'a>>, of: &'a Vec<(Predicate, Vec<(String, Term)>)>) {
    let mut i: usize = 0;
    proof! { lemma_none(formal::each_update(updates_of(*of))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            formal::each_update(updates_of(*of)).len() == of@.len(),
            owns(all@) == owns(old(all)@) + first(formal::each_update(updates_of(*of)), i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { lemma_flat(formal::each_update(updates_of(*of)), i as int); }
        predicate(all, &of[i].0, None);
        columns(all, &of[i].1);
        i += 1;
    }
}
/// Both terms of each pair a join compares.
#[verus_spec(
    ensures
        owns(final(all)@) == owns(old(all)@) + formal::each_pair(ends_of(*of)).flatten(),
)]
fn pairs<'a>(all: &mut Vec<Own<'a>>, of: &'a Vec<(Term, Term)>) {
    let mut i: usize = 0;
    proof! { lemma_none(formal::each_pair(ends_of(*of))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            formal::each_pair(ends_of(*of)).len() == of@.len(),
            owns(all@) == owns(old(all)@) + first(formal::each_pair(ends_of(*of)), i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { lemma_flat(formal::each_pair(ends_of(*of)), i as int); }
        term(all, &of[i].0);
        term(all, &of[i].1);
        i += 1;
    }
}
/// The predicate and the term of each case.
#[verus_spec(
    ensures
        owns(final(all)@) == owns(old(all)@) + formal::each_case(cases_of(*of)).flatten(),
)]
fn cases<'a>(all: &mut Vec<Own<'a>>, of: &'a Vec<(Predicate, Term)>) {
    let mut i: usize = 0;
    proof! { lemma_none(formal::each_case(cases_of(*of))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            formal::each_case(cases_of(*of)).len() == of@.len(),
            owns(all@) == owns(old(all)@) + first(formal::each_case(cases_of(*of)), i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { lemma_flat(formal::each_case(cases_of(*of)), i as int); }
        predicate(all, &of[i].0, None);
        term(all, &of[i].1);
        i += 1;
    }
}
adds! {
    /// The terms of a window.
    reach(all, of: Reach) => formal::reach_terms(reach_of(*of)), {
        if let Reach::Between(from, to) = of {
            term(all, from);
            term(all, to);
        }
    }
}

adds! {
    /// The parts of a function.
    function(all, of: Function) => formal::function_parts(function_of(*of)), {
        match of {
            Function::ListMap { make, .. } => term(all, make),
            Function::ListFilter { condition, .. } => predicate(all, condition, None),
            Function::Bin { origin: Some(origin), .. } => term(all, origin),
            _ => {}
        }
    }
}
adds! {
    /// The term of a frame that spans one.
    span(all, of: Frame) => formal::frame_terms(frame_of(*of)), {
        if let Frame::Span { of, .. } = of {
            term(all, of);
        }
    }
}
adds! {
    /// The plan and the terms of an `until`.
    stop(all, of: Option<Until>) =>
    formal::until_parts(match *of { Some(u) => Some(until_of(u)), None => None }), {
        if let Some(of) = of {
            plan(all, &of.input, Some(Role::Forbidden));
            terms(all, &of.by);
        }
    }
}

adds! {
    /// The terms of some keys.
    by_keys(all, of: Keyed) => formal::some_terms(keyed_of(*of).terms), {
        terms(all, &of.terms);
    }
}
adds! {
    /// The candidates of an open term.
    of_these(all, of: Open<Term>) => match open_term_of(*of).candidates {
        Some(of) => formal::some_terms(of),
        None => Seq::empty(),
    }, {
        if let Some(of) = &of.candidates {
            terms(all, of);
        }
    }
}
adds! {
    /// The candidates of an open predicate.
    of_those(all, of: Open<Predicate>) => match open_predicate_of(*of).candidates {
        Some(of) => formal::some_predicates(of),
        None => Seq::empty(),
    }, {
        if let Some(of) = &of.candidates {
            predicates(all, of);
        }
    }
}
adds! {
    /// The terms of a test.
    test(all, of: Test) => formal::one_term(test_of(*of).test) + formal::some_terms(test_of(*of).values), {
        term(all, &of.test);
        terms(all, &of.values);
    }
}

adds! {
    /// A plan whose rows are parted by keys and put in an order.
    in_order(all, input: Plan, keys: &'a Keyed, by: &'a Choice<Vec<OrderKey>>) =>
    formal::plan(plan_of(*input)) + formal::some_terms(keyed_of(*keys).terms) + formal::order_terms(ordering_of(*by)), {
        plan(all, input, None);
        by_keys(all, keys);
        order(all, by);
    }
}
adds! {
    /// The two sides of a join.
    sides(all, left: Plan, right: &'a Plan, kind: JoinKind) => seq![
        (formal::Part::Plan(plan_of(*left)), formal::left_role(kind)),
        (formal::Part::Plan(plan_of(*right)), formal::right_role(kind)),
    ], {
        let one = match kind {
            JoinKind::Right => Some(Role::Optional),
            JoinKind::Full => Some(Role::Branch),
            _ => None,
        };
        let other = match kind {
            JoinKind::Left => Some(Role::Optional),
            JoinKind::Full => Some(Role::Branch),
            JoinKind::Anti => Some(Role::Forbidden),
            _ => None,
        };
        proof! {
            assert(under(one) == formal::left_role(kind));
            assert(under(other) == formal::right_role(kind));
        }
        plan(all, left, one);
        plan(all, right, other);
    }
}

/// The parts of a node that parts its rows by keys.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        (of is Group
            || of is Window
            || of is Session
            || of is Scan
            || of is Keep) ==> owns(r@) == formal::plan_parts(plan_of(*of)),
)]
fn of_parted(of: &Plan) -> Vec<Own<'_>> {
    let mut all = Vec::new();
    proof! { lemma_alone(owns(all@)); }
    match of {
        Plan::Group {
            input,
            keys: by,
            aggs,
            on_empty,
            ..
        } => {
            proof! { assert(keyed_of(*by).terms == terms_of(by.terms)); }
            let one = by.terms.is_empty() && !matches!(on_empty, Some(Choice::Set(OnEmpty::None)));
            plan(
                &mut all,
                input,
                if one { Some(Role::Optional) } else { None },
            );
            by_keys(&mut all, by);
            aggregates(&mut all, aggs);
        }
        Plan::Window {
            input,
            partition,
            order: by,
            frame,
            before,
            after,
            aggs,
        } => {
            in_order(&mut all, input, partition, by);
            span(&mut all, frame);
            maybe_predicate(&mut all, before);
            maybe_predicate(&mut all, after);
            aggregates(&mut all, aggs);
        }
        Plan::Session {
            input,
            partition,
            order: by,
            time,
            starts,
            ends,
            ..
        } => {
            in_order(&mut all, input, partition, by);
            term(&mut all, time);
            maybe_predicate(&mut all, starts);
            maybe_predicate(&mut all, ends);
        }
        Plan::Scan {
            input,
            partition,
            order: by,
            state,
            steps,
            emit,
        } => {
            in_order(&mut all, input, partition, by);
            columns(&mut all, state);
            updates(&mut all, steps);
            predicate(&mut all, emit, None);
        }
        Plan::Keep {
            input,
            per,
            order: by,
            ..
        } => {
            in_order(&mut all, input, per, by);
        }
        _ => {}
    }
    all
}

/// The parts of a node over several plans, or steps.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        (of is Union
            || of is Join
            || of is Sequence
            || of is Path
            || of is Apply
            || of is Opaque) ==> owns(r@) == formal::plan_parts(plan_of(*of)),
)]
fn of_several(of: &Plan) -> Vec<Own<'_>> {
    let mut all = Vec::new();
    proof! { lemma_alone(owns(all@)); }
    match of {
        Plan::Union { inputs, .. } => {
            plans(
                &mut all,
                inputs,
                if inputs.len() > 1 {
                    Some(Role::Branch)
                } else {
                    None
                },
            );
        }
        Plan::Join {
            kind,
            left,
            right,
            on,
            condition,
            ..
        } => {
            sides(&mut all, left, right, *kind);
            pairs(&mut all, on);
            maybe_predicate(&mut all, condition);
        }
        Plan::Sequence {
            steps: of,
            order: by,
            until,
            ..
        } => {
            steps(&mut all, of);
            order(&mut all, by);
            stop(&mut all, until);
        }
        Plan::Path {
            link,
            from,
            to,
            time,
            start,
            end,
            ..
        } => {
            plan(&mut all, link, None);
            term(&mut all, from);
            term(&mut all, to);
            maybe_term(&mut all, time);
            maybe_predicate(&mut all, start);
            maybe_predicate(&mut all, end);
        }
        Plan::Apply {
            input,
            params,
            plan: inner,
            left,
            ..
        } => {
            plan(&mut all, input, None);
            plan(
                &mut all,
                inner,
                if *left { Some(Role::Optional) } else { None },
            );
            columns(&mut all, params);
        }
        Plan::Opaque {
            call: of,
            inputs,
            rows: gives,
            ..
        } => {
            plans(
                &mut all,
                inputs,
                if matches!(gives, BoxRows::Any) {
                    Some(Role::Optional)
                } else {
                    None
                },
            );
            call(&mut all, of);
        }
        _ => {}
    }
    all
}

/// The parts of a plan node.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        owns(r@) == formal::plan_parts(plan_of(*of)),
)]
fn of_plan(of: &Plan) -> Vec<Own<'_>> {
    let mut all = Vec::new();
    proof! { lemma_alone(owns(all@)); }
    match of {
        Plan::Source { window, .. } | Plan::Alerts { window, .. } => reach(&mut all, window),
        Plan::Reference { .. } | Plan::Ref { .. } => {}
        Plan::Values { rows: of, .. } => rows(&mut all, of),
        Plan::Filter { input, condition } => {
            plan(&mut all, input, None);
            predicate(&mut all, condition, None);
        }
        Plan::Map { input, set, .. } => {
            plan(&mut all, input, None);
            columns(&mut all, set);
        }
        Plan::Expand { input, .. } | Plan::Write { input, .. } => plan(&mut all, input, None),
        Plan::Hop {
            input,
            time,
            origin,
            ..
        } => {
            plan(&mut all, input, None);
            term(&mut all, time);
            maybe_term(&mut all, origin);
        }
        Plan::Fill {
            input,
            from,
            to,
            set,
            ..
        } => {
            plan(&mut all, input, Some(Role::Optional));
            term(&mut all, from);
            term(&mut all, to);
            columns(&mut all, set);
        }
        Plan::Group { .. }
        | Plan::Window { .. }
        | Plan::Session { .. }
        | Plan::Scan { .. }
        | Plan::Keep { .. } => return of_parted(of),
        Plan::Union { .. }
        | Plan::Join { .. }
        | Plan::Sequence { .. }
        | Plan::Path { .. }
        | Plan::Apply { .. }
        | Plan::Opaque { .. } => return of_several(of),
    }
    all
}

/// The parts of a term.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        owns(r@) == formal::term_parts(term_of(*of)),
)]
fn of_term(of: &Term) -> Vec<Own<'_>> {
    let mut all = Vec::new();
    proof! { lemma_alone(owns(all@)); }
    match of {
        Term::Call(f, args, _) => {
            terms(&mut all, args);
            function(&mut all, f);
        }
        Term::Choose(of, otherwise) => {
            cases(&mut all, of);
            if let Some(x) = otherwise {
                term(&mut all, x);
            }
        }
        Term::Bool(p) => predicate(&mut all, p, None),
        Term::Scalar(p, _, params) => {
            plan(&mut all, p, Some(Role::Optional));
            columns(&mut all, params);
        }
        Term::Opaque(of) => call(&mut all, of),
        Term::Open(open) => of_these(&mut all, open),
        _ => {}
    }
    all
}

/// The parts of a predicate.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        owns(r@) == formal::predicate_parts(predicate_of(*of)),
)]
fn of_predicate(of: &Predicate) -> Vec<Own<'_>> {
    let mut all = Vec::new();
    proof! { lemma_alone(owns(all@)); }
    match of {
        Predicate::All(of) | Predicate::Any(of) => predicates(&mut all, of),
        Predicate::Not(p) | Predicate::Settle(p) => predicate(&mut all, p, None),
        Predicate::Lit(_) => {}
        Predicate::Present(x, _) | Predicate::Truth(x) => term(&mut all, x),
        Predicate::Some(x, _, p) | Predicate::Every(x, _, p) => {
            term(&mut all, x);
            predicate(&mut all, p, None);
        }
        Predicate::Test(t) => test(&mut all, t),
        Predicate::Open(open) => of_those(&mut all, open),
    }
    all
}

/// The parts of a part: those it holds itself, in the definition's order.
#[verus_spec(r =>
    ensures
        owns(r@) == formal::parts(part_of(of)),
)]
pub fn parts(of: Part<'_>) -> Vec<Own<'_>> {
    match of {
        Part::Plan(p) => of_plan(p),
        Part::Step(s) => {
            let mut all = Vec::new();
            proof! { lemma_alone(owns(all@)); }
            plan(&mut all, &s.input, None);
            terms(&mut all, &s.by);
            maybe_predicate(&mut all, &s.condition);
            all
        }
        Part::Predicate(p) => of_predicate(p),
        Part::Term(x) => of_term(x),
    }
}

adds! {
    /// The terms of a cap's order.
    of_cap(all, of: Option<Cap>) => cap_terms(match *of { Some(v) => Some(cap_of(v)), None => None }), {
        if let Some(of) = of {
            if let Some(by) = &of.order {
                order(all, by);
            }
        }
    }
}
adds! {
    /// The terms by which an alert is not raised again.
    of_dedup(all, of: Option<Dedup>) => dedup_terms(match *of { Some(v) => Some(dedup_of(v)), None => None }), {
        match of {
            Some(Dedup::SameValues(of, _) | Dedup::Joins(_, _, of)) => terms(all, of),
            _ => {}
        }
    }
}
adds! {
    /// Terms that may be left out.
    of_consumed(all, of: Option<Vec<Term>>) => maybe_terms(match *of { Some(v) => Some(terms_of(v)), None => None }), {
        if let Some(of) = of {
            terms(all, of);
        }
    }
}
adds! {
    /// The terms of a suppression's key.
    of_suppression(all, of: Option<(Choice<i64>, Keyed, bool)>) =>
    suppression_terms(match *of { Some(v) => Some((span_of(v.0), keyed_of(v.1), v.2)), None => None }), {
        if let Some(of) = of {
            by_keys(all, &of.1);
        }
    }
}

/// The terms that decide which alerts a rule raises, and with which rows.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        owns(r@) == deciding(alert_of(*of)),
)]
pub(crate) fn parts_deciding(of: &Alert) -> Vec<Own<'_>> {
    let mut all = Vec::new();
    proof! { lemma_alone(owns(all@)); }
    terms(&mut all, &of.group_by);
    of_cap(&mut all, &of.cap);
    of_dedup(&mut all, &of.dedup);
    of_consumed(&mut all, &of.consumes);
    of_suppression(&mut all, &of.suppression);
    all
}

/// The parts of the alert level that are terms.
#[verus_spec(r =>
    ensures
        owns(r@) == alert_parts(alert_of(*of)),
)]
pub fn parts_of_alert(of: &Alert) -> Vec<Own<'_>> {
    let mut all = parts_deciding(of);
    columns(&mut all, &of.payload);
    all
}

/// Some terms, as parts.
#[verus_spec(r =>
    ensures
        owns(r@) == formal::some_terms(terms_of(*of)),
)]
pub(crate) fn parts_of_terms(of: &Vec<Term>) -> Vec<Own<'_>> {
    let mut all = Vec::new();
    proof! { lemma_alone(owns(all@)); }
    terms(&mut all, of);
    all
}
