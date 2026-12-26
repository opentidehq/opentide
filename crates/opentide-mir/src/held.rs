//! What an evaluation reads is a part of a well-formed module (specs/mir.md,
//! "Validity"), so each rule that `check` holds a part to is true of it.
use vstd::prelude::*;

use opentide_semantics::formed::{
    aggregate_well, aggregates_well, alert_opens, alert_parts, alert_well, call_of, cap_opens,
    cap_terms, dedup_opens, dedup_terms, each_guardrail, holds_open, holds_part, maybe_terms,
    part_holds, plan_well, predicate_well, schedule_opens, suppression_opens, suppression_terms,
    term_well, well_formed,
};
use opentide_semantics::module as means;
use opentide_semantics::part::{
    At, Opens, Part, Parts, Role, Way, agg_opens, aggregate_opens, aggregate_own, aggregate_parts,
    call_parts, each_aggregate_opens, each_argument, each_case, each_key, each_order,
    each_order_opens, each_pair, each_row, each_update, frame_opens, frame_terms, function_parts,
    key_opens, key_terms, left_role, maybe_order_opens, maybe_predicate, one_predicate, one_term,
    open_if, open_in, opens, order_opens, order_terms, part_at, parts, plan, plan_parts,
    plan_under, plans_under, predicate_parts, reach_terms, right_role, set_terms, some_predicates,
    some_steps, some_terms, term_parts, until_opens, until_parts,
};
use opentide_semantics::provenance::lemma_part_at;
use opentide_semantics::value::Text;

#[cfg(verus_keep_ghost)]
use crate::by_key::missing_if;
use crate::given::{
    Given, are_open, asks_box, asks_open, asks_order, asks_table, calls_box, lemma_asks_open,
    lemma_open_both, lemma_open_flat, reads_table,
};
use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::option::{chosen_if, limit_of_if, span_of_if};
use crate::scope::Here;
use crate::view::*;

verus! {

/// Whether these are parts of a well-formed module.
#[verifier::opaque]
pub open spec fn are_parts(m: means::Module, of: Parts) -> bool {
    &&& well_formed(m)
    &&& forall|i: int| 0 <= i < of.len() ==> holds_part(m, (#[trigger] of[i]).0)
}

/// Whether what is given is given for the module that runs, which is well
/// formed.
pub open(crate) spec fn is_home(w: Here) -> bool {
    &&& well_formed(module_of(*w.module))
    &&& w.env.module == Some(w.module)
}

/// Whether these are parts of the module that runs, which is well formed.
pub open(crate) spec fn all_held(w: Here, of: Parts) -> bool {
    &&& are_parts(module_of(*w.module), of)
    &&& w.env.module == Some(w.module)
}

/// The module that runs is well formed where some parts of it are held.
pub(crate) proof fn lemma_home(w: Here, of: Parts)
    requires
        all_held(w, of),
    ensures
        is_home(w),
{
    reveal(are_parts);
}

/// The open values that a held part has itself are the module's.
pub(crate) proof fn lemma_opens(w: Here, of: Part, roles: Seq<Role>)
    requires
        all_held(w, seq![(of, roles)]),
    ensures
        are_open(*w.env, opens(of)),
{
    reveal(are_parts);
    reveal(are_open);
    let m = module_of(*w.module);
    assert(seq![(of, roles)][0].0 == of);
    assert(holds_part(m, of));
    assert forall|i: int| 0 <= i < opens(of).len() implies holds_open(
        m,
        #[trigger] opens(of)[i],
    ) by {
        assert(opens(of).contains(opens(of)[i]));
    }
}

/// So are those of the alert level.
pub(crate) proof fn lemma_alert_opens(w: Here, rule: Alert)
    requires
        is_home(w),
        module_of(*w.module).alert == Some(alert_of(rule)),
    ensures
        are_open(*w.env, alert_opens(alert_of(rule))),
{
    reveal(are_open);
    let all = alert_opens(alert_of(rule));
    assert forall|i: int| 0 <= i < all.len() implies holds_open(
        module_of(*w.module),
        #[trigger] all[i],
    ) by {
        assert(all.contains(all[i]));
    }
}

/// The table that a held `reference` reads is one the module asks for.
pub(crate) proof fn lemma_table(w: Here, p: Plan)
    requires
        all_held(w, plan(plan_of(p))),
    ensures
        p matches Plan::Reference { name, .. } ==> asks_table(*w.env, name@),
{
    reveal(are_parts);
    reveal(asks_table);
    reveal(reads_table);
    let of = Part::Plan(plan_of(p));
    assert(plan(plan_of(p))[0].0 == of);
    assert(holds_part(module_of(*w.module), of));
}

/// So is the box that a held part calls.
pub(crate) proof fn lemma_box_asked(w: Here, of: Part, roles: Seq<Role>)
    requires
        all_held(w, seq![(of, roles)]),
    ensures
        call_of(of) matches Some(call) ==> asks_box(*w.env, call.name),
{
    reveal(are_parts);
    reveal(asks_box);
    reveal(calls_box);
    assert(seq![(of, roles)][0].0 == of);
    assert(holds_part(module_of(*w.module), of));
}

/// The open values that an aggregate has itself.
pub open spec fn own_opens(a: means::Aggregate) -> Opens {
    open_in(a.skip_missing) + open_if(a.max) + maybe_order_opens(a.order) + agg_opens(a.agg)
}

/// Those of each of some aggregates.
pub(crate) proof fn lemma_aggregate_opens(g: Given, of: Vec<Aggregate>, i: int)
    requires
        are_open(g, aggregate_opens(aggregates_of(of))),
        0 <= i < of@.len(),
    ensures
        are_open(g, own_opens(aggregate_of(of@[i]))),
{
    lemma_open_flat(g, each_aggregate_opens(aggregates_of(of)), i);
    assert(each_aggregate_opens(aggregates_of(of))[i] == own_opens(aggregate_of(of@[i])));
}

/// Those of the keys of an order.
pub open spec fn keys_opens(keys: Vec<OrderKey>) -> Opens {
    each_key(order_of(keys)).flatten()
}

/// Those of each key of an order.
pub(crate) proof fn lemma_key_opens(g: Given, keys: Vec<OrderKey>, i: int)
    requires
        are_open(g, keys_opens(keys)),
        0 <= i < keys@.len(),
    ensures
        are_open(g, open_in(chosen(keys@[i].dir))),
        are_open(g, open_in(chosen(keys@[i].missing))),
{
    lemma_open_flat(g, each_key(order_of(keys)), i);
    let key = order_key_of(keys@[i]);
    assert(each_key(order_of(keys))[i] == open_in(key.dir) + open_in(key.missing));
    lemma_open_both(g, open_in(key.dir), open_in(key.missing));
}

/// Those of an order: its own, and those of the keys of each candidate.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_order_opens(g: Given, order: Choice<Vec<OrderKey>>)
    requires
        are_open(g, order_opens(ordering_of(order))),
    ensures
        match order {
            Choice::Set(keys) => are_open(g, keys_opens(keys)),
            Choice::Open(open) => {
                &&& asks_open(g, open.id@)
                &&& open.candidates is None ==> asks_order(g, open.id@)
                &&& open.candidates matches Some(all) ==> forall|i: int|
                    0 <= i < all@.len() ==> are_open(g, keys_opens(#[trigger] all@[i]))
            },
        },
{
    match order {
        Choice::Set(keys) => {
            lemma_open_both(g, open_in(ordering_of(order)), keys_opens(keys));
        },
        Choice::Open(open) => {
            let of = open_ordering_of(open);
            assert(ordering_of(order) == means::Choice::Open(of));
            let more = match of.candidates {
                Some(all) => each_order_opens(all).flatten(),
                None => Seq::empty(),
            };
            lemma_open_both(g, open_in(ordering_of(order)), more);
            lemma_asks_open(g, of);
            if let Some(all) = open.candidates {
                let each = each_order_opens(orders_of(all));
                assert(of.candidates == Some(orders_of(all)));
                assert forall|i: int| 0 <= i < all@.len() implies are_open(
                    g,
                    keys_opens(#[trigger] all@[i]),
                ) by {
                    lemma_open_flat(g, each, i);
                    assert(each[i] == keys_opens(all@[i]));
                }
            }
        },
    }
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
            0 <= k < alert_parts(rule).len() && #[trigger] part_at(alert_parts(rule)[k].0, way)
                == Some(of);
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
    lemma_one(m, plans_under(plans_of(xs), roles), i, Part::Plan(plan_of(xs@[i])), Seq::empty());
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

/// The term, or none.
pub open spec fn maybe_term_held(m: means::Module, x: Option<Term>) -> bool {
    x matches Some(x) ==> are_parts(m, one_term(term_of(x)))
}

/// The predicate, or none.
pub open spec fn maybe_held(m: means::Module, p: Option<Predicate>) -> bool {
    p matches Some(p) ==> are_parts(m, one_predicate(predicate_of(p)))
}

/// What a plan node holds is held, each by its name.
pub open spec fn plan_opened(m: means::Module, p: Plan) -> bool {
    match p {
        Plan::Source { window, .. } | Plan::Alerts { window, .. } => are_parts(
            m,
            reach_terms(reach_of(window)),
        ),
        Plan::Reference { .. } | Plan::Ref { .. } => true,
        Plan::Values { rows, .. } => are_parts(m, each_row(rows_of(rows)).flatten()),
        Plan::Filter { input, condition } => {
            &&& are_parts(m, plan(plan_of(*input)))
            &&& are_parts(m, one_predicate(predicate_of(condition)))
        },
        Plan::Map { input, set, .. } => {
            &&& are_parts(m, plan(plan_of(*input)))
            &&& are_parts(m, set_terms(columns_of(set)))
        },
        Plan::Expand { input, .. } | Plan::Write { input, .. } => are_parts(
            m,
            plan(plan_of(*input)),
        ),
        Plan::Hop { input, time, origin, .. } => {
            &&& are_parts(m, plan(plan_of(*input)))
            &&& are_parts(m, one_term(term_of(time)))
            &&& maybe_term_held(m, origin)
        },
        Plan::Union { inputs, .. } => are_parts(m, plans_under(plans_of(inputs), Seq::empty())),
        Plan::Group { input, keys, aggs, .. } => {
            &&& are_parts(m, plan(plan_of(*input)))
            &&& are_parts(m, some_terms(terms_of(keys.terms)))
            &&& are_parts(m, aggregate_parts(aggregates_of(aggs)))
        },
        Plan::Window { input, partition, order, frame, before, after, aggs } => {
            &&& are_parts(m, plan(plan_of(*input)))
            &&& are_parts(m, some_terms(terms_of(partition.terms)))
            &&& are_parts(m, order_terms(ordering_of(order)))
            &&& are_parts(m, frame_terms(frame_of(frame)))
            &&& maybe_held(m, before)
            &&& maybe_held(m, after)
            &&& are_parts(m, aggregate_parts(aggregates_of(aggs)))
        },
        Plan::Session { input, partition, order, time, starts, ends, .. } => {
            &&& are_parts(m, plan(plan_of(*input)))
            &&& are_parts(m, some_terms(terms_of(partition.terms)))
            &&& are_parts(m, order_terms(ordering_of(order)))
            &&& are_parts(m, one_term(term_of(time)))
            &&& maybe_held(m, starts)
            &&& maybe_held(m, ends)
        },
        Plan::Scan { input, partition, order, state, steps, emit } => {
            &&& are_parts(m, plan(plan_of(*input)))
            &&& are_parts(m, some_terms(terms_of(partition.terms)))
            &&& are_parts(m, order_terms(ordering_of(order)))
            &&& are_parts(m, set_terms(columns_of(state)))
            &&& are_parts(m, each_update(updates_of(steps)).flatten())
            &&& are_parts(m, one_predicate(predicate_of(emit)))
        },
        Plan::Fill { input, from, to, set, .. } => {
            &&& are_parts(m, plan(plan_of(*input)))
            &&& are_parts(m, one_term(term_of(from)))
            &&& are_parts(m, one_term(term_of(to)))
            &&& are_parts(m, set_terms(columns_of(set)))
        },
        Plan::Keep { input, per, order, .. } => {
            &&& are_parts(m, plan(plan_of(*input)))
            &&& are_parts(m, some_terms(terms_of(per.terms)))
            &&& are_parts(m, order_terms(ordering_of(order)))
        },
        Plan::Join { left, right, on, condition, .. } => {
            &&& are_parts(m, plan(plan_of(*left)))
            &&& are_parts(m, plan(plan_of(*right)))
            &&& are_parts(m, each_pair(ends_of(on)).flatten())
            &&& maybe_held(m, condition)
        },
        Plan::Sequence { steps, order, until, .. } => {
            &&& are_parts(m, some_steps(steps_of(steps)))
            &&& are_parts(m, order_terms(ordering_of(order)))
            &&& until matches Some(until) ==> are_parts(m, plan(plan_of(*until.input)))
                && are_parts(m, some_terms(terms_of(until.by)))
        },
        Plan::Path { link, from, to, time, start, end, .. } => {
            &&& are_parts(m, plan(plan_of(*link)))
            &&& are_parts(m, one_term(term_of(from)))
            &&& are_parts(m, one_term(term_of(to)))
            &&& maybe_term_held(m, time)
            &&& maybe_held(m, start)
            &&& maybe_held(m, end)
        },
        Plan::Apply { input, params, plan: inner, .. } => {
            &&& are_parts(m, plan(plan_of(*input)))
            &&& are_parts(m, plan(plan_of(*inner)))
            &&& are_parts(m, set_terms(columns_of(params)))
        },
        Plan::Opaque { call, inputs, .. } => {
            &&& are_parts(m, plans_under(plans_of(inputs), Seq::empty()))
            &&& are_parts(m, call_parts(opaque_of(call)))
        },
    }
}

/// The same plans under something else.
proof fn lemma_plans_held(m: means::Module, of: Seq<means::Plan>, roles: Seq<Role>)
    requires
        are_parts(m, plans_under(of, roles)),
    ensures
        are_parts(m, plans_under(of, Seq::empty())),
{
    reveal(are_parts);
    let (a, b) = (plans_under(of, roles), plans_under(of, Seq::empty()));
    assert forall|i: int| 0 <= i < b.len() implies holds_part(m, (#[trigger] b[i]).0) by {
        assert(holds_part(m, a[i].0));
    }
}

/// A `group` opened.
#[verifier::spinoff_prover]
proof fn lemma_group(m: means::Module, p: Plan)
    requires
        p is Group,
        are_parts(m, plan_parts(plan_of(p))),
    ensures
        plan_opened(m, p),
{
    if let Plan::Group { input: in_plan, keys, aggs, on_empty, .. } = p {
        let input = if keyed_of(keys).terms.len() == 0 && (match on_empty {
            Some(v) => Some(chosen(v)),
            None => None,
        }) != Some(means::Choice::Set(opentide_semantics::words::OnEmpty::None)) {
            plan_under(plan_of(*in_plan), Role::Optional)
        } else {
            plan(plan_of(*in_plan))
        };
        let p0 = input;
        let p1 = some_terms(keyed_of(keys).terms);
        let p2 = aggregate_parts(aggregates_of(aggs));
        lemma_both(m, p0 + p1, p2);
        lemma_both(m, p0, p1);
        assert(plan_parts(plan_of(p)) == p0 + p1 + p2);
        lemma_plan_held(m, plan_of(*in_plan), seq![Role::Optional]);
    }
}

/// A `window` opened.
#[verifier::spinoff_prover]
proof fn lemma_window(m: means::Module, p: Plan)
    requires
        p is Window,
        are_parts(m, plan_parts(plan_of(p))),
    ensures
        plan_opened(m, p),
{
    if let Plan::Window { input, partition, order, frame, before, after, aggs } = p {
        let p0 = plan(plan_of(*input));
        let p1 = some_terms(keyed_of(partition).terms);
        let p2 = order_terms(ordering_of(order));
        let p3 = frame_terms(frame_of(frame));
        let p4 = maybe_predicate(
            match before {
                Some(v) => Some(predicate_of(v)),
                None => None,
            },
        );
        let p5 = maybe_predicate(
            match after {
                Some(v) => Some(predicate_of(v)),
                None => None,
            },
        );
        let p6 = aggregate_parts(aggregates_of(aggs));
        lemma_both(m, p0 + p1 + p2 + p3 + p4 + p5, p6);
        lemma_both(m, p0 + p1 + p2 + p3 + p4, p5);
        lemma_both(m, p0 + p1 + p2 + p3, p4);
        lemma_both(m, p0 + p1 + p2, p3);
        lemma_both(m, p0 + p1, p2);
        lemma_both(m, p0, p1);
        assert(plan_parts(plan_of(p)) == p0 + p1 + p2 + p3 + p4 + p5 + p6);
    }
}

/// A `session` opened.
#[verifier::spinoff_prover]
proof fn lemma_session(m: means::Module, p: Plan)
    requires
        p is Session,
        are_parts(m, plan_parts(plan_of(p))),
    ensures
        plan_opened(m, p),
{
    if let Plan::Session { input, partition, order, time, starts, ends, .. } = p {
        let p0 = plan(plan_of(*input));
        let p1 = some_terms(keyed_of(partition).terms);
        let p2 = order_terms(ordering_of(order));
        let p3 = one_term(term_of(time));
        let p4 = maybe_predicate(
            match starts {
                Some(v) => Some(predicate_of(v)),
                None => None,
            },
        );
        let p5 = maybe_predicate(
            match ends {
                Some(v) => Some(predicate_of(v)),
                None => None,
            },
        );
        lemma_both(m, p0 + p1 + p2 + p3 + p4, p5);
        lemma_both(m, p0 + p1 + p2 + p3, p4);
        lemma_both(m, p0 + p1 + p2, p3);
        lemma_both(m, p0 + p1, p2);
        lemma_both(m, p0, p1);
        assert(plan_parts(plan_of(p)) == p0 + p1 + p2 + p3 + p4 + p5);
    }
}

/// A `scan` opened.
#[verifier::spinoff_prover]
proof fn lemma_scan(m: means::Module, p: Plan)
    requires
        p is Scan,
        are_parts(m, plan_parts(plan_of(p))),
    ensures
        plan_opened(m, p),
{
    if let Plan::Scan { input, partition, order, state, steps, emit } = p {
        let p0 = plan(plan_of(*input));
        let p1 = some_terms(keyed_of(partition).terms);
        let p2 = order_terms(ordering_of(order));
        let p3 = set_terms(columns_of(state));
        let p4 = each_update(updates_of(steps)).flatten();
        let p5 = one_predicate(predicate_of(emit));
        lemma_both(m, p0 + p1 + p2 + p3 + p4, p5);
        lemma_both(m, p0 + p1 + p2 + p3, p4);
        lemma_both(m, p0 + p1 + p2, p3);
        lemma_both(m, p0 + p1, p2);
        lemma_both(m, p0, p1);
        assert(plan_parts(plan_of(p)) == p0 + p1 + p2 + p3 + p4 + p5);
    }
}

/// A `fill` opened.
#[verifier::spinoff_prover]
proof fn lemma_fill(m: means::Module, p: Plan)
    requires
        p is Fill,
        are_parts(m, plan_parts(plan_of(p))),
    ensures
        plan_opened(m, p),
{
    broadcast use {lemma_both, lemma_plan_held};

}

/// A `path` opened.
#[verifier::spinoff_prover]
proof fn lemma_path(m: means::Module, p: Plan)
    requires
        p is Path,
        are_parts(m, plan_parts(plan_of(p))),
    ensures
        plan_opened(m, p),
{
    broadcast use {lemma_both, lemma_plan_held};

}

/// A `sequence` opened.
#[verifier::spinoff_prover]
proof fn lemma_sequence(m: means::Module, p: Plan)
    requires
        p is Sequence,
        are_parts(m, plan_parts(plan_of(p))),
    ensures
        plan_opened(m, p),
{
    if let Plan::Sequence { steps, order, until, .. } = p {
        let of = match until {
            Some(v) => Some(until_of(v)),
            None => None,
        };
        let (p0, p1, p2) = (
            some_steps(steps_of(steps)),
            order_terms(ordering_of(order)),
            until_parts(of),
        );
        assert(plan_parts(plan_of(p)) == p0 + p1 + p2);
        lemma_both(m, p0 + p1, p2);
        lemma_both(m, p0, p1);
        if let Some(until) = until {
            let input = plan_of(*until.input);
            assert(p2 == plan_under(input, Role::Forbidden) + some_terms(terms_of(until.by)));
            lemma_both(m, plan_under(input, Role::Forbidden), some_terms(terms_of(until.by)));
            lemma_plan_held(m, input, seq![Role::Forbidden]);
        }
    }
}

/// A `apply` opened.
#[verifier::spinoff_prover]
proof fn lemma_apply(m: means::Module, p: Plan)
    requires
        p is Apply,
        are_parts(m, plan_parts(plan_of(p))),
    ensures
        plan_opened(m, p),
{
    broadcast use {lemma_both, lemma_plan_held};

}

/// A `hop` opened.
#[verifier::spinoff_prover]
proof fn lemma_hop(m: means::Module, p: Plan)
    requires
        p is Hop,
        are_parts(m, plan_parts(plan_of(p))),
    ensures
        plan_opened(m, p),
{
    broadcast use {lemma_both, lemma_plan_held};

}

/// A `keep` opened.
#[verifier::spinoff_prover]
proof fn lemma_keep(m: means::Module, p: Plan)
    requires
        p is Keep,
        are_parts(m, plan_parts(plan_of(p))),
    ensures
        plan_opened(m, p),
{
    if let Plan::Keep { input, per, order, .. } = p {
        let p0 = plan(plan_of(*input));
        let p1 = some_terms(keyed_of(per).terms);
        let p2 = order_terms(ordering_of(order));
        lemma_both(m, p0 + p1, p2);
        lemma_both(m, p0, p1);
        assert(plan_parts(plan_of(p)) == p0 + p1 + p2);
    }
}

/// A `join` opened.
#[verifier::spinoff_prover]
proof fn lemma_join(m: means::Module, p: Plan)
    requires
        p is Join,
        are_parts(m, plan_parts(plan_of(p))),
    ensures
        plan_opened(m, p),
{
    broadcast use {lemma_both, lemma_plan_held};

    if let Plan::Join { kind, left, right, .. } = p {
        let (a, b) = (
            seq![(Part::Plan(plan_of(*left)), left_role(kind))],
            seq![(Part::Plan(plan_of(*right)), right_role(kind))],
        );
        assert(seq![a[0], b[0]] =~= a + b);
        assert(are_parts(m, a + b));
    }
}

/// A `union` or a box opened.
#[verifier::spinoff_prover]
proof fn lemma_several(m: means::Module, p: Plan)
    requires
        p is Union || p is Opaque,
        are_parts(m, plan_parts(plan_of(p))),
    ensures
        plan_opened(m, p),
{
    broadcast use lemma_both;

    match p {
        Plan::Union { inputs, .. } => {
            lemma_plans_held(
                m,
                plans_of(inputs),
                if plans_of(inputs).len() > 1 {
                    seq![Role::Branch]
                } else {
                    Seq::empty()
                },
            );
        },
        Plan::Opaque { inputs, rows, .. } => {
            lemma_plans_held(
                m,
                plans_of(inputs),
                if rows is Any {
                    seq![Role::Optional]
                } else {
                    Seq::empty()
                },
            );
        },
        _ => {},
    }
}

/// Any other opened.
#[verifier::spinoff_prover]
proof fn lemma_other(m: means::Module, p: Plan)
    requires
        !(p is Group),
        !(p is Window),
        !(p is Session),
        !(p is Scan),
        !(p is Fill),
        !(p is Path),
        !(p is Sequence),
        !(p is Apply),
        !(p is Hop),
        !(p is Keep),
        !(p is Join),
        !(p is Union),
        !(p is Opaque),
        are_parts(m, plan_parts(plan_of(p))),
    ensures
        plan_opened(m, p),
{
    broadcast use {lemma_both, lemma_plan_held};

}

/// A plan node opened.
#[verifier::spinoff_prover]
pub proof fn lemma_plan(m: means::Module, p: Plan)
    requires
        are_parts(m, plan(plan_of(p))),
    ensures
        plan_opened(m, p),
        plan_well(m, plan_of(p)),
{
    hide(plan_opened);
    lemma_opened(m, Part::Plan(plan_of(p)), Seq::empty());
    match p {
        Plan::Group { .. } => lemma_group(m, p),
        Plan::Window { .. } => lemma_window(m, p),
        Plan::Session { .. } => lemma_session(m, p),
        Plan::Scan { .. } => lemma_scan(m, p),
        Plan::Fill { .. } => lemma_fill(m, p),
        Plan::Path { .. } => lemma_path(m, p),
        Plan::Sequence { .. } => lemma_sequence(m, p),
        Plan::Apply { .. } => lemma_apply(m, p),
        Plan::Hop { .. } => lemma_hop(m, p),
        Plan::Keep { .. } => lemma_keep(m, p),
        Plan::Join { .. } => lemma_join(m, p),
        Plan::Union { .. } | Plan::Opaque { .. } => lemma_several(m, p),
        _ => lemma_other(m, p),
    }
}

/// What a term holds is held.
pub open spec fn term_opened(m: means::Module, x: Term) -> bool {
    match x {
        Term::Call(of, args, _) => {
            &&& are_parts(m, some_terms(terms_of(args)))
            &&& are_parts(m, function_parts(function_of(of)))
        },
        Term::Choose(cases, otherwise) => {
            &&& are_parts(m, each_case(cases_of(cases)).flatten())
            &&& otherwise matches Some(x) ==> are_parts(m, one_term(term_of(*x)))
        },
        Term::Bool(p) => are_parts(m, one_predicate(predicate_of(*p))),
        Term::Scalar(p, _, params) => {
            &&& are_parts(m, plan(plan_of(*p)))
            &&& are_parts(m, set_terms(columns_of(params)))
        },
        Term::Opaque(call) => are_parts(m, call_parts(opaque_of(call))),
        Term::Open(open) => open.candidates matches Some(of) ==> are_parts(
            m,
            some_terms(terms_of(of)),
        ),
        _ => true,
    }
}

/// A term opened.
#[verifier::spinoff_prover]
pub proof fn lemma_term(m: means::Module, x: Term)
    requires
        are_parts(m, one_term(term_of(x))),
    ensures
        term_opened(m, x),
        term_well(term_of(x)),
{
    broadcast use {lemma_both, lemma_plan_held};

    lemma_opened(m, Part::Term(term_of(x)), Seq::empty());
    if let Term::Open(open) = x {
        assert(term_parts(term_of(x)) == match open_term_of(open).candidates {
            Some(of) => some_terms(of),
            None => Seq::empty(),
        });
    }
}

/// What a predicate holds is held.
pub open spec fn predicate_opened(m: means::Module, p: Predicate) -> bool {
    match p {
        Predicate::All(of) | Predicate::Any(of) => are_parts(m, some_predicates(predicates_of(of))),
        Predicate::Not(p) | Predicate::Settle(p) => are_parts(m, one_predicate(predicate_of(*p))),
        Predicate::Lit(_) => true,
        Predicate::Present(x, _) | Predicate::Truth(x) => are_parts(m, one_term(term_of(x))),
        Predicate::Some(x, _, p) | Predicate::Every(x, _, p) => {
            &&& are_parts(m, one_term(term_of(x)))
            &&& are_parts(m, one_predicate(predicate_of(*p)))
        },
        Predicate::Test(t) => {
            &&& are_parts(m, one_term(term_of(t.test)))
            &&& are_parts(m, some_terms(terms_of(t.values)))
        },
        Predicate::Open(open) => open.candidates matches Some(of) ==> are_parts(
            m,
            some_predicates(predicates_of(of)),
        ),
    }
}

/// A predicate opened.
#[verifier::spinoff_prover]
pub proof fn lemma_predicate(m: means::Module, p: Predicate)
    requires
        are_parts(m, one_predicate(predicate_of(p))),
    ensures
        predicate_opened(m, p),
        predicate_well(m, predicate_of(p)),
{
    broadcast use lemma_both;

    lemma_opened(m, Part::Predicate(predicate_of(p)), Seq::empty());
    match p {
        Predicate::Test(t) => {
            let of = test_of(t);
            assert(predicate_of(p) == means::Predicate::Test(of));
            assert(of.test == term_of(t.test) && of.values == terms_of(t.values));
        },
        Predicate::Open(open) => {
            assert(predicate_parts(predicate_of(p)) == match open_predicate_of(open).candidates {
                Some(of) => some_predicates(of),
                None => Seq::empty(),
            });
        },
        _ => {},
    }
}

/// What an aggregate reads is held.
pub open spec fn aggregate_opened(m: means::Module, a: Aggregate) -> bool {
    &&& maybe_term_held(m, a.of)
    &&& maybe_held(m, a.condition)
    &&& a.order matches Some(order) ==> are_parts(m, order_terms(ordering_of(order)))
}

/// An aggregate opened.
#[verifier::spinoff_prover]
pub proof fn lemma_aggregate(m: means::Module, a: Aggregate)
    requires
        are_parts(m, aggregate_own(aggregate_of(a))),
    ensures
        aggregate_opened(m, a),
{
    broadcast use lemma_both;

    if let Some(p) = a.condition {
        assert(are_parts(m, seq![(Part::Predicate(predicate_of(p)), seq![Role::Optional])]));
        lemma_one(
            m,
            seq![(Part::Predicate(predicate_of(p)), seq![Role::Optional])],
            0,
            Part::Predicate(predicate_of(p)),
            Seq::empty(),
        );
    }
}

/// The terms of an order are held, whichever candidate it is.
pub open spec fn order_opened(m: means::Module, order: Choice<Vec<OrderKey>>) -> bool {
    match order {
        Choice::Set(keys) => are_parts(m, key_terms(order_of(keys))),
        Choice::Open(open) => open.candidates matches Some(all) ==> forall|i: int|
            0 <= i < all@.len() ==> are_parts(m, key_terms(order_of(#[trigger] all@[i]))),
    }
}

/// An order opened.
#[verifier::spinoff_prover]
pub proof fn lemma_order(m: means::Module, order: Choice<Vec<OrderKey>>)
    requires
        are_parts(m, order_terms(ordering_of(order))),
    ensures
        order_opened(m, order),
{
    if let Choice::Open(open) = order {
        if let Some(all) = open.candidates {
            let each = each_order(orders_of(all));
            assert(open_ordering_of(open).candidates == Some(orders_of(all)));
            assert(ordering_of(order) == means::Choice::Open(open_ordering_of(open)));
            assert forall|i: int| 0 <= i < all@.len() implies are_parts(
                m,
                key_terms(order_of(#[trigger] all@[i])),
            ) by {
                lemma_flat(m, each, i);
                assert(each[i] == key_terms(order_of(all@[i])));
            }
        }
    }
}

/// Each of some aggregates has what it needs. One that a `group` takes, a
/// `window` takes too.
pub proof fn lemma_aggregate_well(of: Vec<Aggregate>, in_window: bool, i: int)
    requires
        aggregates_well(aggregates_of(of), in_window),
        0 <= i < of@.len(),
    ensures
        aggregate_well(aggregate_of(of@[i]), true),
{
    reveal(aggregates_well);
    assert(aggregates_of(of)[i] == aggregate_of(of@[i]));
}

/// A named plan is held.
pub proof fn lemma_named(m: means::Module, name: Text)
    requires
        well_formed(m),
        m.plans.contains_key(name),
    ensures
        are_parts(m, plan(m.plans[name])),
{
    reveal(are_parts);
    let place = At { plan: name, way: Seq::empty() };
    assert(opentide_semantics::part::at(m, place) == Some(Part::Plan(m.plans[name])));
}

/// What the alert level reads is held, each by its name.
pub open spec fn alert_opened(m: means::Module, rule: Alert) -> bool {
    &&& are_parts(m, some_terms(terms_of(rule.group_by)))
    &&& rule.cap matches Some(cap) ==> (cap.order matches Some(order) ==> are_parts(
        m,
        order_terms(ordering_of(order)),
    ))
    &&& are_parts(m, dedup_terms(alert_of(rule).dedup))
    &&& rule.consumes matches Some(of) ==> are_parts(m, some_terms(terms_of(of)))
    &&& rule.suppression matches Some(of) ==> are_parts(m, some_terms(terms_of(of.1.terms)))
    &&& are_parts(m, set_terms(columns_of(rule.payload)))
}

/// The alert level opened.
#[verifier::spinoff_prover]
pub proof fn lemma_alert(m: means::Module, rule: Alert)
    requires
        well_formed(m),
        m.alert == Some(alert_of(rule)),
    ensures
        alert_opened(m, rule),
        alert_well(m, alert_of(rule)),
{
    let of = alert_of(rule);
    let all = alert_parts(of);
    assert(are_parts(m, all)) by {
        reveal(are_parts);
        assert forall|i: int| 0 <= i < all.len() implies holds_part(m, (#[trigger] all[i]).0) by {
            assert(part_at(all[i].0, Seq::empty()) == Some(all[i].0));
        }
    }
    let p0 = some_terms(of.group_by);
    let p1 = cap_terms(of.cap);
    let p2 = dedup_terms(of.dedup);
    let p3 = maybe_terms(of.consumes);
    let p4 = suppression_terms(of.suppression);
    assert(all == p0 + p1 + p2 + p3 + p4 + set_terms(of.payload));
    lemma_both(m, p0 + p1 + p2 + p3 + p4, set_terms(of.payload));
    lemma_both(m, p0 + p1 + p2 + p3, p4);
    lemma_both(m, p0 + p1 + p2, p3);
    lemma_both(m, p0 + p1, p2);
    lemma_both(m, p0, p1);
    if let Some(cap) = rule.cap {
        assert(of.cap == Some(cap_of(cap)));
    }
    if let Some(by) = rule.suppression {
        assert(of.suppression matches Some(o) && o.1 == keyed_of(by.1));
    }
}

/// What has parts of a module that are held is a well-formed one.
pub proof fn lemma_well_formed(m: means::Module, of: Parts)
    requires
        are_parts(m, of),
    ensures
        well_formed(m),
{
    reveal(are_parts);
}

/// A predicate that may be left out, as the one part that it is or none.
pub proof fn lemma_maybe_predicate(m: means::Module, p: Option<Predicate>)
    requires
        well_formed(m),
        maybe_held(m, p),
    ensures
        are_parts(
            m,
            maybe_predicate(
                match p {
                    Some(p) => Some(predicate_of(p)),
                    None => None,
                },
            ),
        ),
{
    reveal(are_parts);
}

/// What a step holds is held, each by its name.
pub open spec fn step_opened(m: means::Module, s: Step) -> bool {
    &&& are_parts(m, plan(plan_of(*s.input)))
    &&& are_parts(m, some_terms(terms_of(s.by)))
    &&& maybe_held(m, s.condition)
}

/// One of some steps opened.
#[verifier::spinoff_prover]
pub proof fn lemma_step_opened(m: means::Module, steps: Vec<Step>, i: int)
    requires
        are_parts(m, some_steps(steps_of(steps))),
        0 <= i < steps@.len(),
    ensures
        step_opened(m, steps@[i]),
{
    lemma_each_step(m, steps, i);
    let s = steps@[i];
    let p0 = plan(plan_of(*s.input));
    let p1 = some_terms(terms_of(s.by));
    let p2 = maybe_predicate(
        match s.condition {
            Some(v) => Some(predicate_of(v)),
            None => None,
        },
    );
    assert(parts(Part::Step(step_of(s))) == p0 + p1 + p2);
    lemma_both(m, p0 + p1, p2);
    lemma_both(m, p0, p1);
}

/// The options of a held `window`, each by its name.
pub(crate) proof fn lemma_window_opens(w: Here, p: Plan)
    requires
        all_held(w, plan(plan_of(p))),
    ensures
        p matches Plan::Window { partition, order, frame, aggs, .. } ==> {
            &&& are_open(*w.env, key_opens(keyed_of(partition)))
            &&& are_open(*w.env, order_opens(ordering_of(order)))
            &&& are_open(*w.env, frame_opens(frame_of(frame)))
            &&& are_open(*w.env, aggregate_opens(aggregates_of(aggs)))
        },
{
    broadcast use lemma_open_both;

    lemma_opens(w, Part::Plan(plan_of(p)), Seq::empty());
}

/// The options of a held `group`, each by its name.
pub(crate) proof fn lemma_group_opens(w: Here, p: Plan)
    requires
        all_held(w, plan(plan_of(p))),
    ensures
        p matches Plan::Group { keys, aggs, max_groups, past, on_empty, .. } ==> {
            &&& are_open(*w.env, key_opens(keyed_of(keys)))
            &&& are_open(*w.env, aggregate_opens(aggregates_of(aggs)))
            &&& are_open(*w.env, open_if(limit_of_if(max_groups)))
            &&& are_open(*w.env, open_if(chosen_if(past)))
            &&& are_open(*w.env, open_if(chosen_if(on_empty)))
        },
{
    broadcast use lemma_open_both;

    lemma_opens(w, Part::Plan(plan_of(p)), Seq::empty());
}

/// The options of a held `sequence`, each by its name.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_sequence_opens(w: Here, p: Plan)
    requires
        all_held(w, plan(plan_of(p))),
    ensures
        p matches Plan::Sequence {
            order,
            in_order,
            reuse,
            ties,
            within,
            edge,
            until,
            settled,
            pick,
            missing,
            list,
            ..
        } ==> {
            &&& are_open(*w.env, order_opens(ordering_of(order)))
            &&& are_open(*w.env, open_in(chosen(in_order)))
            &&& are_open(*w.env, open_in(chosen(reuse)))
            &&& are_open(*w.env, open_in(chosen(ties)))
            &&& are_open(*w.env, open_if(span_of_if(within)))
            &&& are_open(*w.env, open_if(chosen_if(edge)))
            &&& until matches Some(until) ==> are_open(*w.env, open_in(chosen(until.edges)))
            &&& are_open(*w.env, open_if(chosen_if(settled)))
            &&& are_open(*w.env, open_in(chosen(pick)))
            &&& are_open(*w.env, open_if(missing_if(missing)))
            &&& are_open(*w.env, open_in(chosen(list)))
        },
{
    lemma_opens(w, Part::Plan(plan_of(p)), Seq::empty());
    if let Plan::Sequence {
        order,
        in_order,
        reuse,
        ties,
        within,
        edge,
        until,
        settled,
        pick,
        missing,
        list,
        ..
    } = p {
        let p0 = order_opens(ordering_of(order));
        let p1 = open_in(chosen(in_order));
        let p2 = open_in(chosen(reuse));
        let p3 = open_in(chosen(ties));
        let p4 = open_if(span_of_if(within));
        let p5 = open_if(chosen_if(edge));
        let p6 = until_opens(
            match until {
                Some(v) => Some(until_of(v)),
                None => None,
            },
        );
        let p7 = open_if(chosen_if(settled));
        let p8 = open_in(chosen(pick));
        let p9 = open_if(missing_if(missing));
        let p10 = open_in(chosen(list));
        assert(opens(Part::Plan(plan_of(p))) == p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9
            + p10);
        lemma_open_both(*w.env, p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9, p10);
        lemma_open_both(*w.env, p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8, p9);
        lemma_open_both(*w.env, p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7, p8);
        lemma_open_both(*w.env, p0 + p1 + p2 + p3 + p4 + p5 + p6, p7);
        lemma_open_both(*w.env, p0 + p1 + p2 + p3 + p4 + p5, p6);
        lemma_open_both(*w.env, p0 + p1 + p2 + p3 + p4, p5);
        lemma_open_both(*w.env, p0 + p1 + p2 + p3, p4);
        lemma_open_both(*w.env, p0 + p1 + p2, p3);
        lemma_open_both(*w.env, p0 + p1, p2);
        lemma_open_both(*w.env, p0, p1);
    }
}

/// Those of one of some held steps.
pub(crate) proof fn lemma_step_opens(w: Here, steps: Vec<Step>, i: int)
    requires
        all_held(w, some_steps(steps_of(steps))),
        0 <= i < steps@.len(),
    ensures
        are_open(*w.env, opens(Part::Step(step_of(steps@[i])))),
{
    let of = Part::Step(step_of(steps@[i]));
    lemma_one(module_of(*w.module), some_steps(steps_of(steps)), i, of, Seq::empty());
    lemma_opens(w, of, Seq::empty());
}

/// The options of the alert level, each by its name.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_rule_opens(g: Given, rule: Alert)
    requires
        g.module matches Some(m) ==> module_of(*m).alert == Some(alert_of(rule)),
    ensures
        are_open(g, schedule_opens(schedule_of(rule.schedule))),
        are_open(g, open_in(limit_of(rule.trigger.1))),
        are_open(g, cap_opens(alert_of(rule).cap)),
        are_open(g, dedup_opens(alert_of(rule).dedup)),
        are_open(g, suppression_opens(alert_of(rule).suppression)),
        are_open(g, each_guardrail(guardrails_of(rule.guardrails)).flatten()),
{
    broadcast use lemma_open_both;

    let all = alert_opens(alert_of(rule));
    assert(are_open(g, all)) by {
        reveal(are_open);
        if let Some(m) = g.module {
            assert forall|i: int| 0 <= i < all.len() implies holds_open(
                module_of(*m),
                #[trigger] all[i],
            ) by {
                assert(all.contains(all[i]));
            }
        }
    }
}

} // verus!
