//! An empty position is strict: "when a filter's position is empty, no row of
//! `main` is there without a row that passed it" (specs/mir.md, "Position").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::alert::{rows, world};
use crate::env::{Crumb, Env, Fate, Run, Scope, Site, Stop};
#[cfg(verus_keep_ghost)]
use crate::env::{Table, taken};
#[cfg(verus_keep_ghost)]
use crate::formed::{holds_part, part_holds, part_well, well_formed};
#[cfg(verus_keep_ghost)]
use crate::keys::{By, Reads};
#[cfg(verus_keep_ghost)]
use crate::meaning::{
    World, answered, missing_key, ordering, pred, reads, sequence_of, step, steps, table, tables,
};
use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::nodes;
#[cfg(verus_keep_ghost)]
use crate::part::*;
use crate::part::{At, Part, Parts, Way};
#[cfg(verus_keep_ghost)]
use crate::sequence::StepOf;
#[cfg(verus_keep_ghost)]
use crate::spent::*;
use crate::truth::Truth;
#[cfg(verus_keep_ghost)]
use crate::unfilled::nothing_in_sequence;
use crate::value::Text;
use crate::words::*;

verus! {

/// Whether a plan gives no row in a run, wherever it stands.
#[verifier::opaque]
pub open spec fn gives_nothing(m: Module, e: Env, run: Run, p: Plan) -> bool {
    forall|left: nat, at: Scope|
        none(#[trigger] table(World { module: m, env: e, run, left }, p, at))
}

/// The same for what a step takes, and for a plan; no other part gives rows.
pub open spec fn is_spent(m: Module, e: Env, run: Run, of: Part) -> bool {
    match of {
        Part::Plan(p) => gives_nothing(m, e, run, p),
        Part::Step(s) => gives_nothing(m, e, run, *s.input),
        _ => false,
    }
}

/// Whether a part stands under something, if it is a plan or a step.
spec fn is_under(of: (Part, Seq<Role>)) -> bool {
    of.0 is Plan || of.0 is Step ==> of.1.len() > 0
}

/// Whether every plan and step among some parts stands under something.
#[verifier::opaque]
spec fn quiet(of: Parts) -> bool {
    forall|i: int| 0 <= i < of.len() ==> is_under(#[trigger] of[i])
}

/// Whether some parts are a plan, under nothing, and quiet ones.
#[verifier::opaque]
spec fn headed(of: Parts, p: Plan) -> bool {
    &&& of.len() > 0
    &&& of[0] == (Part::Plan(p), Seq::<Role>::empty())
    &&& forall|i: int| 0 < i < of.len() ==> is_under(#[trigger] of[i])
}

broadcast proof fn quiet_and(a: Parts, b: Parts)
    requires
        quiet(a),
        quiet(b),
    ensures
        #[trigger] quiet(a + b),
{
    reveal(quiet);
    assert forall|i: int| 0 <= i < (a + b).len() implies is_under(#[trigger] (a + b)[i]) by {
        if i < a.len() {
            assert((a + b)[i] == a[i]);
        } else {
            assert((a + b)[i] == b[i - a.len()]);
        }
    }
}

broadcast proof fn headed_and(a: Parts, b: Parts, p: Plan)
    requires
        headed(a, p),
        quiet(b),
    ensures
        #[trigger] headed(a + b, p),
{
    reveal(quiet);
    reveal(headed);
    assert forall|i: int| 0 < i < (a + b).len() implies is_under(#[trigger] (a + b)[i]) by {
        if i < a.len() {
            assert((a + b)[i] == a[i]);
        } else {
            assert((a + b)[i] == b[i - a.len()]);
        }
    }
}

broadcast proof fn headed_plan(p: Plan)
    ensures
        #[trigger] headed(plan(p), p),
{
    reveal(headed);
}

proof fn lemma_quiet_flat(of: Seq<Parts>)
    requires
        forall|i: int| 0 <= i < of.len() ==> quiet(#[trigger] of[i]),
    ensures
        quiet(of.flatten()),
    decreases of.len(),
{
    reveal(quiet);
    if of.len() > 0 {
        let rest = of.drop_first();
        assert forall|i: int| 0 <= i < rest.len() implies quiet(#[trigger] rest[i]) by {
            assert(rest[i] == of[i + 1]);
        }
        lemma_quiet_flat(rest);
        quiet_and(of.first(), rest.flatten());
        assert(of.first() == of[0]);
    }
}

broadcast proof fn quiet_terms(of: Seq<Term>)
    ensures
        #[trigger] quiet(some_terms(of)),
{
    reveal(quiet);
}

broadcast proof fn quiet_term(x: Term)
    ensures
        #[trigger] quiet(one_term(x)),
{
    reveal(quiet);
}

broadcast proof fn quiet_maybe_term(x: Option<Term>)
    ensures
        #[trigger] quiet(maybe_term(x)),
{
    reveal(quiet);
}

broadcast proof fn quiet_predicate(p: Predicate)
    ensures
        #[trigger] quiet(one_predicate(p)),
{
    reveal(quiet);
}

broadcast proof fn quiet_maybe_predicate(p: Option<Predicate>)
    ensures
        #[trigger] quiet(maybe_predicate(p)),
{
    reveal(quiet);
}

broadcast proof fn quiet_predicates(of: Seq<Predicate>)
    ensures
        #[trigger] quiet(some_predicates(of)),
{
    reveal(quiet);
}

broadcast proof fn quiet_sets(of: Seq<(Text, Term)>)
    ensures
        #[trigger] quiet(set_terms(of)),
{
    reveal(quiet);
}

broadcast proof fn quiet_under(p: Plan, role: Role)
    ensures
        #[trigger] quiet(plan_under(p, role)),
{
    reveal(quiet);
}

broadcast proof fn quiet_order(order: Choice<Seq<OrderKey>>)
    ensures
        #[trigger] quiet(order_terms(order)),
{
    reveal(quiet);
    if let Choice::Open(open) = order {
        if let Some(all) = open.candidates {
            lemma_quiet_flat(each_order(all));
        }
    }
}

broadcast proof fn quiet_aggregates(of: Seq<Aggregate>)
    ensures
        #[trigger] quiet(aggregate_parts(of)),
{
    broadcast use {quiet_and, quiet_maybe_term, quiet_order};

    assert forall|i: int| 0 <= i < each_aggregate(of).len() implies quiet(
        #[trigger] each_aggregate(of)[i],
    ) by {
        let a = of[i];
        let own = match a.condition {
            Some(p) => seq![(Part::Predicate(p), seq![Role::Optional])],
            None => Seq::empty(),
        };
        assert(quiet(own)) by {
            reveal(quiet);
        }
        assert(quiet(maybe_order(a.order))) by {
            if a.order is None {
                reveal(quiet);
            }
        }
        assert(quiet(aggregate_own(a)));
    }
    lemma_quiet_flat(each_aggregate(of));
}

broadcast proof fn quiet_call(call: Opaque)
    ensures
        #[trigger] quiet(call_parts(call)),
{
    broadcast use {quiet_and, quiet_predicate};

    assert forall|i: int| 0 <= i < each_argument(call.args).len() implies quiet(
        #[trigger] each_argument(call.args)[i],
    ) by {
        reveal(quiet);
    }
    lemma_quiet_flat(each_argument(call.args));
    if call.holds is None {
        reveal(quiet);
    }
}

broadcast proof fn quiet_updates(of: Seq<(Predicate, Seq<(Text, Term)>)>)
    ensures
        #[trigger] quiet(each_update(of).flatten()),
{
    broadcast use {quiet_and, quiet_predicate, quiet_sets};

    assert forall|i: int| 0 <= i < each_update(of).len() implies quiet(
        #[trigger] each_update(of)[i],
    ) by {
        assert(each_update(of)[i] == one_predicate(of[i].0) + set_terms(of[i].1));
    }
    lemma_quiet_flat(each_update(of));
}

broadcast proof fn quiet_pairs(of: Seq<(Term, Term)>)
    ensures
        #[trigger] quiet(each_pair(of).flatten()),
{
    broadcast use {quiet_and, quiet_term};

    assert forall|i: int| 0 <= i < each_pair(of).len() implies quiet(
        #[trigger] each_pair(of)[i],
    ) by {
        assert(each_pair(of)[i] == one_term(of[i].0) + one_term(of[i].1));
    }
    lemma_quiet_flat(each_pair(of));
}

broadcast proof fn quiet_cases(of: Seq<(Predicate, Term)>)
    ensures
        #[trigger] quiet(each_case(of).flatten()),
{
    broadcast use {quiet_and, quiet_term, quiet_predicate};

    assert forall|i: int| 0 <= i < each_case(of).len() implies quiet(
        #[trigger] each_case(of)[i],
    ) by {
        assert(each_case(of)[i] == one_predicate(of[i].0) + one_term(of[i].1));
    }
    lemma_quiet_flat(each_case(of));
}

broadcast proof fn quiet_rows(of: Seq<Seq<Term>>)
    ensures
        #[trigger] quiet(each_row(of).flatten()),
{
    broadcast use quiet_terms;

    assert forall|i: int| 0 <= i < each_row(of).len() implies quiet(#[trigger] each_row(of)[i]) by {
        assert(each_row(of)[i] == some_terms(of[i]));
    }
    lemma_quiet_flat(each_row(of));
}

broadcast proof fn quiet_reach(reach: Reach)
    ensures
        #[trigger] quiet(reach_terms(reach)),
{
    broadcast use {quiet_and, quiet_term};

    if !(reach is Between) {
        reveal(quiet);
    }
}

broadcast proof fn quiet_frame(frame: Frame)
    ensures
        #[trigger] quiet(frame_terms(frame)),
{
    broadcast use quiet_term;

    if !(frame is Span) {
        reveal(quiet);
    }
}

broadcast proof fn quiet_until(until: Option<Until>)
    ensures
        #[trigger] quiet(until_parts(until)),
{
    broadcast use {quiet_and, quiet_under, quiet_terms};

    if until is None {
        reveal(quiet);
    }
}

broadcast group quiet_parts {
    quiet_and,
    headed_and,
    headed_plan,
    quiet_terms,
    quiet_term,
    quiet_maybe_term,
    quiet_predicate,
    quiet_maybe_predicate,
    quiet_predicates,
    quiet_sets,
    quiet_under,
    quiet_order,
    quiet_aggregates,
    quiet_call,
    quiet_updates,
    quiet_pairs,
    quiet_cases,
    quiet_rows,
    quiet_reach,
    quiet_frame,
    quiet_until,
}

/// Neither a predicate nor a term holds a plan that stands under nothing: a
/// `scalar` is `optional`.
proof fn lemma_quiet(of: Part)
    requires
        of is Term || of is Predicate,
    ensures
        quiet(parts(of)),
{
    broadcast use quiet_parts;

    assert(quiet(Seq::empty())) by {
        reveal(quiet);
    }
}

/// Of a plan that is headed by its input, that is the only one.
proof fn lemma_head(of: Parts, p: Plan, i: int)
    requires
        headed(of, p),
        0 <= i < of.len(),
        of[i].1.len() == 0,
        of[i].0 is Plan || of[i].0 is Step,
    ensures
        of[i].0 == Part::Plan(p),
{
    reveal(headed);
}

/// The input of a node whose rows all come from it.
spec fn fed_by(p: Plan) -> Option<Plan> {
    match p {
        Plan::Filter { input, .. }
        | Plan::Map { input, .. }
        | Plan::Expand { input, .. }
        | Plan::Hop { input, .. }
        | Plan::Window { input, .. }
        | Plan::Session { input, .. }
        | Plan::Scan { input, .. }
        | Plan::Keep { input, .. }
        | Plan::Write { input, .. } => Some(*input),
        Plan::Group { input, keys, on_empty, .. } => if keys.terms.len() == 0 && on_empty != Some(
            Choice::Set(OnEmpty::None),
        ) {
            None
        } else {
            Some(*input)
        },
        Plan::Path { link, .. } => Some(*link),
        _ => None,
    }
}

/// Its parts are its input, and quiet ones.
proof fn lemma_fed_parts(p: Plan)
    requires
        fed_by(p) is Some,
    ensures
        headed(plan_parts(p), fed_by(p)->0),
{
    broadcast use quiet_parts;

}

/// `filter`, where its input gives nothing.
#[verifier::spinoff_prover]
proof fn lemma_fed_filter(m: Module, e: Env, run: Run, p: Plan)
    requires
        p is Filter,
        fed_by(p) is Some,
        part_well(m, Part::Plan(p)),
        gives_nothing(m, e, run, fed_by(p)->0),
    ensures
        gives_nothing(m, e, run, p),
{
    hide(crate::meaning::pred);
    hide(crate::meaning::term);
    hide(crate::meaning::terms);
    hide(crate::meaning::sets);
    hide(crate::meaning::says);
    hide(crate::meaning::keyed);
    hide(crate::meaning::ordering);
    hide(crate::meaning::aggs);
    hide(crate::meaning::frame);
    hide(crate::meaning::moves);
    hide(crate::meaning::reached);
    hide(crate::meaning::written);
    hide(crate::meaning::steps);
    reveal(gives_nothing);
    broadcast use nothing_filtered;

    let input = fed_by(p)->0;
    assert forall|left: nat, at: Scope|
        none(#[trigger] table(World { module: m, env: e, run, left }, p, at)) by {
        assert(none(table(World { module: m, env: e, run, left }, input, at.part(0))));
    }
}

/// `map`, where its input gives nothing.
#[verifier::spinoff_prover]
proof fn lemma_fed_map(m: Module, e: Env, run: Run, p: Plan)
    requires
        p is Map,
        fed_by(p) is Some,
        part_well(m, Part::Plan(p)),
        gives_nothing(m, e, run, fed_by(p)->0),
    ensures
        gives_nothing(m, e, run, p),
{
    hide(crate::meaning::pred);
    hide(crate::meaning::term);
    hide(crate::meaning::terms);
    hide(crate::meaning::sets);
    hide(crate::meaning::says);
    hide(crate::meaning::keyed);
    hide(crate::meaning::ordering);
    hide(crate::meaning::aggs);
    hide(crate::meaning::frame);
    hide(crate::meaning::moves);
    hide(crate::meaning::reached);
    hide(crate::meaning::written);
    hide(crate::meaning::steps);
    reveal(gives_nothing);
    broadcast use nothing_mapped;

    let input = fed_by(p)->0;
    assert forall|left: nat, at: Scope|
        none(#[trigger] table(World { module: m, env: e, run, left }, p, at)) by {
        assert(none(table(World { module: m, env: e, run, left }, input, at.part(0))));
    }
}

/// `expand`, where its input gives nothing.
#[verifier::spinoff_prover]
proof fn lemma_fed_expand(m: Module, e: Env, run: Run, p: Plan)
    requires
        p is Expand,
        fed_by(p) is Some,
        part_well(m, Part::Plan(p)),
        gives_nothing(m, e, run, fed_by(p)->0),
    ensures
        gives_nothing(m, e, run, p),
{
    hide(crate::meaning::pred);
    hide(crate::meaning::term);
    hide(crate::meaning::terms);
    hide(crate::meaning::sets);
    hide(crate::meaning::says);
    hide(crate::meaning::keyed);
    hide(crate::meaning::ordering);
    hide(crate::meaning::aggs);
    hide(crate::meaning::frame);
    hide(crate::meaning::moves);
    hide(crate::meaning::reached);
    hide(crate::meaning::written);
    hide(crate::meaning::steps);
    reveal(gives_nothing);
    broadcast use nothing_flat;

    let input = fed_by(p)->0;
    assert forall|left: nat, at: Scope|
        none(#[trigger] table(World { module: m, env: e, run, left }, p, at)) by {
        assert(none(table(World { module: m, env: e, run, left }, input, at.part(0))));
    }
}

/// `hop`, where its input gives nothing.
#[verifier::spinoff_prover]
proof fn lemma_fed_hop(m: Module, e: Env, run: Run, p: Plan)
    requires
        p is Hop,
        fed_by(p) is Some,
        part_well(m, Part::Plan(p)),
        gives_nothing(m, e, run, fed_by(p)->0),
    ensures
        gives_nothing(m, e, run, p),
{
    hide(crate::meaning::pred);
    hide(crate::meaning::term);
    hide(crate::meaning::terms);
    hide(crate::meaning::sets);
    hide(crate::meaning::says);
    hide(crate::meaning::keyed);
    hide(crate::meaning::ordering);
    hide(crate::meaning::aggs);
    hide(crate::meaning::frame);
    hide(crate::meaning::moves);
    hide(crate::meaning::reached);
    hide(crate::meaning::written);
    hide(crate::meaning::steps);
    reveal(gives_nothing);
    broadcast use nothing_hops;

    let input = fed_by(p)->0;
    assert forall|left: nat, at: Scope|
        none(#[trigger] table(World { module: m, env: e, run, left }, p, at)) by {
        assert(none(table(World { module: m, env: e, run, left }, input, at.part(0))));
    }
}

/// `group`, where its input gives nothing.
#[verifier::spinoff_prover]
proof fn lemma_fed_group(m: Module, e: Env, run: Run, p: Plan)
    requires
        p is Group,
        fed_by(p) is Some,
        part_well(m, Part::Plan(p)),
        gives_nothing(m, e, run, fed_by(p)->0),
    ensures
        gives_nothing(m, e, run, p),
{
    hide(crate::meaning::pred);
    hide(crate::meaning::term);
    hide(crate::meaning::terms);
    hide(crate::meaning::sets);
    hide(crate::meaning::says);
    hide(crate::meaning::keyed);
    hide(crate::meaning::ordering);
    hide(crate::meaning::aggs);
    hide(crate::meaning::frame);
    hide(crate::meaning::moves);
    hide(crate::meaning::reached);
    hide(crate::meaning::written);
    hide(crate::meaning::steps);
    reveal(gives_nothing);
    broadcast use nothing_grouped;

    let input = fed_by(p)->0;
    assert forall|left: nat, at: Scope|
        none(#[trigger] table(World { module: m, env: e, run, left }, p, at)) by {
        assert(none(table(World { module: m, env: e, run, left }, input, at.part(0))));
    }
}

/// `window`, where its input gives nothing.
#[verifier::spinoff_prover]
proof fn lemma_fed_window(m: Module, e: Env, run: Run, p: Plan)
    requires
        p is Window,
        fed_by(p) is Some,
        part_well(m, Part::Plan(p)),
        gives_nothing(m, e, run, fed_by(p)->0),
    ensures
        gives_nothing(m, e, run, p),
{
    hide(crate::meaning::pred);
    hide(crate::meaning::term);
    hide(crate::meaning::terms);
    hide(crate::meaning::sets);
    hide(crate::meaning::says);
    hide(crate::meaning::keyed);
    hide(crate::meaning::ordering);
    hide(crate::meaning::aggs);
    hide(crate::meaning::frame);
    hide(crate::meaning::moves);
    hide(crate::meaning::reached);
    hide(crate::meaning::written);
    hide(crate::meaning::steps);
    reveal(gives_nothing);
    broadcast use nothing_windowed;

    let input = fed_by(p)->0;
    assert forall|left: nat, at: Scope|
        none(#[trigger] table(World { module: m, env: e, run, left }, p, at)) by {
        assert(none(table(World { module: m, env: e, run, left }, input, at.part(0))));
    }
}

/// `session`, where its input gives nothing.
#[verifier::spinoff_prover]
proof fn lemma_fed_session(m: Module, e: Env, run: Run, p: Plan)
    requires
        p is Session,
        fed_by(p) is Some,
        part_well(m, Part::Plan(p)),
        gives_nothing(m, e, run, fed_by(p)->0),
    ensures
        gives_nothing(m, e, run, p),
{
    hide(crate::meaning::pred);
    hide(crate::meaning::term);
    hide(crate::meaning::terms);
    hide(crate::meaning::sets);
    hide(crate::meaning::says);
    hide(crate::meaning::keyed);
    hide(crate::meaning::ordering);
    hide(crate::meaning::aggs);
    hide(crate::meaning::frame);
    hide(crate::meaning::moves);
    hide(crate::meaning::reached);
    hide(crate::meaning::written);
    hide(crate::meaning::steps);
    reveal(gives_nothing);
    broadcast use nothing_in_sessions;

    let input = fed_by(p)->0;
    assert forall|left: nat, at: Scope|
        none(#[trigger] table(World { module: m, env: e, run, left }, p, at)) by {
        assert(none(table(World { module: m, env: e, run, left }, input, at.part(0))));
    }
}

/// `scan`, where its input gives nothing.
#[verifier::spinoff_prover]
proof fn lemma_fed_scan(m: Module, e: Env, run: Run, p: Plan)
    requires
        p is Scan,
        fed_by(p) is Some,
        part_well(m, Part::Plan(p)),
        gives_nothing(m, e, run, fed_by(p)->0),
    ensures
        gives_nothing(m, e, run, p),
{
    hide(crate::meaning::pred);
    hide(crate::meaning::term);
    hide(crate::meaning::terms);
    hide(crate::meaning::sets);
    hide(crate::meaning::says);
    hide(crate::meaning::keyed);
    hide(crate::meaning::ordering);
    hide(crate::meaning::aggs);
    hide(crate::meaning::frame);
    hide(crate::meaning::moves);
    hide(crate::meaning::reached);
    hide(crate::meaning::written);
    hide(crate::meaning::steps);
    reveal(gives_nothing);
    broadcast use nothing_scanned;

    let input = fed_by(p)->0;
    assert forall|left: nat, at: Scope|
        none(#[trigger] table(World { module: m, env: e, run, left }, p, at)) by {
        assert(none(table(World { module: m, env: e, run, left }, input, at.part(0))));
    }
}

/// `keep`, where its input gives nothing.
#[verifier::spinoff_prover]
proof fn lemma_fed_keep(m: Module, e: Env, run: Run, p: Plan)
    requires
        p is Keep,
        fed_by(p) is Some,
        part_well(m, Part::Plan(p)),
        gives_nothing(m, e, run, fed_by(p)->0),
    ensures
        gives_nothing(m, e, run, p),
{
    hide(crate::meaning::pred);
    hide(crate::meaning::term);
    hide(crate::meaning::terms);
    hide(crate::meaning::sets);
    hide(crate::meaning::says);
    hide(crate::meaning::keyed);
    hide(crate::meaning::ordering);
    hide(crate::meaning::aggs);
    hide(crate::meaning::frame);
    hide(crate::meaning::moves);
    hide(crate::meaning::reached);
    hide(crate::meaning::written);
    hide(crate::meaning::steps);
    reveal(gives_nothing);
    broadcast use nothing_kept;

    let input = fed_by(p)->0;
    assert forall|left: nat, at: Scope|
        none(#[trigger] table(World { module: m, env: e, run, left }, p, at)) by {
        assert(none(table(World { module: m, env: e, run, left }, input, at.part(0))));
    }
}

/// `path`, where its input gives nothing.
#[verifier::spinoff_prover]
proof fn lemma_fed_path(m: Module, e: Env, run: Run, p: Plan)
    requires
        p is Path,
        fed_by(p) is Some,
        part_well(m, Part::Plan(p)),
        gives_nothing(m, e, run, fed_by(p)->0),
    ensures
        gives_nothing(m, e, run, p),
{
    hide(crate::meaning::pred);
    hide(crate::meaning::term);
    hide(crate::meaning::terms);
    hide(crate::meaning::sets);
    hide(crate::meaning::says);
    hide(crate::meaning::keyed);
    hide(crate::meaning::ordering);
    hide(crate::meaning::aggs);
    hide(crate::meaning::frame);
    hide(crate::meaning::moves);
    hide(crate::meaning::reached);
    hide(crate::meaning::written);
    hide(crate::meaning::steps);
    reveal(gives_nothing);
    broadcast use nothing_linked;

    let input = fed_by(p)->0;
    assert forall|left: nat, at: Scope|
        none(#[trigger] table(World { module: m, env: e, run, left }, p, at)) by {
        assert(none(table(World { module: m, env: e, run, left }, input, at.part(0))));
    }
}

/// `write`, where its input gives nothing.
#[verifier::spinoff_prover]
proof fn lemma_fed_write(m: Module, e: Env, run: Run, p: Plan)
    requires
        p is Write,
        fed_by(p) is Some,
        part_well(m, Part::Plan(p)),
        gives_nothing(m, e, run, fed_by(p)->0),
    ensures
        gives_nothing(m, e, run, p),
{
    hide(crate::meaning::pred);
    hide(crate::meaning::term);
    hide(crate::meaning::terms);
    hide(crate::meaning::sets);
    hide(crate::meaning::says);
    hide(crate::meaning::keyed);
    hide(crate::meaning::ordering);
    hide(crate::meaning::aggs);
    hide(crate::meaning::frame);
    hide(crate::meaning::moves);
    hide(crate::meaning::reached);
    hide(crate::meaning::written);
    hide(crate::meaning::steps);
    reveal(gives_nothing);

    let input = fed_by(p)->0;
    assert forall|left: nat, at: Scope|
        none(#[trigger] table(World { module: m, env: e, run, left }, p, at)) by {
        assert(none(table(World { module: m, env: e, run, left }, input, at)));
    }
}

/// Where its input gives nothing, so does it.
proof fn lemma_fed(m: Module, e: Env, run: Run, p: Plan)
    requires
        fed_by(p) is Some,
        part_well(m, Part::Plan(p)),
        gives_nothing(m, e, run, fed_by(p)->0),
    ensures
        gives_nothing(m, e, run, p),
{
    match p {
        Plan::Filter { .. } => lemma_fed_filter(m, e, run, p),
        Plan::Map { .. } => lemma_fed_map(m, e, run, p),
        Plan::Expand { .. } => lemma_fed_expand(m, e, run, p),
        Plan::Hop { .. } => lemma_fed_hop(m, e, run, p),
        Plan::Group { .. } => lemma_fed_group(m, e, run, p),
        Plan::Window { .. } => lemma_fed_window(m, e, run, p),
        Plan::Session { .. } => lemma_fed_session(m, e, run, p),
        Plan::Scan { .. } => lemma_fed_scan(m, e, run, p),
        Plan::Keep { .. } => lemma_fed_keep(m, e, run, p),
        Plan::Path { .. } => lemma_fed_path(m, e, run, p),
        Plan::Write { .. } => lemma_fed_write(m, e, run, p),
        _ => {},
    }
}

/// A filter whose predicate is true of no row, at one place.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_filter_at(w: World, p: Plan, at: Scope)
    requires
        p matches Plan::Filter { condition, .. } && forall|at: Scope| #[trigger]
            there(at) ==> pred(w, condition, at) != Ok::<_, Stop>(Truth::True),
    ensures
        none(table(w, p, at)),
{
    hide(crate::meaning::term);
    hide(crate::meaning::terms);
    hide(crate::meaning::sets);
    hide(crate::meaning::says);
    hide(crate::meaning::reads);
    hide(crate::meaning::keyed);
    hide(crate::meaning::ordering);
    hide(crate::meaning::aggs);
    hide(crate::meaning::frame);
    hide(crate::meaning::moves);
    hide(crate::meaning::reached);
    hide(crate::meaning::written);
    hide(crate::meaning::steps);
    hide(crate::meaning::step);
    hide(crate::meaning::tables);
    hide(crate::meaning::answered);
    hide(crate::meaning::arguments);
    hide(crate::meaning::missing_key);
    hide(nodes::filter);
    hide(nodes::map);
    hide(nodes::hop);
    hide(nodes::union);
    hide(nodes::group);
    hide(nodes::window);
    hide(nodes::session);
    hide(nodes::scan);
    hide(nodes::fill);
    hide(nodes::keep);
    hide(nodes::join);
    hide(nodes::apply);
    hide(nodes::path);
    hide(crate::sequence::sequence);
    broadcast use nothing_passed;

}

/// The same, wherever it stands.
proof fn lemma_filter(m: Module, e: Env, run: Run, p: Plan)
    requires
        p matches Plan::Filter { condition, .. } && forall|left: nat, at: Scope| #[trigger]
            pred(World { module: m, env: e, run, left }, condition, at) != Ok::<_, Stop>(
                Truth::True,
            ),
    ensures
        gives_nothing(m, e, run, p),
{
    hide(table);
    hide(pred);
    reveal(gives_nothing);
    assert forall|left: nat, at: Scope|
        none(#[trigger] table(World { module: m, env: e, run, left }, p, at)) by {
        lemma_filter_at(World { module: m, env: e, run, left }, p, at);
    }
}

/// One table without rows, of one input.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_tables(w: World, of: Seq<Plan>, at: Scope)
    requires
        of.len() == 1,
        none(table(w, of[0], at.part(0))),
    ensures
        tables(w, of, at) matches Ok(found) ==> found.len() == 1 && found[0].len() == 0,
{
    hide(crate::meaning::pred);
    hide(crate::meaning::term);
    hide(crate::meaning::terms);
    hide(crate::meaning::sets);
    hide(crate::meaning::says);
    hide(crate::meaning::reads);
    hide(crate::meaning::keyed);
    hide(crate::meaning::ordering);
    hide(crate::meaning::aggs);
    hide(crate::meaning::frame);
    hide(crate::meaning::moves);
    hide(crate::meaning::reached);
    hide(crate::meaning::written);
    hide(crate::meaning::steps);
    hide(crate::meaning::step);
    hide(crate::meaning::answered);
    hide(crate::meaning::arguments);
    hide(crate::meaning::missing_key);
    hide(nodes::filter);
    hide(nodes::map);
    hide(nodes::hop);
    hide(nodes::union);
    hide(nodes::group);
    hide(nodes::window);
    hide(nodes::session);
    hide(nodes::scan);
    hide(nodes::fill);
    hide(nodes::keep);
    hide(nodes::join);
    hide(nodes::apply);
    hide(nodes::path);
    hide(crate::sequence::sequence);
    broadcast use each_is_there;

}

/// A box that answers row by row says nothing of no rows.
proof fn lemma_answered(
    w: World,
    call: Opaque,
    found: Seq<Table>,
    rows: BoxRows,
    sets: Option<Seq<Text>>,
    at: Scope,
)
    requires
        found.len() == 1,
        found[0].len() == 0,
        !(rows is Any),
    ensures
        none(answered(w, call, found, rows, sets, at)),
{
}

/// A `union` of one, at one place.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_union_at(w: World, p: Plan, at: Scope)
    requires
        p matches Plan::Union { inputs, .. } && inputs.len() == 1 && none(
            table(w, inputs[0], at.part(0)),
        ),
    ensures
        none(table(w, p, at)),
{
    hide(crate::meaning::pred);
    hide(crate::meaning::term);
    hide(crate::meaning::terms);
    hide(crate::meaning::sets);
    hide(crate::meaning::says);
    hide(crate::meaning::reads);
    hide(crate::meaning::keyed);
    hide(crate::meaning::ordering);
    hide(crate::meaning::aggs);
    hide(crate::meaning::frame);
    hide(crate::meaning::moves);
    hide(crate::meaning::reached);
    hide(crate::meaning::written);
    hide(crate::meaning::steps);
    hide(crate::meaning::step);
    hide(crate::meaning::arguments);
    hide(crate::meaning::missing_key);
    hide(nodes::filter);
    hide(nodes::map);
    hide(nodes::hop);
    hide(nodes::union);
    hide(nodes::group);
    hide(nodes::window);
    hide(nodes::session);
    hide(nodes::scan);
    hide(nodes::fill);
    hide(nodes::keep);
    hide(nodes::join);
    hide(nodes::apply);
    hide(nodes::path);
    hide(crate::sequence::sequence);
    hide(crate::meaning::answered);
    broadcast use nothing_in_union;

    lemma_tables(w, p->Union_inputs, at);
}

/// A box that answers row by row, at one place.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_box_at(w: World, p: Plan, at: Scope)
    requires
        p matches Plan::Opaque { inputs, rows, .. } && inputs.len() == 1 && !(rows is Any) && none(
            table(w, inputs[0], at.part(0)),
        ),
    ensures
        none(table(w, p, at)),
{
    hide(crate::meaning::reply);
    hide(crate::meaning::said_of_all);
    hide(crate::meaning::said_of_one);
    hide(crate::meaning::pred);
    hide(crate::meaning::term);
    hide(crate::meaning::terms);
    hide(crate::meaning::sets);
    hide(crate::meaning::says);
    hide(crate::meaning::reads);
    hide(crate::meaning::keyed);
    hide(crate::meaning::ordering);
    hide(crate::meaning::aggs);
    hide(crate::meaning::frame);
    hide(crate::meaning::moves);
    hide(crate::meaning::reached);
    hide(crate::meaning::written);
    hide(crate::meaning::steps);
    hide(crate::meaning::step);
    hide(crate::meaning::arguments);
    hide(crate::meaning::missing_key);
    hide(nodes::filter);
    hide(nodes::map);
    hide(nodes::hop);
    hide(nodes::union);
    hide(nodes::group);
    hide(nodes::window);
    hide(nodes::session);
    hide(nodes::scan);
    hide(nodes::fill);
    hide(nodes::keep);
    hide(nodes::join);
    hide(nodes::apply);
    hide(nodes::path);
    hide(crate::sequence::sequence);
    if let Plan::Opaque { call, inputs, rows, sets } = p {
        lemma_tables(w, inputs, at);
        if let Ok(found) = tables(w, inputs, at) {
            let says = answered(w, call, found, rows, sets, at.part(9));
            assert(table(w, p, at) == says);
            assert(none(says)) by {
                lemma_answered(w, call, found, rows, sets, at.part(9));
            }
        } else {
            assert(table(w, p, at) is Err);
        }
    }
}

/// The same, wherever it stands.
proof fn lemma_one_input(m: Module, e: Env, run: Run, p: Plan)
    requires
        match p {
            Plan::Union { inputs, .. } => inputs.len() == 1 && gives_nothing(m, e, run, inputs[0]),
            Plan::Opaque { inputs, rows, .. } => inputs.len() == 1 && !(rows is Any)
                && gives_nothing(m, e, run, inputs[0]),
            _ => false,
        },
    ensures
        gives_nothing(m, e, run, p),
{
    hide(table);
    reveal(gives_nothing);
    assert forall|left: nat, at: Scope|
        none(#[trigger] table(World { module: m, env: e, run, left }, p, at)) by {
        let w = World { module: m, env: e, run, left };
        match p {
            Plan::Union { inputs, .. } => {
                assert(none(table(w, inputs[0], at.part(0))));
                lemma_union_at(w, p, at);
            },
            Plan::Opaque { inputs, .. } => {
                assert(none(table(w, inputs[0], at.part(0))));
                lemma_box_at(w, p, at);
            },
            _ => {},
        }
    }
}

/// A join on a side that it needs.
#[verifier::spinoff_prover]
proof fn lemma_join(m: Module, e: Env, run: Run, p: Plan, first: bool)
    requires
        p matches Plan::Join { kind, left, right, .. } && if first {
            left_role(kind).len() == 0 && gives_nothing(m, e, run, *left)
        } else {
            right_role(kind).len() == 0 && gives_nothing(m, e, run, *right)
        },
    ensures
        gives_nothing(m, e, run, p),
{
    hide(crate::meaning::pred);
    hide(crate::meaning::term);
    hide(crate::meaning::terms);
    hide(crate::meaning::sets);
    hide(crate::meaning::says);
    hide(crate::meaning::keyed);
    hide(crate::meaning::ordering);
    hide(crate::meaning::aggs);
    hide(crate::meaning::frame);
    hide(crate::meaning::moves);
    hide(crate::meaning::reached);
    hide(crate::meaning::written);
    hide(crate::meaning::steps);
    reveal(gives_nothing);
    broadcast use nothing_joined;

    if let Plan::Join { kind, left, right, .. } = p {
        assert forall|left_over: nat, at: Scope|
            none(#[trigger] table(World { module: m, env: e, run, left: left_over }, p, at)) by {
            let w = World { module: m, env: e, run, left: left_over };
            if first {
                assert(none(table(w, *left, at.part(0))));
            } else {
                assert(none(table(w, *right, at.part(1))));
            }
        }
    }
}

/// An `apply` without input rows, at one place.
#[verifier::spinoff_prover]
proof fn lemma_apply_at(w: World, p: Plan, at: Scope)
    requires
        p matches Plan::Apply { input, .. } && none(table(w, *input, at.part(0))),
    ensures
        none(table(w, p, at)),
{
    hide(crate::meaning::pred);
    hide(crate::meaning::term);
    hide(crate::meaning::terms);
    hide(crate::meaning::sets);
    hide(crate::meaning::says);
    hide(crate::meaning::keyed);
    hide(crate::meaning::ordering);
    hide(crate::meaning::aggs);
    hide(crate::meaning::frame);
    hide(crate::meaning::moves);
    hide(crate::meaning::reached);
    hide(crate::meaning::written);
    hide(crate::meaning::steps);
    hide(crate::nodes::apply);
    hide(crate::meaning::step);
    hide(crate::meaning::answered);
    broadcast use nothing_to_apply;

}

/// An `apply` whose plan gives none, at one place.
#[verifier::spinoff_prover]
proof fn lemma_applied_at(w: World, p: Plan, at: Scope)
    requires
        p matches Plan::Apply { plan, left, .. } && !left && forall|at: Scope| #[trigger]
            there(at) ==> none(table(w, *plan, at)),
    ensures
        none(table(w, p, at)),
{
    hide(crate::meaning::pred);
    hide(crate::meaning::term);
    hide(crate::meaning::terms);
    hide(crate::meaning::sets);
    hide(crate::meaning::says);
    hide(crate::meaning::keyed);
    hide(crate::meaning::ordering);
    hide(crate::meaning::aggs);
    hide(crate::meaning::frame);
    hide(crate::meaning::moves);
    hide(crate::meaning::reached);
    hide(crate::meaning::written);
    hide(crate::meaning::steps);
    hide(crate::nodes::apply);
    hide(crate::meaning::step);
    hide(crate::meaning::answered);
    broadcast use nothing_applied;

}

/// An `apply`, on its input or on its plan.
proof fn lemma_apply(m: Module, e: Env, run: Run, p: Plan)
    requires
        p matches Plan::Apply { input, plan, left, .. } && (gives_nothing(m, e, run, *input) || (
        !left && gives_nothing(m, e, run, *plan))),
    ensures
        gives_nothing(m, e, run, p),
{
    hide(table);
    reveal(gives_nothing);
    if let Plan::Apply { input, plan, .. } = p {
        assert forall|left_over: nat, at: Scope|
            none(#[trigger] table(World { module: m, env: e, run, left: left_over }, p, at)) by {
            let w = World { module: m, env: e, run, left: left_over };
            if gives_nothing(m, e, run, *input) {
                assert(none(table(w, *input, at.part(0))));
                lemma_apply_at(w, p, at);
            } else {
                assert(forall|at: Scope| #[trigger] there(at) ==> none(table(w, *plan, at)));
                lemma_applied_at(w, p, at);
            }
        }
    }
}

/// The steps of a sequence are there as they are written.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_steps(w: World, of: Seq<Step>, at: Scope, k: int)
    requires
        0 <= k < of.len(),
        none(table(w, *of[k].input, at.part(k as nat))),
    ensures
        steps(w, of, at) matches Ok(found) ==> found.len() == of.len() && found[k].forbid
            == of[k].forbid && found[k].table.len() == 0,
{
    hide(crate::meaning::pred);
    hide(crate::meaning::term);
    hide(crate::meaning::terms);
    hide(crate::meaning::sets);
    hide(crate::meaning::says);
    hide(crate::meaning::reads);
    hide(crate::meaning::keyed);
    hide(crate::meaning::ordering);
    hide(crate::meaning::aggs);
    hide(crate::meaning::frame);
    hide(crate::meaning::moves);
    hide(crate::meaning::reached);
    hide(crate::meaning::written);
    hide(crate::meaning::tables);
    hide(crate::meaning::answered);
    hide(crate::meaning::arguments);
    hide(crate::meaning::missing_key);
    hide(nodes::filter);
    hide(nodes::map);
    hide(nodes::hop);
    hide(nodes::union);
    hide(nodes::group);
    hide(nodes::window);
    hide(nodes::session);
    hide(nodes::scan);
    hide(nodes::fill);
    hide(nodes::keep);
    hide(nodes::join);
    hide(nodes::apply);
    hide(nodes::path);
    hide(crate::sequence::sequence);
    broadcast use each_is_there;

    assert(step(w, of[k], at.part(k as nat)) matches Ok(s) ==> s.forbid == of[k].forbid
        && s.table.len() == 0);
}

/// A sequence holds its steps, each at least once.
proof fn lemma_sequence_of(
    e: Env,
    p: Plan,
    found: Seq<StepOf>,
    order: Seq<By>,
    until: Option<(Table, Seq<Reads>, Edges)>,
    missing: MissingKey,
)
    requires
        p matches Plan::Sequence { steps, .. } && steps.len() == found.len(),
    ensures
        ({
            let s = sequence_of(e, p, found, order, until, missing);
            &&& s.steps == found
            &&& s.times.len() == found.len()
            &&& forall|k: int| 0 <= k < found.len() ==> #[trigger] s.times[k] > 0
        }),
{
    reveal(sequence_of);
}

/// A sequence, on a wanted step, at one place.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_sequence_at(w: World, p: Plan, at: Scope, k: int)
    requires
        p matches Plan::Sequence { steps, .. } && 0 <= k < steps.len() && !steps[k].forbid && none(
            table(w, *steps[k].input, at.part(0).part(k as nat)),
        ),
    ensures
        none(table(w, p, at)),
{
    hide(crate::meaning::pred);
    hide(crate::meaning::term);
    hide(crate::meaning::terms);
    hide(crate::meaning::sets);
    hide(crate::meaning::says);
    hide(crate::meaning::keyed);
    hide(crate::meaning::aggs);
    hide(crate::meaning::frame);
    hide(crate::meaning::moves);
    hide(crate::meaning::reached);
    hide(crate::meaning::written);
    hide(crate::meaning::step);
    hide(crate::meaning::tables);
    hide(crate::meaning::answered);
    hide(crate::meaning::arguments);
    hide(nodes::filter);
    hide(nodes::map);
    hide(nodes::hop);
    hide(nodes::union);
    hide(nodes::group);
    hide(nodes::window);
    hide(nodes::session);
    hide(nodes::scan);
    hide(nodes::fill);
    hide(nodes::keep);
    hide(nodes::join);
    hide(nodes::apply);
    hide(nodes::path);
    hide(crate::sequence::sequence);
    if let Plan::Sequence { steps: of, order, until, missing, .. } = p {
        lemma_steps(w, of, at.part(0), k);
        let ends = match until {
            None => Ok(None),
            Some(u) => match table(w, *u.input, at.part(1)) {
                Err(stop) => Err(stop),
                Ok(rows) => Ok(Some((rows, reads(w, u.by), taken(w.env, u.edges)))),
            },
        };
        if let (Ok(found), Ok(until)) = (steps(w, of, at.part(0)), ends) {
            let s = sequence_of(
                w.env,
                p,
                found,
                ordering(w, order),
                until,
                missing_key(w, missing),
            );
            lemma_sequence_of(w.env, p, found, ordering(w, order), until, missing_key(w, missing));
            nothing_in_sequence(w.env, s, w.run, at.part(9), k);
        }
    }
}

/// The same, wherever it stands.
proof fn lemma_sequence(m: Module, e: Env, run: Run, p: Plan, k: int)
    requires
        p matches Plan::Sequence { steps, .. } && 0 <= k < steps.len() && !steps[k].forbid
            && gives_nothing(m, e, run, *steps[k].input),
    ensures
        gives_nothing(m, e, run, p),
{
    hide(table);
    reveal(gives_nothing);
    let of = p->Sequence_steps;
    assert forall|left: nat, at: Scope|
        none(#[trigger] table(World { module: m, env: e, run, left }, p, at)) by {
        let w = World { module: m, env: e, run, left };
        assert(none(table(w, *of[k].input, at.part(0).part(k as nat))));
        lemma_sequence_at(w, p, at, k);
    }
}

/// A `ref`, on the plan it names, at one place.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_ref_at(w: World, plan: Text, at: Scope)
    requires
        w.module.plans.contains_key(plan),
        forall|at: Scope| #[trigger]
            there(at) ==> none(table(w.deeper(), w.module.plans[plan], at)),
    ensures
        none(table(w, Plan::Ref { plan }, at)),
{
    hide(crate::meaning::pred);
    hide(crate::meaning::term);
    hide(crate::meaning::terms);
    hide(crate::meaning::sets);
    hide(crate::meaning::says);
    hide(crate::meaning::reads);
    hide(crate::meaning::keyed);
    hide(crate::meaning::ordering);
    hide(crate::meaning::aggs);
    hide(crate::meaning::frame);
    hide(crate::meaning::moves);
    hide(crate::meaning::reached);
    hide(crate::meaning::written);
    hide(crate::meaning::step);
    hide(crate::meaning::tables);
    hide(crate::meaning::answered);
    hide(crate::meaning::arguments);
    hide(crate::meaning::missing_key);
    hide(nodes::filter);
    hide(nodes::map);
    hide(nodes::hop);
    hide(nodes::union);
    hide(nodes::group);
    hide(nodes::window);
    hide(nodes::session);
    hide(nodes::scan);
    hide(nodes::fill);
    hide(nodes::keep);
    hide(nodes::join);
    hide(nodes::apply);
    hide(nodes::path);
    hide(crate::sequence::sequence);
    is_there(Scope::empty(Site { run: at.site.run, way: seq![Crumb::Plan(plan)] }));
    is_there(Scope { site: at.site.at(Crumb::Plan(plan)), ..at });
}

/// The same, wherever it stands.
proof fn lemma_ref(m: Module, e: Env, run: Run, plan: Text)
    requires
        m.plans.contains_key(plan),
        gives_nothing(m, e, run, m.plans[plan]),
    ensures
        gives_nothing(m, e, run, Plan::Ref { plan }),
{
    hide(table);
    reveal(gives_nothing);
    assert forall|left: nat, at: Scope|
        none(#[trigger] table(World { module: m, env: e, run, left }, Plan::Ref { plan }, at)) by {
        lemma_ref_at(World { module: m, env: e, run, left }, plan, at);
    }
}

/// Past its first parts, a plan or a step stands under something.
proof fn lemma_among(a: Parts, b: Parts, i: int)
    requires
        quiet(b),
        0 <= i < (a + b).len(),
        (a + b)[i].1.len() == 0,
        (a + b)[i].0 is Plan || (a + b)[i].0 is Step,
    ensures
        i < a.len(),
        (a + b)[i] == a[i],
{
    reveal(quiet);
    if i >= a.len() {
        assert((a + b)[i] == b[i - a.len()]);
    }
}

/// A plan with several parts that its rows come from.
#[verifier::spinoff_prover]
proof fn lemma_wide(m: Module, e: Env, run: Run, p: Plan, i: int)
    requires
        p is Union || p is Opaque || p is Join || p is Sequence || p is Apply,
        part_well(m, Part::Plan(p)),
        0 <= i < plan_parts(p).len(),
        plan_parts(p)[i].1.len() == 0,
        plan_parts(p)[i].0 is Plan || plan_parts(p)[i].0 is Step,
        is_spent(m, e, run, plan_parts(p)[i].0),
    ensures
        gives_nothing(m, e, run, p),
{
    broadcast use quiet_parts;

    match p {
        Plan::Union { inputs, .. } => {
            assert(inputs.len() == 1);
            lemma_one_input(m, e, run, p);
        },
        Plan::Opaque { call, inputs, rows, .. } => {
            let roles = if rows is Any {
                seq![Role::Optional]
            } else {
                Seq::empty()
            };
            lemma_among(plans_under(inputs, roles), call_parts(call), i);
            assert(inputs.len() == 1);
            lemma_one_input(m, e, run, p);
        },
        Plan::Join { kind, left, right, on, condition, .. } => {
            let sides = seq![
                (Part::Plan(*left), left_role(kind)),
                (Part::Plan(*right), right_role(kind)),
            ];
            let rest = each_pair(on).flatten() + maybe_predicate(condition);
            assert(plan_parts(p) == sides + rest) by {
                assert(plan_parts(p) =~= sides + rest);
            }
            lemma_among(sides, rest, i);
            lemma_join(m, e, run, p, i == 0);
        },
        Plan::Sequence { steps, order, until, .. } => {
            let rest = order_terms(order) + until_parts(until);
            assert(plan_parts(p) == some_steps(steps) + rest) by {
                assert(plan_parts(p) =~= some_steps(steps) + rest);
            }
            lemma_among(some_steps(steps), rest, i);
            lemma_sequence(m, e, run, p, i);
        },
        Plan::Apply { input, params, plan: inner, left, .. } => {
            let own = if left {
                plan_under(*inner, Role::Optional)
            } else {
                plan(*inner)
            };
            lemma_among(plan(*input) + own, set_terms(params), i);
            if i > 0 {
                assert((plan(*input) + own)[i] == own[i - 1]);
            }
            lemma_apply(m, e, run, p);
        },
        _ => {},
    }
}

/// Where a part that stands under nothing gives nothing, nor does what holds
/// it.
#[verifier::spinoff_prover]
proof fn lemma_part(m: Module, e: Env, run: Run, of: Part, i: int)
    requires
        of is Plan || of is Step,
        part_well(m, of),
        0 <= i < parts(of).len(),
        parts(of)[i].1.len() == 0,
        parts(of)[i].0 is Plan || parts(of)[i].0 is Step,
        is_spent(m, e, run, parts(of)[i].0),
    ensures
        is_spent(m, e, run, of),
{
    broadcast use quiet_parts;

    match of {
        Part::Step(s) => lemma_head(parts(of), *s.input, i),
        Part::Plan(p) => if fed_by(p) is Some {
            lemma_fed_parts(p);
            lemma_head(plan_parts(p), fed_by(p)->0, i);
            lemma_fed(m, e, run, p);
        } else if p is Union || p is Opaque || p is Join || p is Sequence || p is Apply {
            lemma_wide(m, e, run, p, i);
        } else {
            assert(quiet(plan_parts(p))) by {
                assert(quiet(Seq::empty())) by {
                    reveal(quiet);
                }
            }
            reveal(quiet);
        },
        _ => {},
    }
}

/// From a term or a predicate, no way without a role leads to a plan.
proof fn lemma_no_way(of: Part, way: Way)
    requires
        of is Term || of is Predicate,
        roles_on(of, way).len() == 0,
        part_at(of, way) is Some,
    ensures
        part_at(of, way)->0 is Term || part_at(of, way)->0 is Predicate,
    decreases way.len(),
{
    if way.len() > 0 {
        lemma_quiet(of);
        reveal(quiet);
        let next = parts(of)[way[0] as int];
        lemma_no_way(next.0, way.skip(1));
    }
}

/// Up a way in one named plan.
proof fn lemma_up(m: Module, e: Env, run: Run, of: Part, way: Way)
    requires
        of is Plan || of is Step,
        forall|on: Way| #[trigger] part_at(of, on) matches Some(part) ==> part_well(m, part),
        roles_on(of, way).len() == 0,
        part_at(of, way) matches Some(Part::Plan(p)) && gives_nothing(m, e, run, p),
    ensures
        is_spent(m, e, run, of),
    decreases way.len(),
{
    if way.len() > 0 {
        let i = way[0] as int;
        let (next, own) = parts(of)[i];
        let rest = way.skip(1);
        assert(part_at(of, Seq::empty()) == Some(of));
        if next is Term || next is Predicate {
            lemma_no_way(next, rest);
        } else {
            assert forall|on: Way| #[trigger] part_at(next, on) is Some implies part_well(
                m,
                part_at(next, on)->0,
            ) by {
                let longer = seq![way[0]] + on;
                assert(longer.skip(1) =~= on);
                assert(part_at(of, longer) == part_at(next, on));
            }
            lemma_up(m, e, run, next, rest);
            lemma_part(m, e, run, of, i);
        }
    }
}

/// Up the legs to `main`.
proof fn lemma_legs(m: Module, e: Env, run: Run, legs: Seq<At>, place: At)
    requires
        well_formed(m),
        leads_to(m, legs, place),
        roles_of(m, legs).len() == 0,
        at(m, place) matches Some(Part::Plan(p)) && gives_nothing(m, e, run, p),
    ensures
        gives_nothing(m, e, run, m.plans[entry()]),
    decreases legs.len(),
{
    let top = Part::Plan(m.plans[place.plan]);
    assert forall|on: Way| #[trigger] part_at(top, on) is Some implies part_well(
        m,
        part_at(top, on)->0,
    ) by {
        let there = At { plan: place.plan, way: on };
        assert(at(m, there) == Some(part_at(top, on)->0));
        assert(holds_part(m, part_at(top, on)->0));
    }
    lemma_up(m, e, run, top, place.way);
    if legs.len() > 1 {
        let before = legs.drop_last();
        let last = legs[legs.len() - 2];
        assert(at(m, last) == Some(Part::Plan(Plan::Ref { plan: place.plan })));
        assert(leads_to(m, before, last)) by {
            assert forall|i: int| 0 <= i < before.len() - 1 implies at(m, #[trigger] before[i])
                == Some(Part::Plan(Plan::Ref { plan: before[i + 1].plan })) by {
                assert(before[i] == legs[i]);
            }
        }
        lemma_ref(m, e, run, place.plan);
        lemma_legs(m, e, run, before, last);
    }
}

/// Whether the predicate of the filter at a place is true of no row in a run.
pub open spec fn never_true(m: Module, place: At, e: Env, run: Run) -> bool {
    at(m, place) matches Some(Part::Plan(Plan::Filter { condition, .. })) && forall|
        left: nat,
        at: Scope,
    | #[trigger]
        pred(World { module: m, env: e, run, left }, condition, at) != Ok::<_, Stop>(Truth::True)
}

/// **M7**: "where a filter's position is empty and its predicate is true of no
/// row, `main` has no rows".
pub proof fn position_is_strict(m: Module, place: At, e: Env, run: Run)
    requires
        well_formed(m),
        position(m, place).contains(Seq::empty()),
        never_true(m, place, e, run),
    ensures
        rows(m, m.plans[entry()], e, run).len() == 0,
{
    let legs = choose|legs: Seq<At>| #[trigger]
        leads_to(m, legs, place) && roles_of(m, legs) == Seq::<Role>::empty();
    if let Some(Part::Plan(p)) = at(m, place) {
        lemma_filter(m, e, run, p);
    }
    lemma_legs(m, e, run, legs, place);
    reveal(gives_nothing);
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

}

} // verus!
