//! The parts of a module, and the ways to them: what "every filter", "every
//! open value" or "stands under" speaks of.
//!
//! A plan, a predicate and a term hold others. `parts` lists the ones a part
//! holds itself, each with what it stands under there ("Position"), and a
//! [`Way`] goes from part to part by their numbers.
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]

use vstd::prelude::*;

use crate::module::*;
use crate::value::Text;
use crate::words::*;

verus! {

/// A part of a module.
pub ghost enum Part {
    /// A plan node.
    Plan(Plan),
    /// A step of a sequence.
    Step(Step),
    /// A predicate.
    Predicate(Predicate),
    /// A term.
    Term(Term),
}

/// What a part stands under.
#[derive(Clone, Copy, Debug)]
pub enum Role {
    /// Its rows "are one of several ways to an alert".
    Branch,
    /// "Add to rows that are there without them."
    Optional,
    /// "Stop an alert."
    Forbidden,
}

/// The parts of a part, each with what it stands under in it.
pub type Parts = Seq<(Part, Seq<Role>)>;

/// The numbers of the parts to go through.
pub type Way = Seq<nat>;

/// A plan, under nothing.
pub open spec fn plan(p: Plan) -> Parts {
    seq![(Part::Plan(p), Seq::empty())]
}

/// A plan under something.
pub open spec fn plan_under(p: Plan, role: Role) -> Parts {
    seq![(Part::Plan(p), seq![role])]
}

/// A term.
pub open spec fn one_term(x: Term) -> Parts {
    seq![(Part::Term(x), Seq::empty())]
}

/// Terms.
pub open spec fn some_terms(of: Seq<Term>) -> Parts {
    of.map_values(|x: Term| (Part::Term(x), Seq::<Role>::empty()))
}

/// A term that may be left out.
pub open spec fn maybe_term(x: Option<Term>) -> Parts {
    match x {
        Some(x) => one_term(x),
        None => Seq::empty(),
    }
}

/// A predicate.
pub open spec fn one_predicate(p: Predicate) -> Parts {
    seq![(Part::Predicate(p), Seq::empty())]
}

/// A predicate that may be left out.
pub open spec fn maybe_predicate(p: Option<Predicate>) -> Parts {
    match p {
        Some(p) => one_predicate(p),
        None => Seq::empty(),
    }
}

/// The terms of columns.
pub open spec fn set_terms(of: Seq<(Text, Term)>) -> Parts {
    of.map_values(|s: (Text, Term)| (Part::Term(s.1), Seq::<Role>::empty()))
}

/// The terms of the keys of an order.
pub open spec fn key_terms(keys: Seq<OrderKey>) -> Parts {
    keys.map_values(|k: OrderKey| (Part::Term(k.by), Seq::<Role>::empty()))
}

/// Of the keys of several.
pub open spec fn each_order(of: Seq<Seq<OrderKey>>) -> Seq<Parts> {
    of.map_values(|keys: Seq<OrderKey>| key_terms(keys))
}

/// The terms of an order, of each candidate where it is open.
pub open spec fn order_terms(order: Choice<Seq<OrderKey>>) -> Parts {
    match order {
        Choice::Set(keys) => key_terms(keys),
        Choice::Open(open) => match open.candidates {
            Some(all) => each_order(all).flatten(),
            None => Seq::empty(),
        },
    }
}

/// The same for an order that may be left out.
pub open spec fn maybe_order(order: Option<Choice<Seq<OrderKey>>>) -> Parts {
    match order {
        Some(order) => order_terms(order),
        None => Seq::empty(),
    }
}

/// The terms of an aggregate, and its predicate: "an aggregate's `where`" is
/// `optional`.
pub open spec fn aggregate_own(a: Aggregate) -> Parts {
    maybe_term(a.of) + (match a.condition {
        Some(p) => seq![(Part::Predicate(p), seq![Role::Optional])],
        None => Seq::empty(),
    }) + maybe_order(a.order)
}

/// Those of each of some aggregates.
pub open spec fn each_aggregate(of: Seq<Aggregate>) -> Seq<Parts> {
    of.map_values(|a: Aggregate| aggregate_own(a))
}

/// The terms of some aggregates, and their predicates.
pub open spec fn aggregate_parts(of: Seq<Aggregate>) -> Parts {
    each_aggregate(of).flatten()
}

/// The term of an argument.
pub open spec fn argument_own(a: Argument) -> Parts {
    match a {
        Argument::Row => Seq::empty(),
        Argument::Term(_, x) => one_term(x),
    }
}

/// Of each of some arguments.
pub open spec fn each_argument(of: Seq<Argument>) -> Seq<Parts> {
    of.map_values(|a: Argument| argument_own(a))
}

/// The terms of a box's arguments, and what always holds of its answer.
pub open spec fn call_parts(call: Opaque) -> Parts {
    each_argument(call.args).flatten() + (match call.holds {
        Some(p) => one_predicate(*p),
        None => Seq::empty(),
    })
}

/// The predicate and the terms of each step of a scan.
pub open spec fn each_update(of: Seq<(Predicate, Seq<(Text, Term)>)>) -> Seq<Parts> {
    of.map_values(|s: (Predicate, Seq<(Text, Term)>)| one_predicate(s.0) + set_terms(s.1))
}

/// Both terms of each pair a join compares.
pub open spec fn each_pair(of: Seq<(Term, Term)>) -> Seq<Parts> {
    of.map_values(|o: (Term, Term)| one_term(o.0) + one_term(o.1))
}

/// The predicate and the term of each case.
pub open spec fn each_case(of: Seq<(Predicate, Term)>) -> Seq<Parts> {
    of.map_values(|c: (Predicate, Term)| one_predicate(c.0) + one_term(c.1))
}

/// Plans that all stand under the same.
pub open spec fn plans_under(of: Seq<Plan>, roles: Seq<Role>) -> Parts {
    of.map_values(|p: Plan| (Part::Plan(p), roles))
}

/// Steps, of which a forbidden one stops an alert.
pub open spec fn some_steps(of: Seq<Step>) -> Parts {
    of.map_values(
        |s: Step|
            (
                Part::Step(s),
                if s.forbid {
                    seq![Role::Forbidden]
                } else {
                    Seq::empty()
                },
            ),
    )
}

/// Predicates.
pub open spec fn some_predicates(of: Seq<Predicate>) -> Parts {
    of.map_values(|p: Predicate| (Part::Predicate(p), Seq::<Role>::empty()))
}

/// The terms of each of some rows.
pub open spec fn each_row(of: Seq<Seq<Term>>) -> Seq<Parts> {
    of.map_values(|row: Seq<Term>| some_terms(row))
}

/// The terms of a window.
pub open spec fn reach_terms(reach: Reach) -> Parts {
    match reach {
        Reach::Between(from, to) => one_term(from) + one_term(to),
        _ => Seq::empty(),
    }
}

/// The term of a frame that spans one.
pub open spec fn frame_terms(frame: Frame) -> Parts {
    match frame {
        Frame::Span { of, .. } => one_term(of),
        _ => Seq::empty(),
    }
}

/// "A forbidden step, `until`."
pub open spec fn until_parts(until: Option<Until>) -> Parts {
    match until {
        Some(u) => plan_under(*u.input, Role::Forbidden) + some_terms(u.by),
        None => Seq::empty(),
    }
}

/// What the left side of a join stands under.
pub open spec fn left_role(kind: JoinKind) -> Seq<Role> {
    match kind {
        JoinKind::Right => seq![Role::Optional],
        JoinKind::Full => seq![Role::Branch],
        _ => Seq::empty(),
    }
}

/// And the right.
pub open spec fn right_role(kind: JoinKind) -> Seq<Role> {
    match kind {
        JoinKind::Left => seq![Role::Optional],
        JoinKind::Full => seq![Role::Branch],
        JoinKind::Anti => seq![Role::Forbidden],
        _ => Seq::empty(),
    }
}

/// The parts of a plan node.
pub open spec fn plan_parts(p: Plan) -> Parts {
    match p {
        Plan::Source { window, .. } | Plan::Alerts { window, .. } => reach_terms(window),
        Plan::Reference { .. } | Plan::Ref { .. } => Seq::empty(),
        Plan::Values { rows, .. } => each_row(rows).flatten(),
        Plan::Filter { input, condition } => plan(*input) + one_predicate(condition),
        Plan::Map { input, set, .. } => plan(*input) + set_terms(set),
        Plan::Expand { input, .. } => plan(*input),
        Plan::Hop { input, time, origin, .. } => plan(*input) + one_term(time) + maybe_term(origin),
        // "An input of a `union` with others."
        Plan::Union { inputs, .. } => plans_under(
            inputs,
            if inputs.len() > 1 {
                seq![Role::Branch]
            } else {
                Seq::empty()
            },
        ),
        // "The input of a `group` without keys whose `on_empty` is or may be
        // `row`."
        Plan::Group { input, keys, aggs, on_empty, .. } => (if keys.terms.len() == 0 && on_empty
            != Some(Choice::Set(OnEmpty::None)) {
            plan_under(*input, Role::Optional)
        } else {
            plan(*input)
        }) + some_terms(keys.terms) + aggregate_parts(aggs),
        Plan::Window { input, partition, order, frame, before, after, aggs } => plan(*input)
            + some_terms(partition.terms) + order_terms(order) + frame_terms(frame)
            + maybe_predicate(before) + maybe_predicate(after) + aggregate_parts(aggs),
        Plan::Session { input, partition, order, time, starts, ends, .. } => plan(*input)
            + some_terms(partition.terms) + order_terms(order) + one_term(time) + maybe_predicate(
            starts,
        ) + maybe_predicate(ends),
        Plan::Scan { input, partition, order, state, steps, emit } => plan(*input) + some_terms(
            partition.terms,
        ) + order_terms(order) + set_terms(state) + each_update(steps).flatten() + one_predicate(
            emit,
        ),
        // "A `fill`'s input."
        Plan::Fill { input, from, to, set, .. } => plan_under(*input, Role::Optional) + one_term(
            from,
        ) + one_term(to) + set_terms(set),
        Plan::Keep { input, per, order, .. } => plan(*input) + some_terms(per.terms) + order_terms(
            order,
        ),
        // "The right of a `left` join, the left of a `right` one"; "both sides
        // of a `full` join"; "the right of an `anti` join".
        Plan::Join { kind, left, right, on, condition, .. } => seq![
            (Part::Plan(*left), left_role(kind)),
            (Part::Plan(*right), right_role(kind)),
        ] + each_pair(on).flatten() + maybe_predicate(condition),
        // "A forbidden step, `until`."
        Plan::Sequence { steps, order, until, .. } => some_steps(steps) + order_terms(order)
            + until_parts(until),
        Plan::Path { link, from, to, time, start, end, .. } => plan(*link) + one_term(from)
            + one_term(to) + maybe_term(time) + maybe_predicate(start) + maybe_predicate(end),
        // "The plan of an `apply` with `kind: left`."
        Plan::Apply { input, params, plan: inner, left, .. } => plan(*input) + (if left {
            plan_under(*inner, Role::Optional)
        } else {
            plan(*inner)
        }) + set_terms(params),
        // "An input of a box whose `rows` is not `each` or `some`."
        Plan::Opaque { call, inputs, rows, .. } => plans_under(
            inputs,
            if rows is Any {
                seq![Role::Optional]
            } else {
                Seq::empty()
            },
        ) + call_parts(call),
        Plan::Write { input, .. } => plan(*input),
    }
}

/// The parts of a function: what it makes of each value, what a value must
/// be, and where its bins begin.
pub open spec fn function_parts(f: Function) -> Parts {
    match f {
        Function::ListMap { make, .. } => one_term(*make),
        Function::ListFilter { condition, .. } => one_predicate(*condition),
        Function::Bin { origin: Some(origin), .. } => one_term(*origin),
        _ => Seq::empty(),
    }
}

/// The parts of a term.
pub open spec fn term_parts(x: Term) -> Parts {
    match x {
        Term::Call(f, args, _) => some_terms(args) + function_parts(f),
        Term::Choose(cases, otherwise) => each_case(cases).flatten() + (match otherwise {
            Some(x) => one_term(*x),
            None => Seq::empty(),
        }),
        Term::Bool(p) => one_predicate(*p),
        // "A `scalar`."
        Term::Scalar(p, _, params) => plan_under(*p, Role::Optional) + set_terms(params),
        Term::Opaque(call) => call_parts(call),
        Term::Open(open) => match open.candidates {
            Some(of) => some_terms(of),
            None => Seq::empty(),
        },
        _ => Seq::empty(),
    }
}

/// The parts of a predicate.
pub open spec fn predicate_parts(p: Predicate) -> Parts {
    match p {
        Predicate::All(of) | Predicate::Any(of) => some_predicates(of),
        Predicate::Not(p) | Predicate::Settle(p) => one_predicate(*p),
        Predicate::Lit(_) => Seq::empty(),
        Predicate::Present(x, _) | Predicate::Truth(x) => one_term(x),
        Predicate::Some(x, _, p) | Predicate::Every(x, _, p) => one_term(x) + one_predicate(*p),
        Predicate::Test(t) => one_term(t.test) + some_terms(t.values),
        Predicate::Open(open) => match open.candidates {
            Some(of) => some_predicates(of),
            None => Seq::empty(),
        },
    }
}

/// The parts of a part.
pub open spec fn parts(of: Part) -> Parts {
    match of {
        Part::Plan(p) => plan_parts(p),
        Part::Step(s) => plan(*s.input) + some_terms(s.by) + maybe_predicate(s.condition),
        Part::Predicate(p) => predicate_parts(p),
        Part::Term(x) => term_parts(x),
    }
}

/// The part a way leads to, staying in one named plan.
pub open spec fn part_at(of: Part, way: Way) -> Option<Part>
    decreases way.len(),
{
    if way.len() == 0 {
        Some(of)
    } else if way[0] < parts(of).len() {
        part_at(parts(of)[way[0] as int].0, way.skip(1))
    } else {
        None
    }
}

/// What the parts on a way stand under, "outermost first".
pub open spec fn roles_on(of: Part, way: Way) -> Seq<Role>
    decreases way.len(),
{
    if way.len() == 0 || way[0] >= parts(of).len() {
        Seq::empty()
    } else {
        let (next, own) = parts(of)[way[0] as int];
        own + roles_on(next, way.skip(1))
    }
}

/// A place in a module: a named plan, and the way in it.
pub ghost struct At {
    /// The plan's name.
    pub plan: Text,
    /// The way.
    pub way: Way,
}

/// The part at a place.
pub open spec fn at(m: Module, place: At) -> Option<Part> {
    if m.plans.contains_key(place.plan) {
        part_at(Part::Plan(m.plans[place.plan]), place.way)
    } else {
        None
    }
}

/// Whether some places are one way from `main` to a place, through a `ref` at
/// the end of each but the last.
pub open spec fn leads_to(m: Module, legs: Seq<At>, place: At) -> bool {
    &&& legs.len() > 0
    &&& legs[0].plan == entry()
    &&& legs.last() == place
    &&& forall|i: int|
        0 <= i < legs.len() - 1 ==> at(m, #[trigger] legs[i]) == Some(
            Part::Plan(Plan::Ref { plan: legs[i + 1].plan }),
        )
}

/// What the legs of a way stand under, together.
pub open spec fn roles_of(m: Module, legs: Seq<At>) -> Seq<Role>
    decreases legs.len(),
{
    if legs.len() == 0 {
        Seq::empty()
    } else {
        roles_of(m, legs.drop_last()) + roles_on(
            Part::Plan(m.plans[legs.last().plan]),
            legs.last().way,
        )
    }
}

/// "**Position** is […] the list of what the part stands under on the way from
/// `main`, outermost first": one for each way, for a plan that several `ref`s
/// name has several.
pub open spec fn position(m: Module, place: At) -> ISet<Seq<Role>> {
    ISet::new(
        |roles: Seq<Role>|
            at(m, place) is Some && exists|legs: Seq<At>| #[trigger]
                leads_to(m, legs, place) && roles_of(m, legs) == roles,
    )
}

/// An open value a part holds itself: its `id`, and how many candidates it
/// has.
pub type Opens = Seq<(Text, Option<nat>)>;

/// One that may stand for an option.
#[verifier::opaque]
pub open spec fn open_in<T>(c: Choice<T>) -> Opens {
    match c {
        Choice::Set(_) => Seq::empty(),
        Choice::Open(open) => seq![open_of(open)],
    }
}

/// The same for an option that may be left out.
pub open spec fn open_if<T>(c: Option<Choice<T>>) -> Opens {
    match c {
        Some(c) => open_in(c),
        None => Seq::empty(),
    }
}

/// An open value as its `id` and its length.
pub open spec fn open_of<T>(open: Open<T>) -> (Text, Option<nat>) {
    (
        open.id,
        match open.candidates {
            Some(of) => Some(of.len()),
            None => None,
        },
    )
}

/// Those of the keys of an order.
pub open spec fn each_key(of: Seq<OrderKey>) -> Seq<Opens> {
    of.map_values(|k: OrderKey| open_in(k.dir) + open_in(k.missing))
}

/// Those of the keys of several.
pub open spec fn each_order_opens(of: Seq<Seq<OrderKey>>) -> Seq<Opens> {
    of.map_values(|keys: Seq<OrderKey>| each_key(keys).flatten())
}

/// The open values of an order, and of its keys.
pub open spec fn order_opens(order: Choice<Seq<OrderKey>>) -> Opens {
    open_in(order) + match order {
        Choice::Set(keys) => each_key(keys).flatten(),
        Choice::Open(open) => match open.candidates {
            Some(all) => each_order_opens(all).flatten(),
            None => Seq::empty(),
        },
    }
}

/// The same for an order that may be left out.
pub open spec fn maybe_order_opens(order: Option<Choice<Seq<OrderKey>>>) -> Opens {
    match order {
        Some(order) => order_opens(order),
        None => Seq::empty(),
    }
}

/// Those of the key options.
pub open spec fn key_opens(k: Keyed) -> Opens {
    open_if(k.missing) + open_in(k.list)
}

/// Those of the options that are an aggregate's own.
pub open spec fn agg_opens(agg: Agg) -> Opens {
    match agg {
        Agg::Stdev(over, of_one) | Agg::Variance(over, of_one) => open_in(over) + open_in(of_one),
        Agg::Percentile(_, method) => open_in(method),
        _ => Seq::empty(),
    }
}

/// Those of each of some aggregates.
pub open spec fn each_aggregate_opens(of: Seq<Aggregate>) -> Seq<Opens> {
    of.map_values(
        |a: Aggregate|
            open_in(a.skip_missing) + open_if(a.max) + maybe_order_opens(a.order) + agg_opens(
                a.agg,
            ),
    )
}

/// Those of some aggregates.
pub open spec fn aggregate_opens(of: Seq<Aggregate>) -> Opens {
    each_aggregate_opens(of).flatten()
}

/// Those of a frame.
pub open spec fn frame_opens(frame: Frame) -> Opens {
    match frame {
        Frame::Span { edges, .. } => open_in(edges),
        _ => Seq::empty(),
    }
}

/// Those of an `until`.
pub open spec fn until_opens(until: Option<Until>) -> Opens {
    match until {
        Some(u) => open_in(u.edges),
        None => Seq::empty(),
    }
}

/// Those of a plan node.
pub open spec fn plan_opens(p: Plan) -> Opens {
    match p {
        Plan::Source { clock, .. } | Plan::Alerts { clock, .. } => open_in(clock),
        Plan::Expand { missing, empty, maps, .. } => open_in(missing) + open_in(empty) + open_in(
            maps,
        ),
        Plan::Hop { size, step, partial, .. } => open_in(size) + open_in(step) + open_in(partial),
        Plan::Group { keys, aggs, max_groups, past, on_empty, .. } => key_opens(keys)
            + aggregate_opens(aggs) + open_if(max_groups) + open_if(past) + open_if(on_empty),
        Plan::Window { partition, order, frame, aggs, .. } => key_opens(partition) + order_opens(
            order,
        ) + frame_opens(frame) + aggregate_opens(aggs),
        Plan::Session { partition, order, max_gap, max_span, max_rows, edge, .. } => key_opens(
            partition,
        ) + order_opens(order) + open_if(max_gap) + open_if(max_span) + open_if(max_rows) + open_if(
            edge,
        ),
        Plan::Scan { partition, order, .. } => key_opens(partition) + order_opens(order),
        Plan::Fill { step, on_empty, .. } => open_in(step) + open_if(on_empty),
        Plan::Keep { n, per, order, ties, past, .. } => open_in(n) + key_opens(per) + order_opens(
            order,
        ) + open_in(ties) + open_in(past),
        Plan::Join { missing, list, clash, .. } => open_if(missing) + open_in(list) + open_in(
            clash,
        ),
        Plan::Sequence {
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
        } => order_opens(order) + open_in(in_order) + open_in(reuse) + open_in(ties) + open_if(
            within,
        ) + open_if(edge) + until_opens(until) + open_if(settled) + open_in(pick) + open_if(missing)
            + open_in(list),
        Plan::Path { min, max, .. } => open_in(min) + open_if(max),
        Plan::Apply { max, past, .. } => open_if(max) + open_if(past),
        _ => Seq::empty(),
    }
}

/// That of the pattern a function may have.
pub open spec fn pattern_opens(dialect: Option<(Choice<Dialect>, Text)>) -> Opens {
    match dialect {
        Some((dialect, _)) => open_in(dialect),
        None => Seq::empty(),
    }
}

/// Those of a function.
pub open spec fn function_opens(f: Function) -> Opens {
    match f {
        Function::Lower { case } | Function::Upper { case } => open_in(case),
        Function::Length { unit } | Function::Substring { unit } => open_in(unit),
        Function::Concat { missing } => open_in(missing),
        Function::Trim { side, .. } => open_in(side),
        Function::Replace { dialect, case, first } => pattern_opens(dialect) + open_in(case)
            + open_in(first),
        Function::Capture { dialect, case, no_match, all, max, .. } => open_in(dialect) + open_in(
            case,
        ) + open_in(no_match) + open_in(all) + open_if(max),
        Function::Truncate { max, unit, past } => open_in(max) + open_in(unit) + open_in(past),
        Function::Cast { on_fail, fraction, .. } => open_in(on_fail) + open_in(fraction),
        Function::Divide { result } => open_in(result),
        Function::Modulo { result } => open_in(result),
        Function::Round { half, .. } => open_in(half),
        Function::Coalesce { empty } => open_in(empty),
        Function::Bin { width, .. } => open_in(width),
        Function::DateDiff { zone, .. }
        | Function::DatePart { zone, .. }
        | Function::FormatTime { zone, .. } => open_in(zone),
        Function::ParseTime { zone, on_fail, .. } => open_in(zone) + open_in(on_fail),
        Function::ParseJson { on_fail }
        | Function::Base64Decode { on_fail, .. }
        | Function::HexDecode { on_fail, .. } => open_in(on_fail),
        Function::UrlDecode { plus, on_fail, .. } => open_in(plus) + open_in(on_fail),
        _ => Seq::empty(),
    }
}

/// Those of the options that are a test's own.
pub open spec fn op_opens(op: Op) -> Opens {
    match op {
        Op::Glob(wildcards) => open_in(wildcards),
        Op::Regex(dialect, _, span) => open_in(dialect) + open_in(span),
        Op::Word(tokenizer, part) => open_in(tokenizer) + open_in(part),
        _ => Seq::empty(),
    }
}

/// Those of a test.
pub open spec fn test_opens(t: Test) -> Opens {
    open_in(t.matches) + open_in(t.case) + open_if(t.convert) + open_in(t.elements) + open_in(
        t.negated,
    ) + open_in(t.missing) + open_in(t.both_missing) + op_opens(t.op)
}

/// The open values a part holds itself.
pub open spec fn opens(of: Part) -> Opens {
    match of {
        Part::Plan(p) => plan_opens(p),
        Part::Step(s) => open_in(s.times) + open_if(s.within) + open_if(s.edge) + open_if(s.ties),
        Part::Predicate(p) => match p {
            Predicate::Present(_, empty) => open_in(empty),
            Predicate::Test(t) => test_opens(t),
            Predicate::Open(open) => seq![open_of(open)],
            _ => Seq::empty(),
        },
        Part::Term(x) => match x {
            Term::Call(f, _, _) => function_opens(f),
            Term::Open(open) => seq![open_of(open)],
            _ => Seq::empty(),
        },
    }
}

} // verus!
