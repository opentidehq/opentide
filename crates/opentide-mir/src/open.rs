//! The open values of a module: those a part holds itself, as
//! `opentide_semantics::part` lists them, and those of the alert level.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{self, alert_opens};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{self as formal, open_if, open_in};
use opentide_semantics::words::Dialect;

use crate::module::*;
use crate::opened::Opened;
#[cfg(verus_keep_ghost)]
use crate::opened::*;
use crate::part::Part;
#[cfg(verus_keep_ghost)]
use crate::part::{lemma_flat, part_of};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::view::*;

verus! {

broadcast use {lemma_chosen, lemma_sums, lemma_no_more};

} // verus!

/// A function that adds open values to a list: which, as the definition has
/// them.
macro_rules! adds {
    ($(#[$doc:meta])* $name:ident($all:ident, $of:ident: $t:ty) => $spec:expr, $body:block) => {
        $(#[$doc])*
        #[verus_spec(
            ensures
                opened(final($all)@) == opened(old($all)@) + $spec,
        )]
        fn $name<'a>($all: &mut Vec<Opened<'a>>, $of: &'a $t) $body
    };
}

/// An open value.
#[verus_spec(
    ensures
        opened(final(all)@) == opened(old(all)@) + seq![own_of(*of)],
)]
fn open<'a, T>(all: &mut Vec<Opened<'a>>, of: &'a Open<T>) {
    all.push(Opened {
        id: &of.id,
        many: match &of.candidates {
            Some(of) => Some(of.len()),
            None => None,
        },
    });
    proof! { assert(opened(all@) =~= opened(old(all)@) + seq![own_of(*of)]); }
}

/// That of an option.
#[verus_spec(
    ensures
        opened(final(all)@) == opened(old(all)@) + own_in(*of),
)]
fn one<'a, T>(all: &mut Vec<Opened<'a>>, of: &'a Choice<T>) {
    proof! { reveal(own_in); }
    if let Choice::Open(of) = of {
        open(all, of);
    }
}

/// That of an option that may be left out.
#[verus_spec(
    ensures
        opened(final(all)@) == opened(old(all)@) + own_if(*of),
)]
fn maybe<'a, T>(all: &mut Vec<Opened<'a>>, of: &'a Option<Choice<T>>) {
    if let Some(of) = of {
        one(all, of);
    }
}

/// Those of the keys of an order.
#[verus_spec(
    ensures
        opened(final(all)@) == opened(old(all)@) + formal::each_key(order_of(*of)).flatten(),
)]
fn keys<'a>(all: &mut Vec<Opened<'a>>, of: &'a Vec<OrderKey>) {
    let mut i: usize = 0;
    proof! { lemma_none(formal::each_key(order_of(*of))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            formal::each_key(order_of(*of)).len() == of@.len(),
            opened(all@) == opened(old(all)@) + first(formal::each_key(order_of(*of)), i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { lemma_flat(formal::each_key(order_of(*of)), i as int); lemma_views(); }
        one(all, &of[i].dir);
        one(all, &of[i].missing);
        i += 1;
    }
}

/// Those of the keys of several.
#[verus_spec(
    ensures
        opened(final(all)@) == opened(old(all)@) + formal::each_order_opens(orders_of(*of)).flatten(),
)]
fn orders<'a>(all: &mut Vec<Opened<'a>>, of: &'a Vec<Vec<OrderKey>>) {
    let mut i: usize = 0;
    proof! { lemma_none(formal::each_order_opens(orders_of(*of))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            formal::each_order_opens(orders_of(*of)).len() == of@.len(),
            opened(all@) == opened(old(all)@) + first(formal::each_order_opens(orders_of(*of)), i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { lemma_flat(formal::each_order_opens(orders_of(*of)), i as int); lemma_views(); }
        keys(all, &of[i]);
        i += 1;
    }
}

adds! {
    /// Those of an order, and of its keys.
    order(all, of: Choice<Vec<OrderKey>>) => formal::order_opens(ordering_of(*of)), {
        proof! { lemma_views(); }
        one(all, of);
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
    /// Those of an order that may be left out.
    maybe_order(all, of: Option<Choice<Vec<OrderKey>>>) => formal::maybe_order_opens(match *of { Some(v) => Some(ordering_of(v)), None => None }), {
        proof! { lemma_views(); }
        if let Some(of) = of {
            order(all, of);
        }
    }
}

adds! {
    /// Those of the key options.
    keyed(all, of: Keyed) => formal::key_opens(keyed_of(*of)), {
        proof! { lemma_views(); }
        maybe(all, &of.missing);
        one(all, &of.list);
    }
}

adds! {
    /// Those of the options that are an aggregate's own.
    agg(all, of: Agg) => formal::agg_opens(agg_of(*of)), {
        proof! { lemma_views(); }
        match of {
            Agg::Stdev(over, of_one) | Agg::Variance(over, of_one) => {
                one(all, over);
                one(all, of_one);
            }
            Agg::Percentile(_, method) => one(all, method),
            _ => {}
        }
    }
}

/// Those of some aggregates.
#[verus_spec(
    ensures
        opened(final(all)@) == opened(old(all)@) + formal::each_aggregate_opens(aggregates_of(*of)).flatten(),
)]
fn aggregates<'a>(all: &mut Vec<Opened<'a>>, of: &'a Vec<Aggregate>) {
    let mut i: usize = 0;
    proof! { lemma_none(formal::each_aggregate_opens(aggregates_of(*of))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            formal::each_aggregate_opens(aggregates_of(*of)).len() == of@.len(),
            opened(all@) == opened(old(all)@) + first(formal::each_aggregate_opens(aggregates_of(*of)), i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { lemma_flat(formal::each_aggregate_opens(aggregates_of(*of)), i as int); lemma_views(); }
        one(all, &of[i].skip_missing);
        maybe(all, &of[i].max);
        maybe_order(all, &of[i].order);
        agg(all, &of[i].agg);
        i += 1;
    }
}

adds! {
    /// Those of a frame.
    frame(all, of: Frame) => formal::frame_opens(frame_of(*of)), {
        proof! { lemma_views(); }
        if let Frame::Span { edges, .. } = of {
            one(all, edges);
        }
    }
}

adds! {
    /// Those of an `until`.
    stop(all, of: Option<Until>) => formal::until_opens(match *of { Some(v) => Some(until_of(v)), None => None }), {
        proof! { lemma_views(); }
        if let Some(of) = of {
            one(all, &of.edges);
        }
    }
}

/// Those of a group.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    ensures
        (of is Group) ==> opened(final(all)@) == opened(old(all)@) + formal::plan_opens(plan_of(*of)),
)]
fn group<'a>(all: &mut Vec<Opened<'a>>, of: &'a Plan) {
    proof! { lemma_views(); }
    match of {
        Plan::Group {
            keys,
            aggs,
            max_groups,
            past,
            on_empty,
            ..
        } => {
            keyed(all, keys);
            aggregates(all, aggs);
            maybe(all, max_groups);
            maybe(all, past);
            maybe(all, on_empty);
        }
        _ => {}
    }
}

/// Those of a window.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    ensures
        (of is Window) ==> opened(final(all)@) == opened(old(all)@) + formal::plan_opens(plan_of(*of)),
)]
fn window<'a>(all: &mut Vec<Opened<'a>>, of: &'a Plan) {
    proof! { lemma_views(); }
    match of {
        Plan::Window {
            partition,
            order: by,
            frame: of,
            aggs,
            ..
        } => {
            keyed(all, partition);
            order(all, by);
            frame(all, of);
            aggregates(all, aggs);
        }
        _ => {}
    }
}

/// Those of a session.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    ensures
        (of is Session) ==> opened(final(all)@) == opened(old(all)@) + formal::plan_opens(plan_of(*of)),
)]
fn session<'a>(all: &mut Vec<Opened<'a>>, of: &'a Plan) {
    proof! { lemma_views(); }
    match of {
        Plan::Session {
            partition,
            order: by,
            max_gap,
            max_span,
            max_rows,
            edge,
            ..
        } => {
            keyed(all, partition);
            order(all, by);
            maybe(all, max_gap);
            maybe(all, max_span);
            maybe(all, max_rows);
            maybe(all, edge);
        }
        _ => {}
    }
}

/// Those of a scan, or of the first rows.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    ensures
        (of is Scan
            || of is Keep) ==> opened(final(all)@) == opened(old(all)@) + formal::plan_opens(plan_of(*of)),
)]
fn scan<'a>(all: &mut Vec<Opened<'a>>, of: &'a Plan) {
    proof! { lemma_views(); }
    match of {
        Plan::Scan {
            partition,
            order: by,
            ..
        } => {
            keyed(all, partition);
            order(all, by);
        }
        Plan::Keep {
            n,
            per,
            order: by,
            ties,
            past,
            ..
        } => {
            one(all, n);
            keyed(all, per);
            order(all, by);
            one(all, ties);
            one(all, past);
        }
        _ => {}
    }
}

/// Those of a join.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    ensures
        (of is Join) ==> opened(final(all)@) == opened(old(all)@) + formal::plan_opens(plan_of(*of)),
)]
fn join<'a>(all: &mut Vec<Opened<'a>>, of: &'a Plan) {
    proof! { lemma_views(); }
    match of {
        Plan::Join {
            missing,
            list,
            clash,
            ..
        } => {
            maybe(all, missing);
            one(all, list);
            one(all, clash);
        }
        _ => {}
    }
}

/// Those of a path, or of a plan run for each row.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    ensures
        (of is Path
            || of is Apply) ==> opened(final(all)@) == opened(old(all)@) + formal::plan_opens(plan_of(*of)),
)]
fn chain<'a>(all: &mut Vec<Opened<'a>>, of: &'a Plan) {
    proof! { lemma_views(); }
    match of {
        Plan::Path { min, max, .. } => {
            one(all, min);
            maybe(all, max);
        }
        Plan::Apply { max, past, .. } => {
            maybe(all, max);
            maybe(all, past);
        }
        _ => {}
    }
}

/// Those of a node that reads a source, or makes rows of one.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    ensures
        (of is Source
            || of is Alerts
            || of is Expand
            || of is Hop
            || of is Fill) ==> opened(final(all)@) == opened(old(all)@) + formal::plan_opens(plan_of(*of)),
)]
fn spread<'a>(all: &mut Vec<Opened<'a>>, of: &'a Plan) {
    proof! { lemma_views(); }
    match of {
        Plan::Source { clock, .. } => {
            one(all, clock);
        }
        Plan::Alerts { clock, .. } => {
            one(all, clock);
        }
        Plan::Expand {
            missing,
            empty,
            maps,
            ..
        } => {
            one(all, missing);
            one(all, empty);
            one(all, maps);
        }
        Plan::Hop {
            size,
            step,
            partial,
            ..
        } => {
            one(all, size);
            one(all, step);
            one(all, partial);
        }
        Plan::Fill { step, on_empty, .. } => {
            one(all, step);
            maybe(all, on_empty);
        }
        _ => {}
    }
}

/// Those of a sequence.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    ensures
        (of is Sequence) ==> opened(final(all)@) == opened(old(all)@) + formal::plan_opens(plan_of(*of)),
)]
fn sequence<'a>(all: &mut Vec<Opened<'a>>, of: &'a Plan) {
    proof! { lemma_views(); }
    match of {
        Plan::Sequence {
            order: by,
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
        } => {
            order(all, by);
            one(all, in_order);
            one(all, reuse);
            one(all, ties);
            maybe(all, within);
            maybe(all, edge);
            stop(all, until);
            maybe(all, settled);
            one(all, pick);
            maybe(all, missing);
            one(all, list);
        }
        _ => {}
    }
}

/// Those of a plan node.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    ensures
        opened(final(all)@) == opened(old(all)@) + formal::plan_opens(plan_of(*of)),
)]
fn plan<'a>(all: &mut Vec<Opened<'a>>, of: &'a Plan) {
    match of {
        Plan::Group { .. } => group(all, of),
        Plan::Window { .. } => window(all, of),
        Plan::Session { .. } => session(all, of),
        Plan::Scan { .. } | Plan::Keep { .. } => scan(all, of),
        Plan::Source { .. }
        | Plan::Alerts { .. }
        | Plan::Expand { .. }
        | Plan::Hop { .. }
        | Plan::Fill { .. } => spread(all, of),
        Plan::Join { .. } => join(all, of),
        Plan::Path { .. } | Plan::Apply { .. } => chain(all, of),
        Plan::Sequence { .. } => sequence(all, of),
        _ => {}
    }
}

adds! {
    /// That of the pattern a function may have.
    pattern(all, of: Option<(Choice<Dialect>, String)>) => formal::pattern_opens(match *of { Some(v) => Some((chosen(v.0), v.1.view())), None => None }), {
        proof! { lemma_views(); }
        if let Some(of) = of {
            one(all, &of.0);
        }
    }
}

/// Those of a function.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    ensures
        opened(final(all)@) == opened(old(all)@) + formal::function_opens(function_of(*of)),
)]
fn function<'a>(all: &mut Vec<Opened<'a>>, of: &'a Function) {
    proof! { lemma_views(); }
    match of {
        Function::Lower { case, .. } => {
            one(all, case);
        }
        Function::Upper { case, .. } => {
            one(all, case);
        }
        Function::Length { unit, .. } => {
            one(all, unit);
        }
        Function::Substring { unit, .. } => {
            one(all, unit);
        }
        Function::Concat { missing, .. } => {
            one(all, missing);
        }
        Function::Trim { side, .. } => {
            one(all, side);
        }
        Function::Replace {
            dialect,
            case,
            first,
            ..
        } => {
            pattern(all, dialect);
            one(all, case);
            one(all, first);
        }
        Function::Capture {
            dialect,
            case,
            no_match,
            all: every,
            max,
            ..
        } => {
            one(all, dialect);
            one(all, case);
            one(all, no_match);
            one(all, every);
            maybe(all, max);
        }
        Function::Truncate {
            max, unit, past, ..
        } => {
            one(all, max);
            one(all, unit);
            one(all, past);
        }
        Function::Cast {
            on_fail, fraction, ..
        } => {
            one(all, on_fail);
            one(all, fraction);
        }
        Function::Divide { result, .. } => {
            one(all, result);
        }
        Function::Modulo { result, .. } => {
            one(all, result);
        }
        Function::Round { half, .. } => {
            one(all, half);
        }
        Function::Coalesce { empty, .. } => {
            one(all, empty);
        }
        Function::Bin { width, .. } => {
            one(all, width);
        }
        Function::DateDiff { zone, .. } => {
            one(all, zone);
        }
        Function::DatePart { zone, .. } => {
            one(all, zone);
        }
        Function::FormatTime { zone, .. } => {
            one(all, zone);
        }
        Function::ParseTime { zone, on_fail, .. } => {
            one(all, zone);
            one(all, on_fail);
        }
        Function::ParseJson { on_fail, .. } => {
            one(all, on_fail);
        }
        Function::Base64Decode { on_fail, .. } => {
            one(all, on_fail);
        }
        Function::HexDecode { on_fail, .. } => {
            one(all, on_fail);
        }
        Function::UrlDecode { plus, on_fail, .. } => {
            one(all, plus);
            one(all, on_fail);
        }
        _ => {}
    }
}

adds! {
    /// Those of the options that are a test's own.
    op(all, of: Op) => formal::op_opens(op_of(*of)), {
        proof! { lemma_views(); }
        match of {
            Op::Glob(wildcards) => one(all, wildcards),
            Op::Regex(dialect, _, span) => {
                one(all, dialect);
                one(all, span);
            }
            Op::Word(tokenizer, part) => {
                one(all, tokenizer);
                one(all, part);
            }
            _ => {}
        }
    }
}

adds! {
    /// Those of a test.
    test(all, of: Test) => formal::test_opens(test_of(*of)), {
        proof! { lemma_views(); }
        one(all, &of.matches);
        one(all, &of.case);
        maybe(all, &of.convert);
        one(all, &of.elements);
        one(all, &of.negated);
        one(all, &of.missing);
        one(all, &of.both_missing);
        op(all, &of.op);
    }
}

adds! {
    /// Those of a step.
    step(all, of: Step) => open_in(step_of(*of).times) + open_if(step_of(*of).within) + open_if(step_of(*of).edge) + open_if(step_of(*of).ties), {
        proof! { lemma_views(); }
        one(all, &of.times);
        maybe(all, &of.within);
        maybe(all, &of.edge);
        maybe(all, &of.ties);
    }
}

adds! {
    /// An open term.
    open_term(all, of: Open<Term>) => seq![formal::open_of(open_term_of(*of))], {
        proof! { lemma_views(); }
        open(all, of);
    }
}

adds! {
    /// An open predicate.
    open_predicate(all, of: Open<Predicate>) => seq![formal::open_of(open_predicate_of(*of))], {
        proof! { lemma_views(); }
        open(all, of);
    }
}

/// The open values a part holds itself.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    ensures
        opened(final(all)@) == opened(old(all)@) + formal::opens(part_of(of)),
)]
pub(crate) fn opens<'a>(all: &mut Vec<Opened<'a>>, of: Part<'a>) {
    match of {
        Part::Plan(of) => plan(all, of),
        Part::Step(of) => step(all, of),
        Part::Predicate(of) => match of {
            Predicate::Present(_, empty) => one(all, empty),
            Predicate::Test(of) => test(all, of),
            Predicate::Open(of) => open_predicate(all, of),
            _ => {}
        },
        Part::Term(of) => match of {
            Term::Call(of, _, _) => function(all, of),
            Term::Open(of) => open_term(all, of),
            _ => {}
        },
    }
}

/// Those of the zones of some calendars.
#[verus_spec(
    ensures
        opened(final(all)@) == opened(old(all)@) + formed::each_zone(calendars_of(*of)).flatten(),
)]
fn zones<'a>(all: &mut Vec<Opened<'a>>, of: &'a Vec<Calendar>) {
    let mut i: usize = 0;
    proof! { lemma_none(formed::each_zone(calendars_of(*of))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            formed::each_zone(calendars_of(*of)).len() == of@.len(),
            opened(all@) == opened(old(all)@) + first(formed::each_zone(calendars_of(*of)), i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { lemma_flat(formed::each_zone(calendars_of(*of)), i as int); lemma_views(); }
        one(all, &of[i].zone);
        i += 1;
    }
}

adds! {
    /// Those of the times a rule runs at.
    timing(all, of: Timing) => formed::timing_opens(timing_of(*of)), {
        proof! { lemma_views(); }
        match of {
            Timing::Every(every) => one(all, every),
            Timing::Times(times) => zones(all, times),
            Timing::Stream => {}
        }
    }
}

/// Those of the times a window is read again.
#[verus_spec(
    ensures
        opened(final(all)@) == opened(old(all)@) + formed::each_rerun(spans_of(*of)).flatten(),
)]
fn reruns<'a>(all: &mut Vec<Opened<'a>>, of: &'a Vec<Choice<i64>>) {
    let mut i: usize = 0;
    proof! { lemma_none(formed::each_rerun(spans_of(*of))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            formed::each_rerun(spans_of(*of)).len() == of@.len(),
            opened(all@) == opened(old(all)@) + first(formed::each_rerun(spans_of(*of)), i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { lemma_flat(formed::each_rerun(spans_of(*of)), i as int); lemma_views(); }
        one(all, &of[i]);
        i += 1;
    }
}

adds! {
    /// Those of a schedule.
    schedule(all, of: Schedule) => formed::schedule_opens(schedule_of(*of)), {
        proof! { lemma_views(); }
        timing(all, &of.timing);
        maybe(all, &of.lookback);
        one(all, &of.delay);
        one(all, &of.snap);
        one(all, &of.edges);
        reruns(all, &of.reruns);
    }
}

adds! {
    /// Those of a cap.
    cap(all, of: Option<Cap>) => formed::cap_opens(match *of { Some(v) => Some(cap_of(v)), None => None }), {
        proof! { lemma_views(); }
        if let Some(of) = of {
            one(all, &of.n);
            maybe(all, &of.per);
            one(all, &of.past);
            maybe_order(all, &of.order);
        }
    }
}

adds! {
    /// Those of what is not raised again.
    dedup(all, of: Option<Dedup>) => formed::dedup_opens(match *of { Some(v) => Some(dedup_of(v)), None => None }), {
        proof! { lemma_views(); }
        match of {
            Some(Dedup::SameEvents(limit) | Dedup::SameValues(_, limit)) => maybe(all, limit),
            Some(Dedup::Joins(open_for, at_most, _)) => {
                one(all, open_for);
                maybe(all, at_most);
            }
            None => {}
        }
    }
}

adds! {
    /// Those of a suppression.
    suppression(all, of: Option<(Choice<i64>, Keyed, bool)>) => formed::suppression_opens(match *of { Some(v) => Some((span_of(v.0), keyed_of(v.1), v.2)), None => None }), {
        proof! { lemma_views(); }
        if let Some(of) = of {
            one(all, &of.0);
            keyed(all, &of.1);
        }
    }
}

/// Those of the guardrails.
#[verus_spec(
    ensures
        opened(final(all)@) == opened(old(all)@) + formed::each_guardrail(guardrails_of(*of)).flatten(),
)]
fn guardrails<'a>(
    all: &mut Vec<Opened<'a>>,
    of: &'a Vec<(Choice<u64>, Choice<i64>, Option<String>)>,
) {
    let mut i: usize = 0;
    proof! { lemma_none(formed::each_guardrail(guardrails_of(*of))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            formed::each_guardrail(guardrails_of(*of)).len() == of@.len(),
            opened(all@) == opened(old(all)@) + first(formed::each_guardrail(guardrails_of(*of)), i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { lemma_flat(formed::each_guardrail(guardrails_of(*of)), i as int); lemma_views(); }
        one(all, &of[i].0);
        one(all, &of[i].1);
        i += 1;
    }
}

/// The open values of the alert level.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    ensures
        opened(final(all)@) == opened(old(all)@) + alert_opens(alert_of(*of)),
)]
pub(crate) fn of_alert<'a>(all: &mut Vec<Opened<'a>>, of: &'a Alert) {
    proof! { lemma_views(); }
    schedule(all, &of.schedule);
    one(all, &of.trigger.1);
    cap(all, &of.cap);
    dedup(all, &of.dedup);
    suppression(all, &of.suppression);
    guardrails(all, &of.guardrails);
}

/// Those of the bounds.
#[verus_spec(
    ensures
        opened(final(all)@) == opened(old(all)@) + each_bound(bounds_of(*of)).flatten(),
)]
pub(crate) fn bounds<'a>(all: &mut Vec<Opened<'a>>, of: &'a Vec<(String, Choice<Value>)>) {
    let mut i: usize = 0;
    proof! { lemma_none(each_bound(bounds_of(*of))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            each_bound(bounds_of(*of)).len() == of@.len(),
            opened(all@) == opened(old(all)@) + first(each_bound(bounds_of(*of)), i as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { lemma_flat(each_bound(bounds_of(*of)), i as int); lemma_views(); }
        one(all, &of[i].1);
        i += 1;
    }
}
