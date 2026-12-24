//! Which formal module a module is.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::module as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

#[cfg(verus_keep_ghost)]
use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::value::{Value, value_of, values_of};

verus! {

/// An option that is set, or open, whose values are the definition's own.
pub open spec fn chosen<T>(of: Choice<T>) -> formal::Choice<T> {
    match of {
        Choice::Set(v) => formal::Choice::Set(v),
        Choice::Open(open) => formal::Choice::Open(
            formal::Open {
                id: open.id@,
                candidates: match open.candidates {
                    Some(all) => Some(all@),
                    None => None,
                },
            },
        ),
    }
}

/// Where a name stands first; below 0 where it doesn't.
#[verifier::opaque]
pub open spec fn first_at<T>(of: Seq<(Text, T)>, name: Text) -> int
    decreases of.len(),
{
    if of.len() == 0 {
        -1
    } else if first_at(of.drop_last(), name) >= 0 {
        first_at(of.drop_last(), name)
    } else if of.last().0 == name {
        of.len() - 1
    } else {
        -1
    }
}

/// It is there, and nowhere before.
pub proof fn lemma_first_at<T>(of: Seq<(Text, T)>, name: Text)
    ensures
        -1 <= first_at(of, name) < of.len(),
        first_at(of, name) >= 0 ==> of[first_at(of, name)].0 == name,
        forall|k: int| 0 <= k < first_at(of, name) ==> (#[trigger] of[k]).0 != name,
        first_at(of, name) < 0 ==> forall|k: int|
            0 <= k < of.len() ==> (#[trigger] of[k]).0 != name,
    decreases of.len(),
{
    reveal_with_fuel(first_at, 2);
    if of.len() > 0 {
        let rest = of.drop_last();
        lemma_first_at(rest, name);
        assert forall|k: int| 0 <= k < rest.len() implies (#[trigger] of[k]) == rest[k] by {}
    }
}

/// Things by their names: the first, where a name stands twice.
pub open spec fn named<T>(of: Seq<(Text, T)>) -> Map<Text, T> {
    Map::new(Seq::new(of.len(), |i: int| of[i].0).to_set(), |name: Text| of[first_at(of, name)].1)
}

/// What it is to the definition.
pub open spec fn module_of(of: Module) -> formal::Module
    decreases of,
{
    formal::Module {
        language: of.language@,
        profile: of.profile@,
        plans: named(named_plans_of(of.plans)),
        once: names_of(of.once).to_set(),
        tokenizers: named(renames_of(of.tokenizers)),
        context: names_of(of.context),
        bounds: bounds_of(of.bounds),
        alert: match of.alert {
            Some(v) => Some(alert_of(v)),
            None => None,
        },
    }
}

/// What it is to the definition.
pub open spec fn keyed_of(of: Keyed) -> formal::Keyed
    decreases of,
{
    formal::Keyed {
        terms: terms_of(of.terms),
        missing: match of.missing {
            Some(v) => Some(chosen(v)),
            None => None,
        },
        list: chosen(of.list),
    }
}

/// What it is to the definition.
pub open spec fn order_key_of(of: OrderKey) -> formal::OrderKey
    decreases of,
{
    formal::OrderKey { by: term_of(of.by), dir: chosen(of.dir), missing: chosen(of.missing) }
}

/// What it is to the definition.
pub open spec fn reach_of(of: Reach) -> formal::Reach
    decreases of,
{
    match of {
        Reach::Run => formal::Reach::Run,
        Reach::All => formal::Reach::All,
        Reach::Between(a, b) => formal::Reach::Between(term_of(a), term_of(b)),
    }
}

/// What it is to the definition.
pub open spec fn plan_of(of: Plan) -> formal::Plan
    decreases of,
{
    match of {
        Plan::Source { names, clock, window } => formal::Plan::Source {
            names: names_of(names),
            clock: chosen(clock),
            window: reach_of(window),
        },
        Plan::Reference { name, columns } => formal::Plan::Reference {
            name: name@,
            columns: names_of(columns),
        },
        Plan::Alerts { rule, clock, window } => formal::Plan::Alerts {
            rule: rule@,
            clock: chosen(clock),
            window: reach_of(window),
        },
        Plan::Values { columns, rows } => formal::Plan::Values {
            columns: names_of(columns),
            rows: rows_of(rows),
        },
        Plan::Ref { plan } => formal::Plan::Ref { plan: plan@ },
        Plan::Filter { input, condition } => formal::Plan::Filter {
            input: Box::new(plan_of(*input)),
            condition: predicate_of(condition),
        },
        Plan::Map { input, set, keep, drop } => formal::Plan::Map {
            input: Box::new(plan_of(*input)),
            set: columns_of(set),
            keep: match keep {
                Some(v) => Some(naming_of(v)),
                None => None,
            },
            drop: naming_of(drop),
        },
        Plan::Expand { input, columns, index, missing, empty, maps } => formal::Plan::Expand {
            input: Box::new(plan_of(*input)),
            columns: renames_of(columns),
            index: match index {
                Some(v) => Some(v@),
                None => None,
            },
            missing: chosen(missing),
            empty: chosen(empty),
            maps: chosen(maps),
        },
        Plan::Hop { input, time, size, step, origin, partial, start, end } => formal::Plan::Hop {
            input: Box::new(plan_of(*input)),
            time: term_of(time),
            size: span_of(size),
            step: span_of(step),
            origin: match origin {
                Some(v) => Some(term_of(v)),
                None => None,
            },
            partial: chosen(partial),
            start: start@,
            end: end@,
        },
        Plan::Union { inputs, tag } => formal::Plan::Union {
            inputs: plans_of(inputs),
            tag: match tag {
                Some(v) => Some(v@),
                None => None,
            },
        },
        Plan::Group {
            input,
            names,
            keys,
            aggs,
            max_groups,
            past,
            on_empty,
        } => formal::Plan::Group {
            input: Box::new(plan_of(*input)),
            names: names_of(names),
            keys: keyed_of(keys),
            aggs: aggregates_of(aggs),
            max_groups: match max_groups {
                Some(v) => Some(limit_of(v)),
                None => None,
            },
            past: match past {
                Some(v) => Some(chosen(v)),
                None => None,
            },
            on_empty: match on_empty {
                Some(v) => Some(chosen(v)),
                None => None,
            },
        },
        Plan::Window {
            input,
            partition,
            order,
            frame,
            before,
            after,
            aggs,
        } => formal::Plan::Window {
            input: Box::new(plan_of(*input)),
            partition: keyed_of(partition),
            order: ordering_of(order),
            frame: frame_of(frame),
            before: match before {
                Some(v) => Some(predicate_of(v)),
                None => None,
            },
            after: match after {
                Some(v) => Some(predicate_of(v)),
                None => None,
            },
            aggs: aggregates_of(aggs),
        },
        Plan::Session {
            input,
            partition,
            order,
            time,
            first,
            starts,
            ends,
            max_gap,
            max_span,
            max_rows,
            edge,
            name,
        } => formal::Plan::Session {
            input: Box::new(plan_of(*input)),
            partition: keyed_of(partition),
            order: ordering_of(order),
            time: term_of(time),
            first: match first {
                Some(v) => Some(v@),
                None => None,
            },
            starts: match starts {
                Some(v) => Some(predicate_of(v)),
                None => None,
            },
            ends: match ends {
                Some(v) => Some(predicate_of(v)),
                None => None,
            },
            max_gap: match max_gap {
                Some(v) => Some(amount_of(v)),
                None => None,
            },
            max_span: match max_span {
                Some(v) => Some(amount_of(v)),
                None => None,
            },
            max_rows: match max_rows {
                Some(v) => Some(limit_of(v)),
                None => None,
            },
            edge: match edge {
                Some(v) => Some(chosen(v)),
                None => None,
            },
            name: name@,
        },
        Plan::Scan { input, partition, order, state, steps, emit } => formal::Plan::Scan {
            input: Box::new(plan_of(*input)),
            partition: keyed_of(partition),
            order: ordering_of(order),
            state: columns_of(state),
            steps: updates_of(steps),
            emit: predicate_of(emit),
        },
        Plan::Fill { input, keys, axis, from, to, step, set, on_empty } => formal::Plan::Fill {
            input: Box::new(plan_of(*input)),
            keys: names_of(keys),
            axis: axis@,
            from: term_of(from),
            to: term_of(to),
            step: amount_of(step),
            set: columns_of(set),
            on_empty: match on_empty {
                Some(v) => Some(chosen(v)),
                None => None,
            },
        },
        Plan::Keep { input, n, per, order, ties, past } => formal::Plan::Keep {
            input: Box::new(plan_of(*input)),
            n: limit_of(n),
            per: keyed_of(per),
            order: ordering_of(order),
            ties: chosen(ties),
            past: chosen(past),
        },
        Plan::Join {
            kind,
            left,
            right,
            on,
            missing,
            list,
            condition,
            names,
            clash,
        } => formal::Plan::Join {
            kind,
            left: Box::new(plan_of(*left)),
            right: Box::new(plan_of(*right)),
            on: ends_of(on),
            missing: match missing {
                Some(v) => Some(chosen(v)),
                None => None,
            },
            list: chosen(list),
            condition: match condition {
                Some(v) => Some(predicate_of(v)),
                None => None,
            },
            names: named(renames_of(names)),
            clash: chosen(clash),
        },
        Plan::Sequence {
            steps,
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
        } => formal::Plan::Sequence {
            steps: steps_of(steps),
            order: ordering_of(order),
            in_order: chosen(in_order),
            reuse: chosen(reuse),
            ties: chosen(ties),
            within: match within {
                Some(v) => Some(span_of(v)),
                None => None,
            },
            edge: match edge {
                Some(v) => Some(chosen(v)),
                None => None,
            },
            until: match until {
                Some(v) => Some(until_of(v)),
                None => None,
            },
            settled: match settled {
                Some(v) => Some(chosen(v)),
                None => None,
            },
            pick: chosen(pick),
            missing: match missing {
                Some(v) => Some(chosen(v)),
                None => None,
            },
            list: chosen(list),
        },
        Plan::Path {
            link,
            from,
            to,
            min,
            max,
            time,
            start,
            end,
            first,
            last,
            hops,
        } => formal::Plan::Path {
            link: Box::new(plan_of(*link)),
            from: term_of(from),
            to: term_of(to),
            min: limit_of(min),
            max: match max {
                Some(v) => Some(limit_of(v)),
                None => None,
            },
            time: match time {
                Some(v) => Some(term_of(v)),
                None => None,
            },
            start: match start {
                Some(v) => Some(predicate_of(v)),
                None => None,
            },
            end: match end {
                Some(v) => Some(predicate_of(v)),
                None => None,
            },
            first: first@,
            last: last@,
            hops: hops@,
        },
        Plan::Apply { input, params, plan, left, max, past } => formal::Plan::Apply {
            input: Box::new(plan_of(*input)),
            params: columns_of(params),
            plan: Box::new(plan_of(*plan)),
            left,
            max: match max {
                Some(v) => Some(limit_of(v)),
                None => None,
            },
            past: match past {
                Some(v) => Some(chosen(v)),
                None => None,
            },
        },
        Plan::Opaque { call, inputs, rows, sets } => formal::Plan::Opaque {
            call: opaque_of(call),
            inputs: plans_of(inputs),
            rows,
            sets: match sets {
                Some(v) => Some(names_of(v)),
                None => None,
            },
        },
        Plan::Write { input, target } => formal::Plan::Write {
            input: Box::new(plan_of(*input)),
            target: target@,
        },
    }
}

/// What it is to the definition.
pub open spec fn step_of(of: Step) -> formal::Step
    decreases of,
{
    formal::Step {
        name: of.name@,
        input: Box::new(plan_of(*of.input)),
        by: terms_of(of.by),
        condition: match of.condition {
            Some(v) => Some(predicate_of(v)),
            None => None,
        },
        times: limit_of(of.times),
        within: match of.within {
            Some(v) => Some(span_of(v)),
            None => None,
        },
        edge: match of.edge {
            Some(v) => Some(chosen(v)),
            None => None,
        },
        forbid: of.forbid,
        ties: match of.ties {
            Some(v) => Some(chosen(v)),
            None => None,
        },
    }
}

/// What it is to the definition.
pub open spec fn until_of(of: Until) -> formal::Until
    decreases of,
{
    formal::Until {
        input: Box::new(plan_of(*of.input)),
        by: terms_of(of.by),
        edges: chosen(of.edges),
    }
}

/// What it is to the definition.
pub open spec fn frame_of(of: Frame) -> formal::Frame
    decreases of,
{
    match of {
        Frame::All => formal::Frame::All,
        Frame::Rows(a, b) => formal::Frame::Rows(
            match a {
                Some(v) => Some(v as int),
                None => None,
            },
            match b {
                Some(v) => Some(v as int),
                None => None,
            },
        ),
        Frame::Span { from, to, of, edges, rows } => formal::Frame::Span {
            from: match from {
                Some(v) => Some(value_of(v)),
                None => None,
            },
            to: match to {
                Some(v) => Some(value_of(v)),
                None => None,
            },
            of: term_of(of),
            edges: chosen(edges),
            rows: match rows {
                Some(v) => Some(
                    (
                        match v.0 {
                            Some(v) => Some(v as int),
                            None => None,
                        },
                        match v.1 {
                            Some(v) => Some(v as int),
                            None => None,
                        },
                    ),
                ),
                None => None,
            },
        },
    }
}

/// What it is to the definition.
pub open spec fn aggregate_of(of: Aggregate) -> formal::Aggregate
    decreases of,
{
    formal::Aggregate {
        name: of.name@,
        agg: agg_of(of.agg),
        of: match of.of {
            Some(v) => Some(term_of(v)),
            None => None,
        },
        condition: match of.condition {
            Some(v) => Some(predicate_of(v)),
            None => None,
        },
        each: of.each,
        skip_missing: chosen(of.skip_missing),
        empty: match of.empty {
            Some(v) => Some(value_of(v)),
            None => None,
        },
        order: match of.order {
            Some(v) => Some(ordering_of(v)),
            None => None,
        },
        max: match of.max {
            Some(v) => Some(limit_of(v)),
            None => None,
        },
        estimate: match of.estimate {
            Some(v) => Some(estimate_of(v)),
            None => None,
        },
    }
}

/// What it is to the definition.
pub open spec fn agg_of(of: Agg) -> formal::Agg
    decreases of,
{
    match of {
        Agg::Count => formal::Agg::Count,
        Agg::Distinct => formal::Agg::Distinct,
        Agg::Sum => formal::Agg::Sum,
        Agg::Avg => formal::Agg::Avg,
        Agg::Min => formal::Agg::Min,
        Agg::Max => formal::Agg::Max,
        Agg::Stdev(a, b) => formal::Agg::Stdev(chosen(a), chosen(b)),
        Agg::Variance(a, b) => formal::Agg::Variance(chosen(a), chosen(b)),
        Agg::Percentile(a, b) => formal::Agg::Percentile(value_of(a), chosen(b)),
        Agg::First => formal::Agg::First,
        Agg::Last => formal::Agg::Last,
        Agg::Any => formal::Agg::Any,
        Agg::List => formal::Agg::List,
        Agg::Distincts => formal::Agg::Distincts,
        Agg::RowNumber => formal::Agg::RowNumber,
        Agg::Rank => formal::Agg::Rank,
        Agg::Lag(a) => formal::Agg::Lag(a as nat),
        Agg::Lead(a) => formal::Agg::Lead(a as nat),
    }
}

/// What it is to the definition.
pub open spec fn opaque_of(of: Opaque) -> formal::Opaque
    decreases of,
{
    formal::Opaque {
        name: of.name@,
        args: arguments_of(of.args),
        reads: of.reads,
        repeats: of.repeats,
        on_failure: of.on_failure,
        holds: match of.holds {
            Some(v) => Some(Box::new(predicate_of(*v))),
            None => None,
        },
    }
}

/// What it is to the definition.
pub open spec fn argument_of(of: Argument) -> formal::Argument
    decreases of,
{
    match of {
        Argument::Row => formal::Argument::Row,
        Argument::Term(a, b) => formal::Argument::Term(
            match a {
                Some(v) => Some(v@),
                None => None,
            },
            term_of(b),
        ),
    }
}

/// What it is to the definition.
pub open spec fn term_of(of: Term) -> formal::Term
    decreases of,
{
    match of {
        Term::Field(a, b) => formal::Term::Field(
            a@,
            match b {
                Some(v) => Some(v@),
                None => None,
            },
        ),
        Term::Const(a) => formal::Term::Const(value_of(a)),
        Term::Call(a, b, c) => formal::Term::Call(function_of(a), terms_of(b), c),
        Term::Choose(a, b) => formal::Term::Choose(
            cases_of(a),
            match b {
                Some(v) => Some(Box::new(term_of(*v))),
                None => None,
            },
        ),
        Term::Bool(a) => formal::Term::Bool(Box::new(predicate_of(*a))),
        Term::Scalar(a, b, c) => formal::Term::Scalar(Box::new(plan_of(*a)), b@, columns_of(c)),
        Term::Now => formal::Term::Now,
        Term::Start => formal::Term::Start,
        Term::End => formal::Term::End,
        Term::Param(a) => formal::Term::Param(a@),
        Term::Element(a) => formal::Term::Element(a@),
        Term::Row => formal::Term::Row,
        Term::Opaque(a) => formal::Term::Opaque(opaque_of(a)),
        Term::Open(a) => formal::Term::Open(open_term_of(a)),
    }
}

/// What it is to the definition.
pub open spec fn predicate_of(of: Predicate) -> formal::Predicate
    decreases of,
{
    match of {
        Predicate::All(a) => formal::Predicate::All(predicates_of(a)),
        Predicate::Any(a) => formal::Predicate::Any(predicates_of(a)),
        Predicate::Not(a) => formal::Predicate::Not(Box::new(predicate_of(*a))),
        Predicate::Settle(a) => formal::Predicate::Settle(Box::new(predicate_of(*a))),
        Predicate::Lit(a) => formal::Predicate::Lit(a),
        Predicate::Present(a, b) => formal::Predicate::Present(term_of(a), chosen(b)),
        Predicate::Truth(a) => formal::Predicate::Truth(term_of(a)),
        Predicate::Some(a, b, c) => formal::Predicate::Some(
            term_of(a),
            b@,
            Box::new(predicate_of(*c)),
        ),
        Predicate::Every(a, b, c) => formal::Predicate::Every(
            term_of(a),
            b@,
            Box::new(predicate_of(*c)),
        ),
        Predicate::Test(a) => formal::Predicate::Test(test_of(a)),
        Predicate::Open(a) => formal::Predicate::Open(open_predicate_of(a)),
    }
}

/// What it is to the definition.
pub open spec fn test_of(of: Test) -> formal::Test
    decreases of,
{
    formal::Test {
        test: term_of(of.test),
        op: op_of(of.op),
        values: terms_of(of.values),
        matches: chosen(of.matches),
        case: chosen(of.case),
        convert: match of.convert {
            Some(v) => Some(chosen(v)),
            None => None,
        },
        elements: chosen(of.elements),
        negated: chosen(of.negated),
        missing: chosen(of.missing),
        both_missing: chosen(of.both_missing),
    }
}

/// What it is to the definition.
pub open spec fn op_of(of: Op) -> formal::Op
    decreases of,
{
    match of {
        Op::Eq => formal::Op::Eq,
        Op::Lt => formal::Op::Lt,
        Op::Le => formal::Op::Le,
        Op::Gt => formal::Op::Gt,
        Op::Ge => formal::Op::Ge,
        Op::Prefix => formal::Op::Prefix,
        Op::Suffix => formal::Op::Suffix,
        Op::Contains => formal::Op::Contains,
        Op::Glob(a) => formal::Op::Glob(chosen(a)),
        Op::Regex(a, b, c) => formal::Op::Regex(chosen(a), b@, chosen(c)),
        Op::Word(a, b) => formal::Op::Word(option_of(a), chosen(b)),
        Op::Cidr => formal::Op::Cidr,
    }
}

/// What it is to the definition.
pub open spec fn alert_of(of: Alert) -> formal::Alert
    decreases of,
{
    formal::Alert {
        schedule: schedule_of(of.schedule),
        active: match of.active {
            Some(v) => Some(hours_list_of(v)),
            None => None,
        },
        unit: of.unit,
        group_by: terms_of(of.group_by),
        trigger: (of.trigger.0, limit_of(of.trigger.1)),
        cap: match of.cap {
            Some(v) => Some(cap_of(v)),
            None => None,
        },
        dedup: match of.dedup {
            Some(v) => Some(dedup_of(v)),
            None => None,
        },
        consumes: match of.consumes {
            Some(v) => Some(terms_of(v)),
            None => None,
        },
        suppression: match of.suppression {
            Some(v) => Some((span_of(v.0), keyed_of(v.1), v.2)),
            None => None,
        },
        guardrails: guardrails_of(of.guardrails),
        payload: columns_of(of.payload),
    }
}

/// What it is to the definition.
pub open spec fn naming_of(of: Naming) -> formal::Naming {
    formal::Naming { names: names_of(of.names), like: names_of(of.like) }
}

/// What it is to the definition.
pub open spec fn date_of(of: MonthDay) -> formal::MonthDay {
    match of {
        MonthDay::Nth(n) => formal::MonthDay::Nth(n as nat),
        MonthDay::Last => formal::MonthDay::Last,
    }
}

/// What they are to the definition.
pub open spec fn dates_of(of: Vec<MonthDay>) -> Seq<formal::MonthDay> {
    of@.map_values(|d: MonthDay| date_of(d))
}

/// What they are to the definition.
pub open spec fn days_of(of: Days) -> formal::Days {
    match of {
        Days::OfWeek(of) => formal::Days::OfWeek(counts_of(of)),
        Days::OfMonth(of) => formal::Days::OfMonth(dates_of(of)),
    }
}

/// A time that may be left out, to the definition.
pub open spec fn instant_of(of: Option<i64>) -> Option<int> {
    match of {
        Some(at) => Some(at as int),
        None => None,
    }
}

/// What it is to the definition.
pub open spec fn calendar_of(of: Calendar) -> formal::Calendar {
    formal::Calendar {
        grammar: of.grammar,
        text: of.text@,
        zone: option_of(of.zone),
        start: instant_of(of.start),
    }
}

/// What they are to the definition.
pub open spec fn calendars_of(of: Vec<Calendar>) -> Seq<formal::Calendar> {
    of@.map_values(|c: Calendar| calendar_of(c))
}

/// What it is to the definition.
pub open spec fn timing_of(of: Timing) -> formal::Timing {
    match of {
        Timing::Every(every) => formal::Timing::Every(span_of(every)),
        Timing::Times(times) => formal::Timing::Times(calendars_of(times)),
        Timing::Stream => formal::Timing::Stream,
    }
}

/// What it is to the definition.
pub open spec fn hours_of(of: Hours) -> formal::Hours
    decreases of,
{
    formal::Hours { days: days_of(of.days), from: of.from@, to: of.to@, zone: of.zone@ }
}

/// What it is to the definition.
pub open spec fn schedule_of(of: Schedule) -> formal::Schedule
    decreases of,
{
    formal::Schedule {
        timing: timing_of(of.timing),
        begins: instant_of(of.begins),
        ends: instant_of(of.ends),
        lookback: match of.lookback {
            Some(v) => Some(span_of(v)),
            None => None,
        },
        delay: span_of(of.delay),
        snap: span_of(of.snap),
        edges: chosen(of.edges),
        reruns: spans_of(of.reruns),
    }
}

/// What it is to the definition.
pub open spec fn cap_of(of: Cap) -> formal::Cap
    decreases of,
{
    formal::Cap {
        n: limit_of(of.n),
        per: match of.per {
            Some(v) => Some(span_of(v)),
            None => None,
        },
        order: match of.order {
            Some(v) => Some(ordering_of(v)),
            None => None,
        },
        past: chosen(of.past),
    }
}

/// What it is to the definition.
pub open spec fn dedup_of(of: Dedup) -> formal::Dedup
    decreases of,
{
    match of {
        Dedup::SameEvents(a) => formal::Dedup::SameEvents(
            match a {
                Some(v) => Some(span_of(v)),
                None => None,
            },
        ),
        Dedup::SameValues(a, b) => formal::Dedup::SameValues(
            terms_of(a),
            match b {
                Some(v) => Some(span_of(v)),
                None => None,
            },
        ),
        Dedup::Joins(a, b, c) => formal::Dedup::Joins(
            span_of(a),
            match b {
                Some(v) => Some(span_of(v)),
                None => None,
            },
            terms_of(c),
        ),
    }
}

/// What it is to the definition.
pub open spec fn estimate_of(of: Estimate) -> formal::Estimate
    decreases of,
{
    formal::Estimate {
        exact_up_to: match of.exact_up_to {
            Some(v) => Some(v as nat),
            None => None,
        },
        low: of.low,
    }
}

/// What it is to the definition.
pub open spec fn capture_group_of(of: CaptureGroup) -> formal::CaptureGroup
    decreases of,
{
    match of {
        CaptureGroup::Number(a) => formal::CaptureGroup::Number(a as nat),
        CaptureGroup::Name(a) => formal::CaptureGroup::Name(a@),
        CaptureGroup::Named => formal::CaptureGroup::Named,
    }
}

/// What it is to the definition.
pub open spec fn function_of(of: Function) -> formal::Function
    decreases of,
{
    match of {
        Function::Lower { case } => formal::Function::Lower { case: chosen(case) },
        Function::Upper { case } => formal::Function::Upper { case: chosen(case) },
        Function::Length { unit } => formal::Function::Length { unit: chosen(unit) },
        Function::Substring { unit } => formal::Function::Substring { unit: chosen(unit) },
        Function::Concat { missing } => formal::Function::Concat {
            missing: match missing {
                Some(v) => Some(v@),
                None => None,
            },
        },
        Function::Trim { chars, side } => formal::Function::Trim {
            chars: match chars {
                Some(v) => Some(v@),
                None => None,
            },
            side: chosen(side),
        },
        Function::Replace { dialect, case, first } => formal::Function::Replace {
            dialect: match dialect {
                Some(v) => Some((chosen(v.0), v.1@)),
                None => None,
            },
            case: chosen(case),
            first: chosen(first),
        },
        Function::Capture {
            pattern,
            dialect,
            case,
            flags,
            group,
            no_match,
            all,
            max,
        } => formal::Function::Capture {
            pattern: pattern@,
            dialect: chosen(dialect),
            case: chosen(case),
            flags: flags@,
            group: match group {
                Some(v) => Some(capture_group_of(v)),
                None => None,
            },
            no_match: chosen(no_match),
            all: chosen(all),
            max: match max {
                Some(v) => Some(limit_of(v)),
                None => None,
            },
        },
        Function::Split => formal::Function::Split,
        Function::Join => formal::Function::Join,
        Function::Truncate { max, unit, past } => formal::Function::Truncate {
            max: limit_of(max),
            unit: chosen(unit),
            past: chosen(past),
        },
        Function::Cast { to, on_fail, unit, fraction } => formal::Function::Cast {
            to,
            on_fail: chosen(on_fail),
            unit: match unit {
                Some(v) => Some(v as int),
                None => None,
            },
            fraction: chosen(fraction),
        },
        Function::Add => formal::Function::Add,
        Function::Subtract => formal::Function::Subtract,
        Function::Multiply => formal::Function::Multiply,
        Function::Divide { result } => formal::Function::Divide { result: chosen(result) },
        Function::Modulo { result } => formal::Function::Modulo { result: chosen(result) },
        Function::Abs => formal::Function::Abs,
        Function::Floor => formal::Function::Floor,
        Function::Ceil => formal::Function::Ceil,
        Function::Sqrt => formal::Function::Sqrt,
        Function::Log { base } => formal::Function::Log {
            base: match base {
                Some(v) => Some(value_of(v)),
                None => None,
            },
        },
        Function::Pow => formal::Function::Pow,
        Function::Round { half, digits } => formal::Function::Round {
            half: chosen(half),
            digits: digits as int,
        },
        Function::Least => formal::Function::Least,
        Function::Greatest => formal::Function::Greatest,
        Function::Coalesce { empty } => formal::Function::Coalesce { empty: chosen(empty) },
        Function::Bin { width, origin } => formal::Function::Bin {
            width: amount_of(width),
            origin: match origin {
                Some(v) => Some(Box::new(term_of(*v))),
                None => None,
            },
        },
        Function::DateDiff { unit, count, zone } => formal::Function::DateDiff {
            unit,
            count,
            zone: option_of(zone),
        },
        Function::DatePart { part, zone } => formal::Function::DatePart {
            part,
            zone: option_of(zone),
        },
        Function::FormatTime { format, zone } => formal::Function::FormatTime {
            format: format@,
            zone: option_of(zone),
        },
        Function::ParseTime { format, zone, on_fail } => formal::Function::ParseTime {
            format: format@,
            zone: option_of(zone),
            on_fail: chosen(on_fail),
        },
        Function::FormatNumber {
            base,
            width,
            decimals,
            case,
            separator,
            negative,
        } => formal::Function::FormatNumber {
            base: base as nat,
            width: match width {
                Some(v) => Some(v as nat),
                None => None,
            },
            decimals: match decimals {
                Some(v) => Some(v as nat),
                None => None,
            },
            case,
            separator: match separator {
                Some(v) => Some(v@),
                None => None,
            },
            negative,
        },
        Function::ParseJson { on_fail } => formal::Function::ParseJson { on_fail: chosen(on_fail) },
        Function::ToJson => formal::Function::ToJson,
        Function::Get => formal::Function::Get,
        Function::List => formal::Function::List,
        Function::Size => formal::Function::Size,
        Function::ListDistinct => formal::Function::ListDistinct,
        Function::ListSort => formal::Function::ListSort,
        Function::ListSum => formal::Function::ListSum,
        Function::ListConcat => formal::Function::ListConcat,
        Function::ListZip => formal::Function::ListZip,
        Function::Reverse => formal::Function::Reverse,
        Function::BitAnd => formal::Function::BitAnd,
        Function::BitOr => formal::Function::BitOr,
        Function::BitXor => formal::Function::BitXor,
        Function::Sin => formal::Function::Sin,
        Function::Cos => formal::Function::Cos,
        Function::Tan => formal::Function::Tan,
        Function::Asin => formal::Function::Asin,
        Function::Acos => formal::Function::Acos,
        Function::Atan => formal::Function::Atan,
        Function::Exp => formal::Function::Exp,
        Function::Atan2 => formal::Function::Atan2,
        Function::TypeOf => formal::Function::TypeOf,
        Function::IndexOf => formal::Function::IndexOf,
        Function::Slice => formal::Function::Slice,
        Function::Entries => formal::Function::Entries,
        Function::ListMap { name, make } => formal::Function::ListMap {
            name: name@,
            make: Box::new(term_of(*make)),
        },
        Function::ListFilter { name, condition } => formal::Function::ListFilter {
            name: name@,
            condition: Box::new(predicate_of(*condition)),
        },
        Function::UrlDecode { plus, on_fail, charset } => formal::Function::UrlDecode {
            plus: chosen(plus),
            on_fail: chosen(on_fail),
            charset: match charset {
                Some(v) => Some(v@),
                None => None,
            },
        },
        Function::Base64Decode { on_fail, charset } => formal::Function::Base64Decode {
            on_fail: chosen(on_fail),
            charset: match charset {
                Some(v) => Some(v@),
                None => None,
            },
        },
        Function::HexDecode { on_fail, charset } => formal::Function::HexDecode {
            on_fail: chosen(on_fail),
            charset: match charset {
                Some(v) => Some(v@),
                None => None,
            },
        },
        Function::Hash { algorithm } => formal::Function::Hash { algorithm },
    }
}

/// Some, each as the definition has it.
pub open spec fn named_plans_of(of: Vec<(String, Plan)>) -> Seq<(Text, formal::Plan)>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                (of@[i].0@, plan_of(of@[i].1))
            } else {
                arbitrary()
            },
    )
}

/// Some, each as the definition has it.
pub open spec fn names_of(of: Vec<String>) -> Seq<Text>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                of@[i]@
            } else {
                arbitrary()
            },
    )
}

/// Some, each as the definition has it.
pub open spec fn renames_of(of: Vec<(String, String)>) -> Seq<(Text, Text)>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                (of@[i].0@, of@[i].1@)
            } else {
                arbitrary()
            },
    )
}

/// Some, each as the definition has it.
pub open spec fn bounds_of(of: Vec<(String, Choice<Value>)>) -> Seq<
    (Text, formal::Choice<opentide_semantics::value::Value>),
>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                (of@[i].0@, amount_of(of@[i].1))
            } else {
                arbitrary()
            },
    )
}

/// Set, or open.
pub open spec fn amount_of(of: Choice<Value>) -> formal::Choice<opentide_semantics::value::Value>
    decreases of,
{
    match of {
        Choice::Set(v) => formal::Choice::Set(value_of(v)),
        Choice::Open(open) => formal::Choice::Open(open_amount_of(open)),
    }
}

/// One of several.
pub open spec fn open_amount_of(of: Open<Value>) -> formal::Open<opentide_semantics::value::Value>
    decreases of,
{
    formal::Open {
        id: of.id@,
        candidates: match of.candidates {
            Some(v) => Some(constants_of(v)),
            None => None,
        },
    }
}

/// Some, each as the definition has it.
pub open spec fn constants_of(of: Vec<Value>) -> Seq<opentide_semantics::value::Value>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                value_of(of@[i])
            } else {
                arbitrary()
            },
    )
}

/// Some, each as the definition has it.
pub open spec fn terms_of(of: Vec<Term>) -> Seq<formal::Term>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                term_of(of@[i])
            } else {
                arbitrary()
            },
    )
}

/// Some, each as the definition has it.
pub open spec fn rows_of(of: Vec<Vec<Term>>) -> Seq<Seq<formal::Term>>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                terms_of(of@[i])
            } else {
                arbitrary()
            },
    )
}

/// Some, each as the definition has it.
pub open spec fn columns_of(of: Vec<(String, Term)>) -> Seq<(Text, formal::Term)>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                (of@[i].0@, term_of(of@[i].1))
            } else {
                arbitrary()
            },
    )
}

/// Set, or open.
pub open spec fn span_of(of: Choice<i64>) -> formal::Choice<int>
    decreases of,
{
    match of {
        Choice::Set(v) => formal::Choice::Set(v as int),
        Choice::Open(open) => formal::Choice::Open(open_span_of(open)),
    }
}

/// One of several.
pub open spec fn open_span_of(of: Open<i64>) -> formal::Open<int>
    decreases of,
{
    formal::Open {
        id: of.id@,
        candidates: match of.candidates {
            Some(v) => Some(amounts_of(v)),
            None => None,
        },
    }
}

/// Some, each as the definition has it.
pub open spec fn amounts_of(of: Vec<i64>) -> Seq<int>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                of@[i] as int
            } else {
                arbitrary()
            },
    )
}

/// Some, each as the definition has it.
pub open spec fn plans_of(of: Vec<Plan>) -> Seq<formal::Plan>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                plan_of(of@[i])
            } else {
                arbitrary()
            },
    )
}

/// Some, each as the definition has it.
pub open spec fn aggregates_of(of: Vec<Aggregate>) -> Seq<formal::Aggregate>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                aggregate_of(of@[i])
            } else {
                arbitrary()
            },
    )
}

/// Set, or open.
pub open spec fn limit_of(of: Choice<u64>) -> formal::Choice<nat>
    decreases of,
{
    match of {
        Choice::Set(v) => formal::Choice::Set(v as nat),
        Choice::Open(open) => formal::Choice::Open(open_limit_of(open)),
    }
}

/// One of several.
pub open spec fn open_limit_of(of: Open<u64>) -> formal::Open<nat>
    decreases of,
{
    formal::Open {
        id: of.id@,
        candidates: match of.candidates {
            Some(v) => Some(counts_of(v)),
            None => None,
        },
    }
}

/// Some, each as the definition has it.
pub open spec fn counts_of(of: Vec<u64>) -> Seq<nat>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                of@[i] as nat
            } else {
                arbitrary()
            },
    )
}

/// Set, or open.
pub open spec fn ordering_of(of: Choice<Vec<OrderKey>>) -> formal::Choice<Seq<formal::OrderKey>>
    decreases of,
{
    match of {
        Choice::Set(v) => formal::Choice::Set(order_of(v)),
        Choice::Open(open) => formal::Choice::Open(open_ordering_of(open)),
    }
}

/// Some, each as the definition has it.
pub open spec fn order_of(of: Vec<OrderKey>) -> Seq<formal::OrderKey>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                order_key_of(of@[i])
            } else {
                arbitrary()
            },
    )
}

/// One of several.
pub open spec fn open_ordering_of(of: Open<Vec<OrderKey>>) -> formal::Open<Seq<formal::OrderKey>>
    decreases of,
{
    formal::Open {
        id: of.id@,
        candidates: match of.candidates {
            Some(v) => Some(orders_of(v)),
            None => None,
        },
    }
}

/// Some, each as the definition has it.
pub open spec fn orders_of(of: Vec<Vec<OrderKey>>) -> Seq<Seq<formal::OrderKey>>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                order_of(of@[i])
            } else {
                arbitrary()
            },
    )
}

/// Some, each as the definition has it.
pub open spec fn updates_of(of: Vec<(Predicate, Vec<(String, Term)>)>) -> Seq<
    (formal::Predicate, Seq<(Text, formal::Term)>),
>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                (predicate_of(of@[i].0), columns_of(of@[i].1))
            } else {
                arbitrary()
            },
    )
}

/// Some, each as the definition has it.
pub open spec fn ends_of(of: Vec<(Term, Term)>) -> Seq<(formal::Term, formal::Term)>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                (term_of(of@[i].0), term_of(of@[i].1))
            } else {
                arbitrary()
            },
    )
}

/// Some, each as the definition has it.
pub open spec fn steps_of(of: Vec<Step>) -> Seq<formal::Step>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                step_of(of@[i])
            } else {
                arbitrary()
            },
    )
}

/// Some, each as the definition has it.
pub open spec fn arguments_of(of: Vec<Argument>) -> Seq<formal::Argument>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                argument_of(of@[i])
            } else {
                arbitrary()
            },
    )
}

/// Some, each as the definition has it.
pub open spec fn cases_of(of: Vec<(Predicate, Term)>) -> Seq<(formal::Predicate, formal::Term)>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                (predicate_of(of@[i].0), term_of(of@[i].1))
            } else {
                arbitrary()
            },
    )
}

/// One of several.
pub open spec fn open_term_of(of: Open<Term>) -> formal::Open<formal::Term>
    decreases of,
{
    formal::Open {
        id: of.id@,
        candidates: match of.candidates {
            Some(v) => Some(terms_of(v)),
            None => None,
        },
    }
}

/// Some, each as the definition has it.
pub open spec fn predicates_of(of: Vec<Predicate>) -> Seq<formal::Predicate>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                predicate_of(of@[i])
            } else {
                arbitrary()
            },
    )
}

/// One of several.
pub open spec fn open_predicate_of(of: Open<Predicate>) -> formal::Open<formal::Predicate>
    decreases of,
{
    formal::Open {
        id: of.id@,
        candidates: match of.candidates {
            Some(v) => Some(predicates_of(v)),
            None => None,
        },
    }
}

/// Set, or open.
pub open spec fn option_of(of: Choice<String>) -> formal::Choice<Text>
    decreases of,
{
    match of {
        Choice::Set(v) => formal::Choice::Set(v@),
        Choice::Open(open) => formal::Choice::Open(open_option_of(open)),
    }
}

/// One of several.
pub open spec fn open_option_of(of: Open<String>) -> formal::Open<Text>
    decreases of,
{
    formal::Open {
        id: of.id@,
        candidates: match of.candidates {
            Some(v) => Some(names_of(v)),
            None => None,
        },
    }
}

/// Some, each as the definition has it.
pub open spec fn hours_list_of(of: Vec<Hours>) -> Seq<formal::Hours>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                hours_of(of@[i])
            } else {
                arbitrary()
            },
    )
}

/// Some, each as the definition has it.
pub open spec fn guardrails_of(of: Vec<(Choice<u64>, Choice<i64>, Option<String>)>) -> Seq<
    (formal::Choice<nat>, formal::Choice<int>, Option<Text>),
>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                (
                    limit_of(of@[i].0),
                    span_of(of@[i].1),
                    match of@[i].2 {
                        Some(v) => Some(v@),
                        None => None,
                    },
                )
            } else {
                arbitrary()
            },
    )
}

/// Some, each as the definition has it.
pub open spec fn spans_of(of: Vec<Choice<i64>>) -> Seq<formal::Choice<int>>
    decreases of,
{
    Seq::new(
        of@.len(),
        |i: int|
            if 0 <= i < of@.len() {
                span_of(of@[i])
            } else {
                arbitrary()
            },
    )
}

} // verus!
