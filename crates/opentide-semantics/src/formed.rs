//! Which modules are well formed, and which environments a module admits
//! (specs/mir.md, "The formal definition").

use vstd::multiset::Multiset;
use vstd::prelude::*;

use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::given::names_are_given;
use crate::meaning::*;
use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::number::fraction;
use crate::part::*;
#[cfg(verus_keep_ghost)]
use crate::text::{fits, two_digits};
use crate::truth::Truth;
use crate::value::*;
use crate::words::*;

verus! {

/// Whether no name stands twice.
#[verifier::opaque]
pub open spec fn each_once(names: Seq<Text>) -> bool {
    forall|i: int, j: int| 0 <= i < j < names.len() ==> #[trigger] names[i] != #[trigger] names[j]
}

/// "`names` MUST give no two columns one name."
pub open spec fn apart(names: Map<Text, Text>) -> bool {
    forall|a: Text, b: Text|
        names.contains_key(a) && names.contains_key(b) && #[trigger] names[a] == #[trigger] names[b]
            ==> a == b
}

/// The names of columns with their terms.
pub open spec fn set_names(of: Seq<(Text, Term)>) -> Seq<Text> {
    of.map_values(|s: (Text, Term)| s.0)
}

/// The names of a sequence's steps.
pub open spec fn sequence_names(of: Seq<Step>) -> Seq<Text> {
    of.map_values(|s: Step| s.name)
}

/// The least and the most arguments a function takes; `None` for no most.
pub open spec fn arity(f: Function) -> (nat, Option<nat>) {
    match f {
        Function::Concat { .. } | Function::List => (0, None),
        Function::Least | Function::Greatest | Function::Coalesce { .. } | Function::ListConcat => (
            1,
            None,
        ),
        Function::ListZip => (2, None),
        Function::Substring { .. } | Function::Slice => (2, Some(3)),
        Function::Replace { .. } => (3, Some(3)),
        Function::Split
        | Function::Join
        | Function::Add
        | Function::Subtract
        | Function::Multiply
        | Function::Divide { .. }
        | Function::Modulo { .. }
        | Function::Pow
        | Function::DateDiff { .. }
        | Function::Get
        | Function::BitAnd
        | Function::BitOr
        | Function::BitXor
        | Function::Atan2
        | Function::IndexOf => (2, Some(2)),
        _ => (1, Some(1)),
    }
}

/// The tokenizers the specification names.
#[verifier::opaque]
pub open spec fn known_tokenizer(own: Map<Text, Text>, name: Text) -> bool {
    ||| own.contains_key(name)
    ||| name == "letters_digits"@
    ||| name == "ascii"@
    ||| name == "letters_digits_underscore"@
    ||| name == "not_space"@
    ||| name == "uax29"@
}

/// Whether every value an option may take is one of these.
pub open spec fn always<T>(c: Choice<T>, of: spec_fn(T) -> bool) -> bool {
    match c {
        Choice::Set(v) => of(v),
        Choice::Open(open) => match open.candidates {
            Some(all) => forall|i: int| 0 <= i < all.len() ==> of(#[trigger] all[i]),
            None => true,
        },
    }
}

/// Whether a length is above 0, whatever it is.
#[verifier::opaque]
pub open spec fn positive(c: Choice<int>) -> bool {
    always(c, |n: int| n > 0)
}

/// Whether a number is 1 or more, whatever it is.
#[verifier::opaque]
pub open spec fn at_least_one(c: Choice<nat>) -> bool {
    always(c, |n: nat| n > 0)
}

/// Whether a step leads to a next point.
pub open spec fn leads_on(v: Value) -> bool {
    (v is Int || v is Real || v is Duration) && fraction(v).0 > 0
}

/// Whether it does, whatever it is.
#[verifier::opaque]
pub open spec fn always_leads_on(c: Choice<Value>) -> bool {
    always(c, |v: Value| leads_on(v))
}

/// "An order whose first term is a time": whether there is a first.
#[verifier::opaque]
pub open spec fn is_ordered(c: Choice<Seq<OrderKey>>) -> bool {
    always(c, |of: Seq<OrderKey>| of.len() > 0)
}

/// Whether an option is `true`, or `false`, whatever it is.
#[verifier::opaque]
pub open spec fn always_is(c: Choice<bool>, b: bool) -> bool {
    always(c, |v: bool| v == b)
}

/// Whether `pick` is never `pending`.
#[verifier::opaque]
pub open spec fn never_pending(c: Choice<PickKind>) -> bool {
    always(c, |k: PickKind| !(k is Pending))
}

/// Whether a word is cut by a tokenizer that is known.
#[verifier::opaque]
pub open spec fn always_known(own: Map<Text, Text>, c: Choice<Text>) -> bool {
    always(c, |name: Text| known_tokenizer(own, name))
}

/// Whether a percentile is one: from 0 to 100.
#[verifier::opaque]
pub open spec fn is_percent(p: Value) -> bool {
    (p is Int || p is Real) && 0 <= fraction(p).0 <= 100 * fraction(p).1
}

/// Whether each of some rows has so many terms.
#[verifier::opaque]
pub open spec fn rows_well(rows: Seq<Seq<Term>>, many: nat) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> (#[trigger] rows[i]).len() == many
}

/// Whether no step of a scan sets a name twice.
#[verifier::opaque]
pub open spec fn updates_well(steps: Seq<(Predicate, Seq<(Text, Term)>)>) -> bool {
    forall|i: int| 0 <= i < steps.len() ==> each_once(set_names((#[trigger] steps[i]).1))
}

/// Whether some step is not a forbidden one.
#[verifier::opaque]
pub open spec fn some_wanted(steps: Seq<Step>) -> bool {
    exists|i: int| 0 <= i < steps.len() && !(#[trigger] steps[i]).forbid
}

/// Whether some step has a key.
#[verifier::opaque]
pub open spec fn some_keyed(steps: Seq<Step>) -> bool {
    exists|i: int| 0 <= i < steps.len() && (#[trigger] steps[i]).by.len() > 0
}

/// Whether the keys of all steps have as many terms.
#[verifier::opaque]
pub open spec fn keys_agree(steps: Seq<Step>) -> bool {
    forall|i: int, j: int|
        0 <= i < steps.len() && 0 <= j < steps.len() ==> (#[trigger] steps[i]).by.len() == (
        #[trigger] steps[j]).by.len()
}

/// "`until`: […] its `by` with as many terms as a step's."
pub open spec fn until_agrees(steps: Seq<Step>, until: Option<Until>) -> bool {
    until matches Some(of) ==> steps.len() > 0 && of.by.len() == steps[0].by.len()
}

/// "An `any` MUST NOT stand for a `list_key`, whose values depend on the node:
/// its candidates are listed."
pub open spec fn is_listed(list: Choice<ListKey>) -> bool {
    list matches Choice::Open(open) ==> open.candidates is Some
}

/// "`missing_key` is required where there is a key."
pub open spec fn keyed_well(k: Keyed) -> bool {
    &&& k.terms.len() > 0 ==> k.missing is Some
    &&& is_listed(k.list)
}

/// "`each`, on `group`, `join` and `sequence` only."
#[verifier::opaque]
pub open spec fn never_each(k: Keyed) -> bool {
    always(k.list, |l: ListKey| !(l is Each || l is Every))
}

/// "`every` is a value of a `group`'s `list_key` alone."
#[verifier::opaque]
pub open spec fn never_every(list: Choice<ListKey>) -> bool {
    always(list, |l: ListKey| !(l is Every))
}

/// "`settled`: REQUIRED with a forbidden last step", and `true` "requires
/// `within`".
pub open spec fn settled_well(
    steps: Seq<Step>,
    settled: Option<Choice<bool>>,
    within: Option<Choice<int>>,
) -> bool {
    &&& steps.len() > 0 && steps.last().forbid ==> settled is Some
    &&& settled matches Some(of) ==> (within is Some || always_is(of, false))
}

/// The names of some aggregates.
pub open spec fn aggregate_names(of: Seq<Aggregate>) -> Seq<Text> {
    of.map_values(|a: Aggregate| a.name)
}

/// Whether an aggregate has what it needs. "In a `window` only":
/// `row_number`, `rank`, `lag` and `lead`. "They read every row of it, whatever
/// its values", so `where` is refused on them.
pub open spec fn aggregate_well(a: Aggregate, in_window: bool) -> bool {
    match a.agg {
        Agg::Count => true,
        Agg::RowNumber | Agg::Rank => in_window && a.condition is None,
        Agg::Lag(n) | Agg::Lead(n) => in_window && n > 0 && a.of is Some && a.condition is None,
        Agg::First | Agg::Last => a.of is Some && a.order is Some,
        Agg::Percentile(p, _) => a.of is Some && is_percent(p),
        _ => a.of is Some,
    }
}

/// Whether all of some aggregates have.
#[verifier::opaque]
pub open spec fn aggregates_well(of: Seq<Aggregate>, in_window: bool) -> bool {
    &&& forall|i: int| 0 <= i < of.len() ==> aggregate_well(#[trigger] of[i], in_window)
    &&& each_once(aggregate_names(of))
}

/// Whether a constant's numbers fit their types.
pub open spec fn in_range(v: Value) -> bool
    decreases v,
{
    match v {
        Value::Int(n) | Value::Time(n) | Value::Duration(n) => fits(n),
        Value::Ip(six, n) => n < two_to(
            if six {
                128
            } else {
                32
            },
        ),
        Value::List(items) => forall|i: int| 0 <= i < items.len() ==> in_range(#[trigger] items[i]),
        Value::Map(items) => in_order(items) && forall|i: int|
            0 <= i < items.len() ==> in_range((#[trigger] items[i]).1),
        _ => true,
    }
}

/// What the schema requires of a plan node, and what `check` adds.
pub open spec fn plan_well(m: Module, p: Plan) -> bool {
    match p {
        Plan::Source { names, .. } => names.len() > 0,
        Plan::Values { columns, rows } => each_once(columns) && rows_well(rows, columns.len()),
        Plan::Ref { plan } => m.plans.contains_key(plan),
        Plan::Map { set, keep, drop, .. } => each_once(set_names(set)) && (keep is Some
            ==> drop.names.len() == 0 && drop.like.len() == 0),
        Plan::Expand { columns, .. } => columns.len() > 0,
        Plan::Hop { size, step, .. } => positive(size) && positive(step),
        Plan::Union { inputs, .. } => inputs.len() > 0,
        // "With no keys, all rows are one group, and `on_empty` (required
        // then)."
        Plan::Group { names, keys, aggs, max_groups, past, on_empty, .. } => {
            &&& names.len() == keys.terms.len()
            &&& each_once(names)
            &&& keyed_well(keys)
            &&& names.len() == 0 ==> on_empty is Some
            &&& max_groups is Some ==> past is Some
            &&& aggregates_well(aggs, false)
        },
        Plan::Window { partition, aggs, .. } => keyed_well(partition) && never_each(partition)
            && aggs.len() > 0 && aggregates_well(aggs, true),
        Plan::Session { partition, max_gap, max_span, edge, .. } => keyed_well(partition)
            && never_each(partition) && (max_gap is Some || max_span is Some ==> edge is Some),
        Plan::Scan { partition, state, steps, .. } => {
            &&& keyed_well(partition)
            &&& never_each(partition)
            &&& each_once(set_names(state))
            &&& updates_well(steps)
        },
        Plan::Fill { keys, step, set, on_empty, .. } => {
            &&& keys.len() == 0 ==> on_empty is Some
            &&& each_once(set_names(set))
            &&& always_leads_on(step)
        },
        Plan::Keep { per, .. } => keyed_well(per) && never_each(per),
        Plan::Join { on, missing, list, names, .. } => apart(names) && (on.len() > 0
            ==> missing is Some) && never_every(list) && is_listed(list),
        // "An order whose first term is a time."
        Plan::Sequence {
            steps,
            order,
            in_order,
            reuse,
            within,
            edge,
            settled,
            pick,
            missing,
            list,
            until,
            ..
        } => {
            &&& some_wanted(steps)
            &&& each_once(sequence_names(steps))
            &&& is_ordered(order)
            &&& within is Some ==> edge is Some
            &&& some_keyed(steps) ==> missing is Some
            &&& never_every(list)
            &&& is_listed(list)
            &&& keys_agree(steps)
            &&& until_agrees(steps, until)
            &&& settled_well(
                steps,
                settled,
                within,
            )
            // "It needs `in_order` and no `reuse`."
            &&& !never_pending(pick) ==> always_is(in_order, true) && always_is(reuse, false)
        },
        Plan::Apply { params, max, past, .. } => each_once(set_names(params)) && (max is Some
            ==> past is Some),
        Plan::Opaque { inputs, rows, .. } => !(rows is Any) ==> inputs.len() == 1,
        _ => true,
    }
}

/// Of a step.
pub open spec fn step_well(s: Step) -> bool {
    &&& s.within is Some ==> s.edge is Some
    &&& s.ties is Some
        ==> s.forbid
    // "`times` (1 by default, and never less)."
    &&& at_least_one(s.times)
}

/// Of a predicate.
pub open spec fn predicate_well(m: Module, p: Predicate) -> bool {
    match p {
        Predicate::Test(t) => match t.op {
            Op::Word(tokenizer, _) => always_known(m.tokenizers, tokenizer),
            _ => true,
        },
        _ => true,
    }
}

/// Whether numbers are written in this base.
pub open spec fn is_base(base: nat) -> bool {
    base == 2 || base == 8 || base == 10 || base == 16
}

/// Whether a logarithm can be taken to this base: "one that is not above 0, or
/// is 1, is refused".
#[verifier::opaque]
pub open spec fn is_log_base(base: Value) -> bool {
    let (n, d) = fraction(base);
    n > 0 && n != d
}

/// "Refused: `width` beside `separator`, and a complement in base 10", which is
/// the base where none is written.
pub open spec fn number_well(
    base: nat,
    width: Option<nat>,
    separator: Option<Text>,
    negative: Negative,
) -> bool {
    &&& is_base(base)
    &&& width is None || separator is None
    &&& negative is Sign || base != 10
}

/// Of a term.
pub open spec fn term_well(x: Term) -> bool {
    match x {
        Term::Const(v) => in_range(v),
        Term::Call(f, args, _) => {
            &&& arity(f).0 <= args.len()
            &&& arity(f).1 matches Some(most) ==> args.len() <= most
            &&& f matches Function::Cast { unit: Some(unit), .. } ==> unit
                > 0
            // "`base`: 2, 8, 10, 16."
            &&& f matches Function::FormatNumber { base, width, separator, negative, .. }
                ==> number_well(base, width, separator, negative)
            &&& f matches Function::Log { base: Some(base) } ==> is_log_base(base)
        },
        Term::Scalar(_, _, params) => each_once(set_names(params)),
        _ => true,
    }
}

/// Whether a part is what its own rules ask.
pub open spec fn part_well(m: Module, of: Part) -> bool {
    match of {
        Part::Plan(p) => plan_well(m, p),
        Part::Step(s) => step_well(s),
        Part::Predicate(p) => predicate_well(m, p),
        Part::Term(x) => term_well(x),
    }
}

/// The box a part calls.
pub open spec fn call_of(of: Part) -> Option<Opaque> {
    match of {
        Part::Plan(Plan::Opaque { call, .. }) => Some(call),
        Part::Term(Term::Opaque(call)) => Some(call),
        _ => None,
    }
}

/// Whether a part can be judged with an answer alone: it is `{\"param\":
/// \"answer\"}`, a constant, a function or a predicate on them, and no row,
/// run, plan, box or open value.
pub open spec fn tells_of_the_answer(of: Part) -> bool {
    opens(of).len() == 0 && match of {
        Part::Term(Term::Param(name)) => name == "answer"@,
        Part::Term(x) => !(x is Field || x is Held || x is Scalar || x is Now || x is Start
            || x is End || x is Row || x is Columns || x is Opaque || x is Open),
        Part::Predicate(p) => !(p is Open),
        _ => false,
    }
}

/// Whether what always holds of a box's answer can be said of the answer
/// alone.
#[verifier::opaque]
pub open spec fn speaks_of_the_answer(holds: Predicate) -> bool {
    forall|way: Way| #[trigger]
        part_at(Part::Predicate(holds), way) matches Some(of) ==> tells_of_the_answer(of)
}

/// Whether a part meets its own rules, and the box in it, if there is one,
/// vouches for nothing but its answer.
pub open spec fn part_holds(m: Module, of: Part) -> bool {
    part_well(m, of) && (call_of(of) matches Some(call) ==> (call.holds matches Some(p)
        ==> speaks_of_the_answer(*p)))
}

/// The terms of a cap's order.
pub open spec fn cap_terms(cap: Option<Cap>) -> Parts {
    match cap {
        Some(cap) => match cap.order {
            Some(order) => order_terms(order),
            None => Seq::empty(),
        },
        None => Seq::empty(),
    }
}

/// The terms by which an alert is not raised again.
pub open spec fn dedup_terms(dedup: Option<Dedup>) -> Parts {
    match dedup {
        Some(Dedup::SameValues(of, _)) | Some(Dedup::Joins(_, _, of)) => some_terms(of),
        _ => Seq::empty(),
    }
}

/// Terms that may be left out.
pub open spec fn maybe_terms(of: Option<Seq<Term>>) -> Parts {
    match of {
        Some(of) => some_terms(of),
        None => Seq::empty(),
    }
}

/// The terms of a suppression's key.
pub open spec fn suppression_terms(of: Option<(Choice<int>, Keyed, bool)>) -> Parts {
    match of {
        Some((_, by, _)) => some_terms(by.terms),
        None => Seq::empty(),
    }
}

/// The terms that decide which alerts a rule raises, and with which rows.
pub open spec fn deciding(rule: Alert) -> Parts {
    some_terms(rule.group_by) + cap_terms(rule.cap) + dedup_terms(rule.dedup) + maybe_terms(
        rule.consumes,
    ) + suppression_terms(rule.suppression)
}

/// The parts of the alert level that are terms: those, and its payload's.
pub open spec fn alert_parts(rule: Alert) -> Parts {
    deciding(rule) + set_terms(rule.payload)
}

/// Those of the times a window is read again.
pub open spec fn each_rerun(of: Seq<Choice<int>>) -> Seq<Opens> {
    of.map_values(|c: Choice<int>| open_in(c))
}

/// Those of the zones of some calendars.
pub open spec fn each_zone(of: Seq<Calendar>) -> Seq<Opens> {
    of.map_values(|c: Calendar| open_in(c.zone))
}

/// Those of the times a rule runs at.
pub open spec fn timing_opens(of: Timing) -> Opens {
    match of {
        Timing::Every(every) => open_in(every),
        Timing::Times(times) => each_zone(times).flatten(),
        Timing::Stream => Seq::empty(),
    }
}

/// Those of a schedule.
pub open spec fn schedule_opens(s: Schedule) -> Opens {
    timing_opens(s.timing) + open_if(s.lookback) + open_in(s.delay) + open_in(s.snap) + open_in(
        s.edges,
    ) + each_rerun(s.reruns).flatten()
}

/// Those of a cap.
pub open spec fn cap_opens(cap: Option<Cap>) -> Opens {
    match cap {
        Some(cap) => open_in(cap.n) + open_if(cap.per) + open_in(cap.past) + maybe_order_opens(
            cap.order,
        ),
        None => Seq::empty(),
    }
}

/// Those of what is not raised again.
pub open spec fn dedup_opens(dedup: Option<Dedup>) -> Opens {
    match dedup {
        Some(Dedup::SameEvents(limit)) | Some(Dedup::SameValues(_, limit)) => open_if(limit),
        Some(Dedup::Joins(open_for, at_most, _)) => open_in(open_for) + open_if(at_most),
        None => Seq::empty(),
    }
}

/// Those of a suppression.
pub open spec fn suppression_opens(of: Option<(Choice<int>, Keyed, bool)>) -> Opens {
    match of {
        Some((length, by, _)) => open_in(length) + key_opens(by),
        None => Seq::empty(),
    }
}

/// Those of each guardrail.
pub open spec fn each_guardrail(of: Seq<(Choice<nat>, Choice<int>, Option<Text>)>) -> Seq<Opens> {
    of.map_values(|g: (Choice<nat>, Choice<int>, Option<Text>)| open_in(g.0) + open_in(g.1))
}

/// Its own open values.
pub open spec fn alert_opens(rule: Alert) -> Opens {
    schedule_opens(rule.schedule) + open_in(rule.trigger.1) + cap_opens(rule.cap) + dedup_opens(
        rule.dedup,
    ) + suppression_opens(rule.suppression) + each_guardrail(rule.guardrails).flatten()
}

/// Whether a part is somewhere in a module.
pub open spec fn holds_part(m: Module, of: Part) -> bool {
    ||| exists|place: At| #[trigger] at(m, place) == Some(of)
    ||| m.alert matches Some(rule) && exists|i: int, way: Way|
        0 <= i < alert_parts(rule).len() && #[trigger] part_at(alert_parts(rule)[i].0, way) == Some(
            of,
        )
}

/// Whether an open value is somewhere in a module.
pub open spec fn holds_open(m: Module, open: (Text, Option<nat>)) -> bool {
    ||| exists|of: Part| #[trigger] holds_part(m, of) && opens(of).contains(open)
    ||| m.alert matches Some(rule) && alert_opens(rule).contains(open)
    ||| exists|i: int| 0 <= i < m.bounds.len() && open_in((#[trigger] m.bounds[i]).1).contains(open)
}

/// "Plans MUST NOT refer to themselves, directly or not": each can be given a
/// height above those it refers to.
pub open spec fn no_plan_refers_to_itself(m: Module) -> bool {
    exists|height: Map<Text, nat>| #[trigger] is_height(m, height)
}

/// Such heights, below the number of plans.
pub open spec fn is_height(m: Module, height: Map<Text, nat>) -> bool {
    &&& forall|name: Text| #[trigger]
        m.plans.contains_key(name) ==> height[name] < m.plans.dom().len()
    &&& forall|place: At| #[trigger]
        at(m, place) matches Some(Part::Plan(Plan::Ref { plan })) ==> height[plan]
            < height[place.plan]
}

/// "`from` and `to` are times of day, `HH:MM` from `00:00` to `23:59`."
pub open spec fn is_time_of_day(s: Text) -> bool {
    &&& s.len() == 5
    &&& s[2] == ':'
    &&& two_digits(s[0], s[1]) matches Some(hour) && hour < 24
    &&& two_digits(s[3], s[4]) matches Some(minute) && minute < 60
}

/// Whether all hours start and end at one.
#[verifier::opaque]
pub open spec fn hours_well(of: Seq<Hours>) -> bool {
    forall|i: int|
        0 <= i < of.len() ==> is_time_of_day((#[trigger] of[i]).from) && is_time_of_day(of[i].to)
}

/// "`every`, `snap` […], the `per` of a `cap` or a `guardrail` […] are above
/// 0."
pub open spec fn lengths_well(rule: Alert) -> bool {
    &&& positive(rule.schedule.snap)
    &&& rule.schedule.timing matches Timing::Every(every) ==> positive(every)
    &&& rule.cap matches Some(cap) ==> (cap.per matches Some(per) ==> positive(per))
    &&& forall|i: int|
        0 <= i < rule.guardrails.len() ==> positive((#[trigger] rule.guardrails[i]).1)
}

/// The rules of the alert level. Of a `suppression`, "`missing_key` is required
/// where `by` has a term."
pub open spec fn alert_well(m: Module, rule: Alert) -> bool {
    &&& rule.unit is Group <==> rule.group_by.len() > 0
    &&& lengths_well(rule)
    &&& rule.suppression matches Some(of) ==> keyed_well(of.1)
    &&& !(rule.schedule.timing is Stream) ==> rule.schedule.lookback is Some
    &&& rule.active matches Some(hours) ==> hours_well(hours)
    &&& forall|i: int|
        0 <= i < rule.guardrails.len() ==> ((#[trigger] rule.guardrails[i]).2 matches Some(plan)
            ==> m.plans.contains_key(plan))
}

/// "Every rule of this spec for a module that is not in its types: what the
/// schema requires, and what `check` adds."
pub open spec fn well_formed(m: Module) -> bool {
    &&& m.plans.contains_key(entry())
    &&& m.once.subset_of(m.plans.dom())
    &&& no_plan_refers_to_itself(m)
    &&& names_are_given(m)
    &&& forall|of: Part| #[trigger]
        holds_part(m, of) ==> part_holds(
            m,
            of,
        )
    // "So their lists have the same length."
    &&& forall|a: (Text, Option<nat>), b: (Text, Option<nat>)| #[trigger]
        holds_open(m, a) && #[trigger] holds_open(m, b) && a.0 == b.0 ==> a.1 == b.1
    &&& forall|a: (Text, Option<nat>)| #[trigger]
        holds_open(m, a) ==> (a.1 matches Some(n) ==> n >= 2)
    &&& m.alert matches Some(rule) ==> alert_well(m, rule)
}

/// Whether what the vendor vouches for is true of an answer: "a predicate on
/// the answer, `{\"param\": \"answer\"}`, that is always true".
pub open spec fn vouched(w: World, holds: Predicate, v: Value) -> bool {
    let empty = Scope::empty(Site { run: RunId::Nth(0), way: Seq::empty() });
    pred(w, holds, empty.given(seq![("answer"@, v)])) == Ok::<Truth, Stop>(Truth::True)
}

/// The columns of a row that are there: "a column that is missing" is none.
pub open spec fn columns_there(r: Record) -> Record {
    r.filter(|c: (Text, Value)| !(c.1 is Missing))
}

/// The rows that a box reads of a table, each as often as it is there: a table
/// has no order.
pub open spec fn rows_read(of: Table) -> Multiset<Record> {
    of.map_values(|t: Tuple| columns_there(t.row)).to_multiset()
}

/// Whether two boxes are given the same rows to read, input by input.
pub open spec fn same_rows(a: Seq<Table>, b: Seq<Table>) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> rows_read(#[trigger] a[i]) == rows_read(b[i])
}

/// Whether two askings must be answered alike: "whether equal inputs give equal
/// answers", where "the inputs are the arguments, wherever the call stands and
/// whatever else the row holds; and with `reads` `group` or `table`, the rows it
/// reads too". Two calls of one name for which a profile vouches different
/// things are two boxes. A term or a predicate that reads a group or a table has
/// no inputs, so an asking does not hold those rows and nothing is said of two
/// of them. A box over rows and one in a term or a predicate, which has no inputs, are
/// never alike: the one answers rows or the columns of a row, the other a value.
pub open spec fn must_agree(a: Ask, b: Ask) -> bool {
    let alike = |x: Opaque, y: Opaque| x.name == y.name && x.holds == y.holds && x.reads == y.reads;
    &&& alike(a.call, b.call)
    &&& a.args == b.args
    &&& a.inputs.len() == 0 <==> b.inputs.len() == 0
    &&& (a.call.reads is Group || a.call.reads is Table) ==> a.inputs.len() > 0 && same_rows(
        a.inputs,
        b.inputs,
    )
    &&& (a.call.repeats is Always && b.call.repeats is Always) || (!(a.call.repeats is Never) && !(
    b.call.repeats is Never) && a.site.run == b.site.run)
}

/// Of a plan that reads a `table`, "whether equal inputs give equal answers",
/// and "a table has no order": the same rows in another order are equal inputs.
proof fn lemma_a_table_has_no_order(a: Ask, b: Ask)
    requires
        a.call == b.call && a.args == b.args && a.call.reads is Table && a.call.repeats is Always,
        0 < a.inputs.len() == b.inputs.len(),
        forall|i: int|
            0 <= i < a.inputs.len() ==> (#[trigger] a.inputs[i]).to_multiset()
                == b.inputs[i].to_multiset(),
    ensures
        must_agree(a, b),
{
    assert forall|i: int| 0 <= i < a.inputs.len() implies rows_read(#[trigger] a.inputs[i])
        == rows_read(b.inputs[i]) by {
        lemma_mapped_alike(a.inputs[i], b.inputs[i], |t: Tuple| columns_there(t.row));
    }
}

/// With other numbers of rows nothing is said.
proof fn lemma_other_rows_say_nothing(a: Ask, b: Ask, i: int)
    requires
        a.call.reads is Table,
        0 <= i < a.inputs.len() == b.inputs.len(),
        a.inputs[i].len() != b.inputs[i].len(),
    ensures
        !must_agree(a, b),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    assert(rows_read(a.inputs[i]).len() == a.inputs[i].len());
    assert(rows_read(b.inputs[i]).len() == b.inputs[i].len());
}

/// The same items in another order stay the same when each is made another.
proof fn lemma_mapped_alike<A, B>(x: Seq<A>, y: Seq<A>, f: spec_fn(A) -> B)
    requires
        x.to_multiset() == y.to_multiset(),
    ensures
        x.map_values(f).to_multiset() == y.map_values(f).to_multiset(),
    decreases x.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    x.to_multiset_ensures();
    y.to_multiset_ensures();
    if x.len() == 0 {
        assert(x.map_values(f) =~= y.map_values(f));
    } else {
        let (n, last) = (x.len() - 1, x.last());
        assert(x[n] == last);
        assert(x.to_multiset().count(last) > 0);
        assert(y.contains(last));
        let j = y.index_of(last);
        lemma_mapped_alike(x.remove(n), y.remove(j), f);
        assert(x.map_values(f).remove(n) =~= x.remove(n).map_values(f));
        assert(y.map_values(f).remove(j) =~= y.remove(j).map_values(f));
        x.map_values(f).to_multiset_ensures();
        y.map_values(f).to_multiset_ensures();
        let (a, b) = (x.map_values(f), y.map_values(f));
        assert(a[n] == f(last) && b[j] == f(last));
        assert(a.to_multiset().count(f(last)) > 0 && b.to_multiset().count(f(last)) > 0);
        assert(a.to_multiset() =~= a.remove(n).to_multiset().insert(f(last)));
        assert(b.to_multiset() =~= b.remove(j).to_multiset().insert(f(last)));
    }
}

/// An environment that knows nothing.
pub open spec fn blank() -> Env {
    Env {
        references: |name: Text| Seq::empty(),
        opened: |id: Text| Pick { nth: 0, value: Value::Missing },
        orders: |id: Text, row: Record| Value::Missing,
        boxes: |a: Ask| Reply::Gives(Value::Missing),
        order: |at: Site, many: nat| Seq::new(many, |i: int| i),
        came: Seq::empty(),
        estimates: |at: Site, exact: Value| exact,
    }
}

/// Where what is vouched for is judged: outside every run, in an environment
/// that knows nothing, for it "reads the answer, constants and functions of
/// them, and no row, run, plan, box or open value".
pub open spec fn nowhere(m: Module) -> World {
    World {
        module: m,
        env: blank(),
        run: Run {
            id: RunId::Nth(0),
            now: 0,
            start: None,
            end: None,
            edges: Edges::RightOpen,
            events: Seq::empty(),
            started_by: None,
        },
        left: 0,
    }
}

/// Whether a value may be an answer of a box: what the vendor vouches for is
/// true of it. One that vouches for something no value meets "says nothing".
pub open spec fn may_answer(m: Module, holds: Option<Box<Predicate>>, v: Value) -> bool {
    match holds {
        None => true,
        Some(p) => vouched(nowhere(m), *p, v) || forall|other: Value|
            !#[trigger] vouched(nowhere(m), *p, other),
    }
}

/// "The answers `e` gives are within each box's signature. An open value
/// always takes a candidate, and an engine pick is always one order of the
/// rows that are tied, whatever `e` holds" ([`taken`], [`picked`]).
pub open spec fn admits(m: Module, e: Env) -> bool {
    &&& forall|a: Ask, b: Ask|
        #![trigger (e.boxes)(a), (e.boxes)(b)]
        must_agree(a, b) ==> (e.boxes)(a) == (e.boxes)(b)
    &&& forall|a: Ask| #[trigger]
        (e.boxes)(a) matches Reply::Gives(v) ==> may_answer(m, a.call.holds, v)
}

/// An answer that is allowed.
pub open spec fn an_answer(m: Module, holds: Option<Box<Predicate>>) -> Value {
    choose|v: Value| may_answer(m, holds, v)
}

/// "`admits` MUST be proved to hold for some `Env`, for every well-formed
/// module": without it, what holds "for every admitted environment" could be
/// true of nothing.
pub proof fn lemma_some_environment_is_admitted(m: Module)
    ensures
        exists|e: Env| admits(m, e),
{
    let e = Env { boxes: |a: Ask| Reply::Gives(an_answer(m, a.call.holds)), ..blank() };
    assert forall|holds: Option<Box<Predicate>>|
        may_answer(m, holds, #[trigger] an_answer(m, holds)) by {
        match holds {
            None => {
                assert(may_answer(m, holds, Value::Missing));
            },
            Some(p) => {
                if exists|v: Value| #[trigger] vouched(nowhere(m), *p, v) {
                    let v = choose|v: Value| #[trigger] vouched(nowhere(m), *p, v);
                    assert(may_answer(m, holds, v));
                } else {
                    assert(may_answer(m, holds, Value::Missing));
                }
            },
        }
    }
    assert(admits(m, e));
}

/// "What an environment file leaves out is a `PartialEnv`."
pub ghost struct PartialEnv {
    /// The rows of the reference tables it holds.
    pub references: Map<Text, Seq<Record>>,
    /// Its answers for open values.
    pub opened: Map<Text, Pick>,
    /// What a box answers for arguments, where it says.
    pub boxes: spec_fn(Text, Seq<Value>) -> Option<Value>,
    /// The orders it picks, where it says.
    pub order: Option<spec_fn(Site, nat) -> Seq<int>>,
    /// The events in the order those start from.
    pub came: Seq<Text>,
    /// Whether estimates are taken for the exact values.
    pub estimates_are_exact: bool,
}

/// An environment file for a trace: whom the engine picks goes "by the order of
/// the trace".
pub open spec fn over(given: PartialEnv, t: Trace) -> PartialEnv {
    PartialEnv { came: t.events.map_values(|v: Event| v.id), ..given }
}

/// "`e` gives every answer that `given`, an environment file, gives."
pub open spec fn extends(e: Env, given: PartialEnv) -> bool {
    &&& forall|name: Text| #[trigger]
        given.references.contains_key(name) ==> (e.references)(name) == given.references[name]
    &&& forall|id: Text| #[trigger]
        given.opened.contains_key(id) ==> (e.opened)(id) == given.opened[id]
    &&& forall|a: Ask|
        (given.boxes)(a.call.name, a.args) matches Some(v) ==> #[trigger] (e.boxes)(a)
            == Reply::Gives(v)
    &&& given.order matches Some(order) ==> e.order == order && e.came == given.came
    &&& given.estimates_are_exact ==> forall|site: Site, v: Value| #[trigger]
        (e.estimates)(site, v) == v
}

} // verus!
