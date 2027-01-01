//! `case { }` and `match { }` as stages, from LogScale's page on conditional evaluation
//! (<https://library.humio.com/crowdstrike-query-language/syntax-conditional.html>).
//!
//! "The clauses are evaluated from top to bottom, one at a time, until a clause
//! matches. This evaluation happens independently for each event. ... A clause
//! matches if its pipeline returns events. ... If no clause matches, the event is
//! dropped." A `match` "will apply each clause from top to bottom until one returns a
//! value (matches the input)", and the grammar has it evaluate "the first Pipeline
//! whose MatchGuard matches the current event", which leaves open whether a branch
//! whose pipeline gives nothing drops the event or leaves it to the next; its guards
//! are the field filters and the regular
//! expression filters of the field, `*` and `true` "match everything", and a function
//! "which test[s] a single field (and do[es] not transform the event)" is given the
//! field as its `field`.
//!
//! Each branch starts from the event as it came to the statement: what an earlier
//! branch wrote is not seen by a later one (the case "a row that every later filter
//! refuses is dropped" holds the page to it).
//!
//! Where no page says: a branch whose stages do not each take one event at a time (an
//! aggregate, a sort, a sequence, `correlate()`, `createEvents()`, a saved search, a
//! join of all events) is not read here, so the statement is a box. A guard that is a
//! regular expression which may name a group, or a function that adds fields, would
//! transform the event, which the page rules out: such a `match` is a box too.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, Call, Called, Guard, Kind, Matched, Pipeline, Sign, Step};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::{May, Stage, all_alike, asked};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{
    self, Asked, DEPTH, Layout, args_of, argument, name_length, parameter_text, regex_filter, room,
    text_filter,
};
#[cfg(verus_keep_ghost)]
use super::super::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::calls::{Kinds, binds_field, call_captures, family};
#[cfg(verus_keep_ghost)]
use super::chain::{one_after_another, reads_chain, step_means};
#[cfg(verus_keep_ghost)]
use super::columns::name_in;
#[cfg(verus_keep_ghost)]
use super::filters::{Test, genuine, row_of};

verus! {

// ---- A pipeline inside a statement
/// Some stages, one after another, each taking what may be behind the ones before it
/// ([`behind`], which does not tell events apart that hold the same in every field), from
/// the events given; none leaves the events as they are.
pub open spec fn piped(stages: Seq<Stage>) -> Stage {
    |g: Ground, before: Events, after: Events|
        one_after_another(starts(g, before), stages)(g, after)
}

/// What may be: these events, in this run, or events alike field by field.
///
/// A pipeline's first stage takes the events it is given as each later stage takes what
/// is behind the ones before it ([`behind`]): by their fields alone. Rows that differ in
/// no field are one event, which no stage of the language tells apart, so the first stage
/// may read any row of it. Pinning it to the very row would hold a lowering to the columns
/// of a module's own, which the language does not have: the value of a box, which is given
/// every column, would differ between two rows of one event.
pub open spec fn starts(g: Ground, events: Events) -> May {
    |h: Ground, e: Events| h == g && all_alike(events, e)
}

/// Whether a stage is what the stages of a pipeline make of the events, each stage
/// read one level deeper than the statement around them, from the columns before it.
pub open spec fn pipeline_reads(
    query: Text,
    depth: nat,
    before: Layout,
    pipeline: Pipeline,
    stage: Stage,
) -> bool
    decreases room(depth), 1nat, 0nat, 0nat,
{
    depth < DEPTH && exists|stages: Seq<Stage>, end: Layout| #[trigger]
        chain_tried(stages, end) && reads_chain(
            step_means(query, depth + 1),
            before,
            pipeline.steps@,
            stages,
            end,
        ) && stage == piped(stages)
}

/// What a proof shows of the stages it found for a pipeline, so that the choice of them is a
/// trigger that the group of definitions around [`pipeline_reads`] does not rewrite (the same
/// device as the one of `fuel_tried`, where a recursive definition is under an `exists`).
pub open spec fn chain_tried(stages: Seq<Stage>, end: Layout) -> bool {
    true
}

/// Whether a function takes one event at a time, so that what it makes of the events
/// is what it makes of each of them, one after another. The aggregates, the sorts,
/// the sequences, `correlate()` and `createEvents()` ("an aggregator function",
/// functions-createevents) read all events, as do `readFile()`, `defineTable()`,
/// `selfJoin()` and `selfJoinFilter()`.
pub open spec fn streams(call: Call) -> bool {
    let name = call.name@;
    match family(name, argument(args_of(call), "index"@) is Some) {
        Kinds::Aggregate
        | Kinds::Sequence
        | Kinds::Sort
        | Kinds::Correlate
        | Kinds::CreateEvents => false,
        Kinds::Join => name == "join"@ || name == "match"@ || name == "matchAsArray"@,
        _ => true,
    }
}

/// Whether a stage takes one event at a time. A statement inside a branch does, by
/// the page: "this evaluation happens independently for each event". A saved search
/// may hold any stage.
pub open spec fn per_event(step: Step) -> bool {
    match step.is {
        opentide_cql::reading::Stage::Filter(_) => true,
        opentide_cql::reading::Stage::Call(call) => streams(call),
        opentide_cql::reading::Stage::Not(call) => streams(call),
        opentide_cql::reading::Stage::Into(_, Called::Plain(call)) => streams(call),
        opentide_cql::reading::Stage::Into(_, Called::Not(_, call)) => streams(call),
        opentide_cql::reading::Stage::Assign(a) => match a.value.is {
            Kind::Call(call) => streams(call),
            _ => true,
        },
        opentide_cql::reading::Stage::Case(_) => true,
        opentide_cql::reading::Stage::Match(..) => true,
        _ => false,
    }
}

/// Whether every stage of a pipeline takes one event at a time.
pub open spec fn all_per_event(pipeline: Pipeline) -> bool {
    forall|i: int| 0 <= i < pipeline.steps@.len() ==> per_event(#[trigger] pipeline.steps@[i])
}

// ---- One event through the branches
/// Whether a branch may give nothing for an event alone.
pub open spec fn gives_none(g: Ground, branch: Stage, e: Event) -> bool {
    branch(g, seq![e], Seq::<Event>::empty())
}

/// Whether an earlier branch leaves an event to the later ones: its guard is not
/// met, or, where branches `fall` through, it gives none.
pub open spec fn passes_by(
    g: Ground,
    guard: spec_fn(Ground, Event) -> bool,
    branch: Stage,
    falls: bool,
    e: Event,
) -> bool {
    !guard(g, e) || (falls && gives_none(g, branch, e))
}

/// Whether an event may take branch `k`, which gives `out` for it: the event meets
/// its guard, it gives events, and each branch before it left the event to it.
pub open spec fn takes_branch(
    g: Ground,
    guards: Seq<spec_fn(Ground, Event) -> bool>,
    branches: Seq<Stage>,
    falls: bool,
    e: Event,
    k: int,
    out: Events,
) -> bool {
    &&& 0 <= k < branches.len()
    &&& guards[k](g, e)
    &&& out.len() > 0
    &&& branches[k](g, seq![e], out)
    &&& forall|j: int| 0 <= j < k ==> passes_by(g, guards[j], #[trigger] branches[j], falls, e)
}

/// What the branches may give for one event: those of the first branch that takes
/// it, or none where every branch leaves it. A branch that takes it and gives none
/// drops it.
pub open spec fn through(
    g: Ground,
    guards: Seq<spec_fn(Ground, Event) -> bool>,
    branches: Seq<Stage>,
    falls: bool,
    e: Event,
    out: Events,
) -> bool {
    ||| exists|k: int| #[trigger] takes_branch(g, guards, branches, falls, e, k, out)
    ||| {
        &&& out.len() == 0
        &&& forall|j: int|
            0 <= j < branches.len() ==> passes_by(g, guards[j], #[trigger] branches[j], falls, e)
    }
}

/// Branches over events, each event on its own and in its turn: what each gives,
/// one after another in the order of the events.
pub open spec fn branched(
    query: Text,
    before: Layout,
    guards: Seq<spec_fn(Ground, Event) -> bool>,
    branches: Seq<Stage>,
    falls: bool,
) -> Stage {
    |g: Ground, events: Events, after: Events|
        {
            &&& forall|i: int|
                0 <= i < events.len() ==> genuine(g, query, before, #[trigger] events[i])
            &&& exists|outs: Seq<Events>|
                {
                    &&& outs.len() == events.len()
                    &&& after == outs.flatten()
                    &&& forall|i: int|
                        0 <= i < events.len() ==> through(
                            g,
                            guards,
                            branches,
                            falls,
                            events[i],
                            #[trigger] outs[i],
                        )
                }
        }
}

/// A guard that every event meets.
pub open spec fn always() -> spec_fn(Ground, Event) -> bool {
    |g: Ground, e: Event| true
}

// ---- case
/// `case { … ; … }`: each event goes through the first branch whose pipeline gives
/// events for it, and is dropped where none does.
pub open spec fn case_means(
    query: Text,
    before: Layout,
    branches: Seq<Pipeline>,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool
    decreases room(depth), 2nat, 0nat, 0nat,
{
    depth < DEPTH && (forall|k: int|
        0 <= k < branches.len() ==> all_per_event(#[trigger] branches[k])) && exists|
        read: Seq<Stage>,
    |
        {
            &&& read.len() == branches.len()
            &&& forall|k: int|
                0 <= k < branches.len() ==> pipeline_reads(
                    query,
                    depth,
                    before,
                    branches[k],
                    #[trigger] read[k],
                )
            &&& stage == branched(
                query,
                before,
                Seq::new(read.len(), |k: int| always()),
                read,
                true,
            )
        }
}

// ---- match
/// Whether a regular expression may name a group: some `(` is followed by `?<name>`.
/// A `\(` counts too, so that this says so of more patterns than name one.
pub open spec fn may_name_a_group(p: Text) -> bool {
    exists|i: int| 0 <= i < p.len() && p[i] == '(' && name_length(#[trigger] p.skip(i + 1)) is Some
}

/// What a guard asks of the field `name`, as what is asked of a row; none where the
/// page leaves it open. A pattern is "the filters listed in Field Filters": a text
/// with `*` for anything, `"*"` and `**` for a field that is there. A regular
/// expression is the field's regular expression filter. A parameter stands for its
/// text there, as in `field = ?name`. A function is given the field as its `field`
/// ("match if in(field=field, values=[1, 2, 3]) does").
pub open spec fn guard_test(
    query: Text,
    name: Text,
    field: Arg,
    guard: Guard,
    at: ByteSpan,
    depth: nat,
) -> Option<Test> {
    match guard {
        Guard::Rest => Some(|q: Asked| true),
        Guard::Pattern(p) => Some(|q: Asked| text_filter(q, name, Sign::Eq, p@)),
        Guard::Regex(r) => if may_name_a_group(r.pattern@) {
            None
        } else {
            Some(|q: Asked| regex_filter(q, name, Sign::Eq, r, at))
        },
        Guard::Parameter(p) => Some(
            |q: Asked| text_filter(q, name, Sign::Eq, parameter_text(q, p)),
        ),
        Guard::Call(Called::Plain(call)) => called_test(query, call, false, field, depth),
        Guard::Call(Called::Not(_, call)) => called_test(query, call, true, field, depth),
        _ => None,
    }
}

/// The call that a guard is, given the field; a box of the function where it is none
/// of the filters said here. None where it adds fields.
pub open spec fn called_test(
    query: Text,
    call: Call,
    negated: bool,
    field: Arg,
    depth: nat,
) -> Option<Test> {
    let bound = choose|bound: Call| binds_field(query, call, field, bound);
    if (exists|bound: Call| binds_field(query, call, field, bound)) && call_captures(
        query,
        bound,
        depth,
    ).len() == 0 {
        Some(
            |q: Asked|
                meaning::filtered(
                    q,
                    bound.name@,
                    args_of(bound),
                    bound.stray,
                    negated || bound.negated,
                    bound.at,
                    depth,
                ),
        )
    } else {
        None
    }
}

/// A test as a guard of events: what it says of the row that the event is.
pub open spec fn guarding(query: Text, before: Layout, test: Test) -> spec_fn(
    Ground,
    Event,
) -> bool {
    |g: Ground, e: Event| test(asked(g, query, before, row_of(e)))
}

/// The guards of the branches of `field match { … }`, as guards of events.
pub open spec fn match_guards(
    query: Text,
    before: Layout,
    field: Arg,
    branches: Seq<Matched>,
    depth: nat,
) -> Seq<spec_fn(Ground, Event) -> bool> {
    Seq::new(
        branches.len(),
        |k: int|
            guarding(
                query,
                before,
                guard_test(
                    query,
                    name_in(field)->0,
                    field,
                    branches[k].guard,
                    branches[k].at,
                    depth,
                )->0,
            ),
    )
}

/// `field match { guard => … ; … }`: each event goes through the first branch whose
/// guard its field meets, and is dropped where none does. Whether a branch whose guard
/// is met and whose pipeline gives nothing leaves the event to the next is open
/// (`falls`): syntax-conditional says LogScale "will apply each clause from top to
/// bottom until one returns a value (matches the input)", and the grammar
/// (syntax-grammar-guide-subset) that "Match evaluates the first Pipeline whose
/// MatchGuard matches the current event. Match is not a shorthand for Case."
pub open spec fn match_means(
    query: Text,
    before: Layout,
    field: Arg,
    branches: Seq<Matched>,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool
    decreases room(depth), 2nat, 0nat, 0nat,
{
    &&& depth < DEPTH
    &&& name_in(field) is Some
    &&& forall|k: int|
        0 <= k < branches.len() ==> {
            &&& all_per_event((#[trigger] branches[k]).body)
            &&& guard_test(
                query,
                name_in(field)->0,
                field,
                branches[k].guard,
                branches[k].at,
                depth,
            ) is Some
        }
    &&& exists|read: Seq<Stage>|
        {
            &&& read.len() == branches.len()
            &&& forall|k: int|
                0 <= k < branches.len() ==> pipeline_reads(
                    query,
                    depth,
                    before,
                    branches[k].body,
                    #[trigger] read[k],
                )
            &&& exists|falls: bool|
                stage == #[trigger] branched(
                    query,
                    before,
                    match_guards(query, before, field, branches, depth),
                    read,
                    falls,
                )
        }
}

} // verus!
