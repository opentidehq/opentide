//! Which stages keep the order that one before them gave the events, and which read it.
//!
//! `sort()`, `table()`, `top()`, `head()` and `tail()` give their rows in an order, and
//! `accumulate()`, `neighbor()`, `partition()` and the sliding windows read the order that the
//! events stand in. A module may forget an order that no later stage reads, so each stage has
//! two flags: whether the events before it may stand in another order than its stages gave
//! them, and whether those behind it may. `head()` and `tail()` read the time of an event and
//! not its place (functions-head, functions-tail), so they need no order.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, Assignment, Call, Called, Kind, Stage as Written, Step};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{DEPTH, args_of, room};
#[cfg(verus_keep_ghost)]
use super::super::rows;
#[cfg(verus_keep_ghost)]
use super::aggregates::{alone, top_read};
#[cfg(verus_keep_ghost)]
use super::branches::piped;
#[cfg(verus_keep_ghost)]
use super::calls::{Kinds, bound_as, family, is_box, with_output};
#[cfg(verus_keep_ghost)]
use super::columns::assign_stage;
#[cfg(verus_keep_ghost)]
use super::orders::{
    ended, ends_asked, in_any_order, sort_asked, sorted_by, table_asked, tabled_by,
};
#[cfg(verus_keep_ghost)]
use super::saved::saved_search;

verus! {

/// Whether the rows that a stage gives stand in the order that the pages say of this call.
pub open spec fn in_its_order(call: Call, stage: Stage) -> bool {
    let name = call.name@;
    if name == "sort"@ {
        exists|by: Seq<rows::By>, limit: nat|
            #![trigger sorted_by(by, limit)]
            sort_asked(call, by, limit) && stage == in_any_order(false, sorted_by(by, limit))
    } else if name == "table"@ {
        exists|fields: Seq<Text>, by: Seq<rows::By>, limit: nat|
            #![trigger tabled_by(fields, by, limit)]
            table_asked(call, fields, by, limit) && stage == in_any_order(
                false,
                tabled_by(fields, by, limit),
            )
    } else if name == "top"@ {
        top_read(args_of(call), call.stray) matches Some(reading) && stage == in_any_order(
            false,
            alone(reading),
        )
    } else {
        exists|limit: nat|
            #![trigger ends_asked(call, limit)]
            ends_asked(call, limit) && stage == in_any_order(false, ended(name == "tail"@, limit))
    }
}

/// Whether a function that gives an order gives it, where `is` is not said.
pub open spec fn gives_order(call: Call, stage: Stage, is: bool) -> bool {
    is || is_box(stage) || in_its_order(call, stage)
}

/// Whether a function that reads the order of the events has it: it is a box where `was` is
/// said. `session()` is by the time of the events (functions-session).
pub open spec fn passes_order(call: Call, stage: Stage, was: bool) -> bool {
    call.name@ == "session"@ || !was || is_box(stage)
}

/// What a call makes of an order.
pub open spec fn call_keeps_order(call: Call, stage: Stage, was: bool, is: bool) -> bool {
    match family(call.name@, false) {
        Kinds::Sort => gives_order(call, stage, is),
        Kinds::Aggregate => call.name@ == "top"@ ==> gives_order(call, stage, is),
        Kinds::Sequence => passes_order(call, stage, was),
        _ => true,
    }
}

/// The same of a call that may have a field to work on, `field =~ f()`.
pub open spec fn called_keeps_order(
    query: Text,
    call: Call,
    field: Option<Arg>,
    stage: Stage,
    was: bool,
    is: bool,
) -> bool {
    exists|bound: Call| #[trigger]
        bound_as(query, call, field, bound) && call_keeps_order(bound, stage, was, is)
}

/// What `field := f()` makes of an order: nothing where `f` gives a value, and else what
/// the call does that it is rewritten to.
pub open spec fn assigned_keeps_order(
    a: Assignment,
    depth: nat,
    stage: Stage,
    was: bool,
    is: bool,
) -> bool {
    a.value.is matches Kind::Call(call) ==> is_box(stage) || assign_stage(a, depth) == Some(stage)
        || exists|bound: Call| #[trigger]
        with_output(call, *a.field, bound) && call_keeps_order(bound, stage, was, is)
}

/// Whether a stage gives rows of its own, or its rows an order of its own: whichever one
/// before it gave is none of them.
/// The stages of a saved search say it for themselves ([`saved_keeps_order`]).
pub open spec fn gives_own(step: Step) -> bool {
    match step.is {
        Written::Stats(_) => true,
        Written::Saved => true,
        Written::Call(call) => match family(call.name@, false) {
            Kinds::Sort => true,
            Kinds::Aggregate => call.name@ != "appendAggregation"@,
            _ => false,
        },
        _ => false,
    }
}

/// What a proof shows of the stages that it found, so that the choice of them is a trigger that
/// the definitions here, which call each other, do not rewrite.
pub open spec fn stages_tried(stages: Seq<Stage>) -> bool {
    true
}

/// The same of whether an order is forgotten between two stages.
pub open spec fn lost_tried(between: bool) -> bool {
    true
}

/// What a saved search makes of an order: what its stages do, one after another.
pub open spec fn saved_keeps_order(
    query: Text,
    depth: nat,
    at: ByteSpan,
    stage: Stage,
    was: bool,
    is: bool,
) -> bool
    decreases room(depth), 0nat,
{
    (is_box(stage) && (was ==> is)) || (depth < DEPTH && match saved_search(query, at) {
        Some((text, body)) => exists|said: Seq<Stage>| #[trigger]
            stages_tried(said) && chain_keeps_order(text, depth + 1, body.steps@, said, was, is)
                && stage == piped(said),
        None => false,
    })
}

/// What a stage makes of an order. One that was forgotten stays so, but behind a stage that
/// gives rows of its own.
pub open spec fn step_keeps_order(
    query: Text,
    depth: nat,
    step: Step,
    stage: Stage,
    was: bool,
    is: bool,
) -> bool
    decreases room(depth), 1nat,
{
    &&& was ==> is || gives_own(step)
    &&& match step.is {
        Written::Call(call) => call_keeps_order(call, stage, was, is),
        Written::Into(field, Called::Plain(call)) => called_keeps_order(
            query,
            call,
            Some(field),
            stage,
            was,
            is,
        ),
        Written::Assign(a) => assigned_keeps_order(a, depth, stage, was, is),
        Written::Saved => saved_keeps_order(query, depth, step.at, stage, was, is),
        _ => true,
    }
}

/// The same of some stages, one after another.
pub open spec fn chain_keeps_order(
    query: Text,
    depth: nat,
    steps: Seq<Step>,
    stages: Seq<Stage>,
    was: bool,
    is: bool,
) -> bool
    decreases room(depth), 2 + steps.len(),
{
    if steps.len() == 0 {
        stages.len() == 0 && was == is
    } else {
        stages.len() == steps.len() && exists|between: bool| #[trigger]
            lost_tried(between) && chain_keeps_order(
                query,
                depth,
                steps.drop_last(),
                stages.drop_last(),
                was,
                between,
            ) && step_keeps_order(query, depth, steps.last(), stages.last(), between, is)
    }
}

/// The other functions that a stage here proves are not `top()`.
pub(in crate::cql) proof fn lemma_not_top(name: Text)
    ensures
        name == "count"@ ==> name != "top"@,
        name == "stats"@ ==> name != "top"@,
        name == "sum"@ ==> name != "top"@,
        name == "avg"@ ==> name != "top"@,
        name == "min"@ ==> name != "top"@,
        name == "max"@ ==> name != "top"@,
        name == "selectLast"@ ==> name != "top"@,
        name == "selectFromMax"@ ==> name != "top"@,
        name == "selectFromMin"@ ==> name != "top"@,
        name == "collect"@ ==> name != "top"@,
        name == "groupBy"@ ==> name != "top"@,
{
    reveal_strlit("top");
    reveal_strlit("count");
    reveal_strlit("stats");
    reveal_strlit("sum");
    reveal_strlit("avg");
    reveal_strlit("min");
    reveal_strlit("max");
    reveal_strlit("selectLast");
    reveal_strlit("selectFromMax");
    reveal_strlit("selectFromMin");
    reveal_strlit("collect");
    reveal_strlit("groupBy");
    assert("top"@[0] == 't' && "sum"@[0] == 's' && "avg"@[0] == 'a');
    assert("min"@[0] == 'm' && "max"@[0] == 'm');
    assert("top"@.len() == 3 && "count"@.len() == 5 && "stats"@.len() == 5);
}

} // verus!
