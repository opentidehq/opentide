//! What a search reads, and its stages one after another.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Filter, Step};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, Tuple, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::time_or_missing;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Clock;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::{May, Stage, all_alike, arranged, behind, event_of};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::captures::named_groups;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Layout, room};
#[cfg(verus_keep_ghost)]
use super::super::Events;
#[cfg(verus_keep_ghost)]
use super::boxes::all_box;
#[cfg(verus_keep_ghost)]
use super::branches::{case_means, match_means};
#[cfg(verus_keep_ghost)]
use super::calls::{
    assign_means, call_means, captured, is_box, negated_means, shorthand_means, stats_means,
    writable,
};
#[cfg(verus_keep_ghost)]
use super::filters::filtered;
#[cfg(verus_keep_ghost)]
use super::saved::saved_means;

verus! {

/// Whether an event is one a search reads: of its source, and its time in the window
/// of the run.
pub open spec fn searched_event(g: Ground) -> spec_fn(opentide_semantics::env::Event) -> bool {
    |v: opentide_semantics::env::Event|
        {
            &&& nodes::named(seq!["events"@], v.source)
            &&& g.run.start matches Some(t) ==> t < v.time || (t == v.time
                && opentide_semantics::keys::first_in(g.run.edges))
            &&& g.run.end matches Some(t) ==> v.time < t || (t == v.time
                && opentide_semantics::keys::last_in(g.run.edges))
        }
}

/// The events of the source in the window of the run.
pub open spec fn searched_events(g: Ground) -> Seq<opentide_semantics::env::Event> {
    g.run.events.filter(searched_event(g))
}

/// Their rows.
pub open spec fn searched_rows(g: Ground) -> Table {
    searched_events(g).map_values(
        |v: opentide_semantics::env::Event|
            Tuple { row: nodes::event_row(v), behind: Set::empty().insert(v.id) },
    )
}

/// What a search reads: the events of the source in the window, in any order.
pub open spec fn searched(query: Text, cols: Layout) -> May {
    |g: Ground, after: Events|
        exists|order: Seq<int>| #[trigger]
            is_order(order, searched_rows(g).len()) && all_alike(
                arranged(
                    searched_rows(g).map_values(|t: Tuple| event_of(g, query, cols, t.row)),
                    order,
                ),
                after,
            )
}

// ---- One stage after another
/// What a stage means: the columns before it, the stage as the query writes it, what
/// it may make of the events, and the columns behind it.
pub type Means = spec_fn(Layout, Step, Stage, Layout) -> bool;

/// Whether a meaning holds of a stage.
pub open spec fn means_at(
    means: Means,
    before: Layout,
    step: Step,
    stage: Stage,
    after: Layout,
) -> bool {
    means(before, step, stage, after)
}

/// What the stages of the queries of a text mean, read `depth` filters, expressions and
/// branches deep.
pub open spec fn step_means(query: Text, depth: nat) -> Means
    decreases room(depth), 9nat, 0nat, 0nat,
{
    |before: Layout, step: Step, stage: Stage, after: Layout|
        step_says(query, depth, before, step, stage, after)
}

/// What one stage means, by its kind. A stage that is a box leaves open what the box
/// does ([`left_open`](super::boxes::left_open)).
pub open spec fn step_says(
    query: Text,
    depth: nat,
    before: Layout,
    step: Step,
    stage: Stage,
    after: Layout,
) -> bool
    decreases room(depth), 8nat, 0nat, 0nat,
{
    match step.is {
        opentide_cql::reading::Stage::Filter(f) => filter_means(query, before, f, depth, stage),
        opentide_cql::reading::Stage::Call(call) => call_means(
            query,
            before,
            call,
            None,
            depth,
            stage,
            after,
        ),
        opentide_cql::reading::Stage::Not(call) => negated_means(
            query,
            before,
            call,
            None,
            depth,
            stage,
            after,
        ),
        opentide_cql::reading::Stage::Into(field, called) => shorthand_means(
            query,
            before,
            field,
            called,
            depth,
            stage,
            after,
        ),
        opentide_cql::reading::Stage::Stats(functions) => stats_means(
            query,
            before,
            functions@,
            depth,
            stage,
            after,
        ) || is_box(stage),
        opentide_cql::reading::Stage::Case(branches) => case_means(
            query,
            before,
            branches@,
            depth,
            stage,
            after,
        ) || is_box(stage),
        opentide_cql::reading::Stage::Match(field, branches) => match_means(
            query,
            before,
            field,
            branches@,
            depth,
            stage,
            after,
        ) || is_box(stage),
        opentide_cql::reading::Stage::Assign(a) => assign_means(
            query,
            before,
            a,
            depth,
            stage,
            after,
        ),
        opentide_cql::reading::Stage::Saved => saved_means(
            query,
            before,
            step.at,
            depth,
            stage,
            after,
        ) || is_box(stage),
        // `field <=> other` belongs to `correlate()`; elsewhere it is nothing this reads.
        opentide_cql::reading::Stage::Link(..) => stage == all_box("link"@),
        opentide_cql::reading::Stage::Deep | opentide_cql::reading::Stage::Broken => stage
            == all_box("stage"@),
    }
}

/// A stage that is a filter: the events its condition holds of, with the fields of its
/// named groups. Where a group names a part of an array, it is a box.
pub open spec fn filter_means(
    query: Text,
    before: Layout,
    filter: Filter,
    depth: nat,
    stage: Stage,
) -> bool {
    let of = named_groups(filter, depth);
    if forall|i: int| 0 <= i < of.len() ==> writable(before, (#[trigger] of[i]).0) {
        stage == captured(filtered(query, before, filter, depth), query, before, of)
    } else {
        stage == all_box("filter"@)
    }
}

/// Whether two layouts differ at most in where the event is kept for free text.
pub open spec fn same_columns(a: Layout, b: Layout) -> bool {
    a == Layout { event: a.event, ..b }
}

/// What may be behind some stages, one after another.
pub open spec fn one_after_another(may: May, stages: Seq<Stage>) -> May
    decreases stages.len(),
{
    if stages.len() == 0 {
        may
    } else {
        behind(one_after_another(may, stages.drop_last()), stages.last())
    }
}

/// Whether these are what the stages of a pipeline may mean, each read with the columns
/// that the ones before it leave.
pub open spec fn reads_chain(
    means: Means,
    start: Layout,
    steps: Seq<Step>,
    stages: Seq<Stage>,
    end: Layout,
) -> bool
    decreases steps.len(),
{
    if steps.len() == 0 {
        stages.len() == 0 && same_columns(end, start)
    } else {
        stages.len() == steps.len() && exists|before: Layout, after: Layout| #[trigger]
            means_at(means, before, steps.last(), stages.last(), after) && reads_chain(
                means,
                start,
                steps.drop_last(),
                stages.drop_last(),
                before,
            ) && same_columns(end, after)
    }
}

} // verus!
