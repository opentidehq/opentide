//! What the joins, the tables, `correlate()` and the functions that read the rows in
//! their order read of their arguments, from LogScale's pages: `join()`, `selfJoin()`,
//! `selfJoinFilter()`, `match()`, `matchAsArray()`, `defineTable()`, `readFile()`, the
//! negated joins, `correlate()`, `accumulate()`, `neighbor()`, `partition()`,
//! `session()`, `slidingWindow()` and `slidingTimeWindow()`. What each stage then does
//! is a relation of [`stages::joins`](super::super::joins) or of
//! [`stages::aggregates`](super::super::aggregates).
//!
//! A pipeline written inside a call (a subquery, a clause, a named query, a function
//! in braces) and a function given as an argument are read one deeper than the call,
//! with the reading of every stage ([`step_means`]). Where an argument is not one the
//! pages give a meaning to, the call reads as nothing here, and only a box stands for
//! it.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Stage as Written;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, Call, Expr, Given, Kind, Pipeline, Step};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, Tuple, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Edges;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::first_layout;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{May, Stage, all_alike, arranged, event_of};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::numbers::duration_millis;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{DEPTH, Layout, args_of, argument, is_array, room, source_at};
#[cfg(verus_keep_ghost)]
use super::super::joins::{
    Anchor, Correlate, Extra, Include, Link, Lookup, Mode, Node, by_time, file_row, join_limit,
    join_max, match_most_rows, match_rows, per_root, self_join_keys,
};
#[cfg(verus_keep_ghost)]
use super::super::{Asked, Event, Events, aggregates, joins};
#[cfg(verus_keep_ghost)]
use super::branches::chain_tried;
#[cfg(verus_keep_ghost)]
use super::calls::{call_means, composed, stats_means, then};
#[cfg(verus_keep_ghost)]
use super::chain::{reads_chain, searched, step_means};
#[cfg(verus_keep_ghost)]
use super::columns::{
    items_given, name_in, names_given, of_parameters, once_each, rows_asked, spelled, switch,
};
#[cfg(verus_keep_ghost)]
use super::orders::counted;
#[cfg(verus_keep_ghost)]
use super::saved::saved_search;

#[cfg(verus_keep_ghost)]
use super::super::arrays::in_any_order;

verus! {

// ---- Pipelines and functions inside a call
/// Some stages, one after another; none gives the events as they are.
pub open spec fn piped(stages: Seq<Stage>) -> Stage {
    if stages.len() == 0 {
        |g: Ground, before: Events, after: Events| all_alike(before, after)
    } else {
        composed(stages)
    }
}

/// What some steps written inside a call may mean, read one deeper than the call from
/// the columns `cols`: each as [`step_means`] reads it, one after another. Nothing is
/// read past the depth.
pub open spec fn inner_steps(
    query: Text,
    cols: Layout,
    steps: Seq<Step>,
    depth: nat,
    stage: Stage,
) -> bool
    decreases room(depth), 1nat, 0nat, 0nat,
{
    if depth < DEPTH {
        exists|stages: Seq<Stage>, end: Layout| #[trigger]
            chain_tried(stages, end) && reads_chain(
                step_means(query, (depth + 1) as nat),
                cols,
                steps,
                stages,
                end,
            ) && stage == piped(stages)
    } else {
        false
    }
}

/// The same of some steps whose last is an aggregate function: what the ones before it
/// may mean, and what it may mean.
pub open spec fn inner_ending(
    query: Text,
    cols: Layout,
    steps: Seq<Step>,
    depth: nat,
    filters: Stage,
    last: Stage,
) -> bool
    decreases room(depth), 1nat, 0nat, 0nat,
{
    if depth < DEPTH {
        exists|stages: Seq<Stage>, end: Layout| #[trigger]
            reads_chain(step_means(query, (depth + 1) as nat), cols, steps, stages, end)
                && stages.len() > 0 && filters == piped(stages.drop_last()) && last == stages.last()
    } else {
        false
    }
}

/// What a pipeline written inside a call may mean.
pub open spec fn inner(query: Text, cols: Layout, p: Pipeline, depth: nat, stage: Stage) -> bool
    decreases room(depth), 1nat, 0nat, 1nat,
{
    inner_steps(query, cols, p.steps@, depth, stage)
}

/// What each of some pipelines may mean.
pub open spec fn inners(
    query: Text,
    cols: Layout,
    ps: Seq<Pipeline>,
    depth: nat,
    stages: Seq<Stage>,
) -> bool
    decreases room(depth), 1nat, 0nat, 2nat,
{
    stages.len() == ps.len() && forall|i: int|
        0 <= i < ps.len() ==> inner(query, cols, ps[i], depth, #[trigger] stages[i])
}

/// What a function given as an argument may mean, as a stage of its own read one
/// deeper: a call, `[f(), g()]` ("their outputs are combined using the rules described
/// for stats()", functions-session), or a pipeline in braces.
pub open spec fn applied(query: Text, cols: Layout, arg: Arg, depth: nat, stage: Stage) -> bool
    decreases room(depth), 1nat, 0nat, 3nat,
{
    if depth < DEPTH {
        match arg.is {
            Given::Expr(x) => match x.is {
                Kind::Call(c) => exists|after: Layout| #[trigger]
                    call_means(query, cols, c, None, (depth + 1) as nat, stage, after),
                Kind::Array(items) => exists|after: Layout| #[trigger]
                    stats_means(query, cols, items@, (depth + 1) as nat, stage, after),
                Kind::Subquery(Some(p)) => inner(query, cols, p, depth, stage),
                _ => false,
            },
            _ => false,
        }
    } else {
        false
    }
}

/// A function given as an argument, as the rows it gives for the events of a group.
pub open spec fn function_of(g: Ground, stage: Stage) -> aggregates::Function {
    |events: Events, rows: Events| stage(g, events, rows)
}

/// The pipeline an argument writes in braces.
pub open spec fn braced(arg: Arg) -> Option<Pipeline> {
    match arg.is {
        Given::Expr(x) => match x.is {
            Kind::Subquery(Some(p)) => Some(p),
            _ => None,
        },
        _ => None,
    }
}

/// The pipelines given for a parameter in braces, one or an array of them; none where
/// one of them is not in braces.
pub open spec fn braced_given(args: Seq<(Text, Arg)>, parameter: Text) -> Option<Seq<Pipeline>> {
    let items = items_given(args, parameter);
    if forall|i: int| 0 <= i < items.len() ==> braced(#[trigger] items[i]) is Some {
        Some(Seq::new(items.len(), |i: int| braced(items[i])->0))
    } else {
        None
    }
}

/// A stage may give some events for this one.
pub open spec fn gives_some(g: Ground, stage: Stage, e: Event) -> bool {
    exists|out: Events| out.len() > 0 && #[trigger] stage(g, seq![e], out)
}

/// A stage may give no event for this one.
pub open spec fn gives_none(g: Ground, stage: Stage, e: Event) -> bool {
    stage(g, seq![e], Seq::empty())
}

/// Whether `holds` is what a pipeline of filters says of each event: true where it may
/// give the event and not drop it, false where it may drop it and not give it; either
/// where it may do both, as a box may, or neither.
pub open spec fn decided(g: Ground, stage: Stage, holds: spec_fn(Event) -> bool) -> bool {
    forall|e: Event|
        {
            &&& #[trigger] holds(e) ==> gives_some(g, stage, e) || !gives_none(g, stage, e)
            &&& !holds(e) ==> gives_none(g, stage, e) || !gives_some(g, stage, e)
        }
}

/// The same of some pipelines, one by one.
pub open spec fn decided_all(
    g: Ground,
    stages: Seq<Stage>,
    holds: Seq<spec_fn(Event) -> bool>,
) -> bool {
    holds.len() == stages.len() && forall|i: int|
        0 <= i < stages.len() ==> decided(g, stages[i], #[trigger] holds[i])
}

// ---- Arguments
/// Whether each parameter that is not one of `many` is given once at most.
pub open spec fn once_but(args: Seq<(Text, Arg)>, many: Seq<Text>) -> bool {
    forall|i: int, j: int|
        #![trigger args[i], args[j]]
        0 <= i < args.len() && 0 <= j < args.len() && args[i].0 == args[j].0 && !many.contains(
            args[i].0,
        ) ==> i == j
}

/// A whole number given for a parameter, `left_out` where it is not, from `least` to
/// `most` where the page gives a most.
pub open spec fn number_given(
    args: Seq<(Text, Arg)>,
    parameter: Text,
    left_out: nat,
    least: nat,
    most: Option<nat>,
) -> Option<nat> {
    let n = match argument(args, parameter) {
        None => Some(left_out),
        Some(arg) => match spelled(arg) {
            Some(t) => if t.len() > 0 {
                counted(t)
            } else {
                None
            },
            None => None,
        },
    };
    match n {
        Some(n) => if least <= n && (most matches Some(m) ==> n <= m) {
            Some(n)
        } else {
            None
        },
        None => None,
    }
}

/// Which of two words is given for a parameter: `false` for the first, which is also
/// what it is when left out, `true` for the second. The pages write them in lower case.
pub open spec fn either_word(
    args: Seq<(Text, Arg)>,
    parameter: Text,
    first: Text,
    second: Text,
) -> Option<bool> {
    match argument(args, parameter) {
        None => Some(false),
        Some(arg) => if spelled(arg) == Some(first) {
            Some(false)
        } else if spelled(arg) == Some(second) {
            Some(true)
        } else {
            None
        },
    }
}

/// A relative time given for a parameter, in milliseconds (syntax-time-relative); none
/// where it is not given.
pub open spec fn span_given(args: Seq<(Text, Arg)>, parameter: Text) -> Option<Option<int>> {
    match argument(args, parameter) {
        None => Some(None),
        Some(arg) => match spelled(arg) {
            Some(t) => match duration_millis(t) {
                Some(n) => Some(Some(n)),
                None => None,
            },
            None => None,
        },
    }
}

/// The fields named for a parameter that a call may leave out: none where it does.
pub open spec fn names_or_none(args: Seq<(Text, Arg)>, parameter: Text) -> Option<Seq<Text>> {
    if argument(args, parameter) is Some {
        names_given(args, parameter)
    } else {
        Some(Seq::empty())
    }
}

// ---- Subqueries
/// Whether a subquery searches the window and the repository of the query: none of
/// `start`, `end`, `repo` and `view` is given. "The defaults for all these parameters
/// are inherited from the primary query" (functions-join); "the time range over which
/// Q1 and Q2 are executed is the same" (functions-definetable).
pub open spec fn own_window(args: Seq<(Text, Arg)>) -> bool {
    &&& argument(args, "start"@) is None
    &&& argument(args, "end"@) is None
    &&& argument(args, "repo"@) is None
    &&& argument(args, "view"@) is None
}

/// Whether an event is of the search's source, and its time in a window: from so many
/// milliseconds "before the end of the main query" to so many before it, or the main
/// query's own start and end where none are given (functions-join). No page says whether an
/// event on an edge of the window is in it: `edges` says so here.
pub open spec fn windowed_event(
    g: Ground,
    start: Option<int>,
    end: Option<int>,
    edges: Edges,
) -> spec_fn(opentide_semantics::env::Event) -> bool {
    |v: opentide_semantics::env::Event|
        {
            &&& nodes::named(seq!["events"@], v.source)
            &&& edge_of(g, start, g.run.start) matches Some(t) ==> t < v.time || (t == v.time
                && opentide_semantics::keys::first_in(edges))
            &&& edge_of(g, end, g.run.end) matches Some(t) ==> v.time < t || (t == v.time
                && opentide_semantics::keys::last_in(edges))
        }
}

/// An edge of that window: so many milliseconds before the end of the main query, or
/// `own` where none are given.
pub open spec fn edge_of(g: Ground, before: Option<int>, own: Option<int>) -> Option<int> {
    match before {
        None => own,
        Some(n) => match g.run.end {
            Some(end) => Some(end - n * 1_000_000),
            None => None,
        },
    }
}

/// The rows of the events in that window.
pub open spec fn windowed_rows(
    g: Ground,
    start: Option<int>,
    end: Option<int>,
    edges: Edges,
) -> Table {
    g.run.events.filter(windowed_event(g, start, end, edges)).map_values(
        |v: opentide_semantics::env::Event|
            Tuple { row: nodes::event_row(v), behind: Set::empty().insert(v.id) },
    )
}

/// Whether the run ends, and at a time from 1970 on that 64 bits of nanoseconds hold. A
/// module writes an edge as a time before that end, and a time that 64 bits do not hold is
/// missing there, as is every edge of a run without an end.
pub open spec fn ends_in_range(g: Ground) -> bool {
    g.run.end matches Some(t) && 0 <= t && fits(t)
}

/// The events in that window, in any order. Of a run that has no end, or one out of range,
/// nothing is said.
pub open spec fn windowed_events(query: Text, start: Option<int>, end: Option<int>) -> May {
    |g: Ground, after: Events|
        ends_in_range(g) ==> exists|edges: Edges, order: Seq<int>|
            #![trigger is_order(order, windowed_rows(g, start, end, edges).len())]
            is_order(order, windowed_rows(g, start, end, edges).len()) && all_alike(
                arranged(
                    windowed_rows(g, start, end, edges).map_values(
                        |t: Tuple| event_of(g, query, first_layout(), t.row),
                    ),
                    order,
                ),
                after,
            )
}

/// The events a subquery reads: those the query's own search reads where it keeps its
/// window; those of the window that `start` and `end` give as relative times; else events
/// of another repository, or from "an absolute timestamp", which nothing here tells
/// ([`source_known`]). Assumed: a subquery inside another one that has a window of its own
/// keeps that of the run. The page says that the defaults are "inherited from the primary
/// query containing the `join(...)` usage", and not which that is for a join in a join.
pub open spec fn source_of(query: Text, args: Seq<(Text, Arg)>) -> May {
    if own_window(args) {
        searched(query, first_layout())
    } else if argument(args, "repo"@) is None && argument(args, "view"@) is None {
        match (span_given(args, "start"@), span_given(args, "end"@)) {
            (Some(start), Some(end)) => windowed_events(query, start, end),
            _ => |g: Ground, source: Events| true,
        }
    } else {
        |g: Ground, source: Events| true
    }
}

/// Whether the pages and the call tell which events a subquery reads: those of the query's
/// own window, or of one that relative times give, in its own repository.
pub open spec fn source_known(args: Seq<(Text, Arg)>) -> bool {
    &&& argument(args, "repo"@) is None
    &&& argument(args, "view"@) is None
    &&& span_given(args, "start"@) is Some
    &&& span_given(args, "end"@) is Some
}

// ---- join()
/// `join()` and `!join()` (functions-join): `field`; `key`, which "Defaults to the value
/// of the field parameter"; `include`, none by default, "not supported when using a
/// negated join"; `max`, 1; `limit`, 100000, "Minimum 1", "Maximum 200000"; `mode`,
/// `inner` or `left`; `query`, which "can be omitted"; and `start`, `end`, `repo`,
/// `view`. With `live` the call reads as nothing here. A negated join is "the inverse of
/// the result" of an inner join; of a left one, which lets every event through, the page
/// says nothing.
pub open spec fn join_says(query: Text, call: Call, depth: nat, negated: bool, stage: Stage) -> bool
    decreases room(depth), 2nat, 0nat, 0nat,
{
    let args = args_of(call);
    let fields = names_given(args, "field"@);
    let names = if argument(args, "key"@) is Some {
        names_given(args, "key"@)
    } else {
        fields
    };
    let include = names_or_none(args, "include"@);
    let max = number_given(args, "max"@, join_max(), 1, None);
    let limit = number_given(args, "limit"@, join_limit(), 1, Some(200000));
    let left = either_word(args, "mode"@, "inner"@, "left"@);
    let sub = match argument(args, "query"@) {
        Some(arg) => braced(arg),
        None => None,
    };
    &&& !call.stray
    &&& once_each(args)
    &&& of_parameters(
        args,
        seq![
            "field"@,
            "key"@,
            "include"@,
            "max"@,
            "limit"@,
            "mode"@,
            "query"@,
            "start"@,
            "end"@,
            "repo"@,
            "view"@,
        ],
    )
    &&& negated ==> left == Some(false)
    &&& match (fields, names, include, max, limit, left, sub) {
        (Some(fields), Some(names), Some(include), Some(max), Some(limit), Some(left), Some(p)) => {
            &&& fields.len() > 0
            &&& names.len() == fields.len()
            &&& exists|s: Stage| #[trigger]
                stage_tried(s) && inner(query, first_layout(), p, depth, s) && stage == joined(
                    source_of(query, args),
                    s,
                    fields,
                    names,
                    include,
                    max,
                    limit,
                    left,
                    negated,
                )
        },
        _ => false,
    }
}

/// The stage of a join whose subquery is `sub`, over the events of `source_may`.
pub open spec fn joined(
    source_may: May,
    sub: Stage,
    fields: Seq<Text>,
    names: Seq<Text>,
    include: Seq<Text>,
    max: nat,
    limit: nat,
    left: bool,
    negated: bool,
) -> Stage {
    |g: Ground, before: Events, after: Events|
        exists|source: Events| #[trigger]
            source_may(g, source) && if negated {
                joins::join_not(
                    rows_asked(g),
                    before,
                    source,
                    |s: Events, r: Events| sub(g, s, r),
                    fields,
                    names,
                    limit,
                    after,
                )
            } else {
                joins::join(
                    rows_asked(g),
                    before,
                    source,
                    |s: Events, r: Events| sub(g, s, r),
                    fields,
                    names,
                    include,
                    max,
                    limit,
                    left,
                    after,
                )
            }
}

// ---- selfJoinFilter() and selfJoin()
/// `selfJoinFilter()` and its negation (functions-selfjoinfilter): `field`, which "can
/// be omitted"; `where`, the clauses in braces; `prefilter`, false.
pub open spec fn self_join_filter_says(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    negated: bool,
    stage: Stage,
) -> bool
    decreases room(depth), 2nat, 0nat, 0nat,
{
    let args = args_of(call);
    match (
        names_given(args, "field"@),
        braced_given(args, "where"@),
        switch(args, "prefilter"@, false),
    ) {
        (Some(fields), Some(clauses), Some(prefilter)) => {
            &&& !call.stray
            &&& once_each(args)
            &&& of_parameters(args, seq!["field"@, "where"@, "prefilter"@])
            &&& fields.len() > 0
            &&& clauses.len() > 0
            &&& exists|stages: Seq<Stage>| #[trigger]
                chain_tried(stages, before) && inners(query, before, clauses, depth, stages)
                    && stage == keys_filtered(stages, fields, prefilter, negated)
        },
        _ => false,
    }
}

/// The stage of `selfJoinFilter()` whose clauses are `stages`: exactly the events that have the
/// key, or under `negated` exactly the others. The page lets the vendor's filter also take a
/// wrong key for one that has it ([`may_pass`](joins::may_pass)); the module never does, and
/// says so as a bound. That what it gives is one of the results that the page allows is the
/// second half.
pub open spec fn keys_filtered(
    stages: Seq<Stage>,
    fields: Seq<Text>,
    prefilter: bool,
    negated: bool,
) -> Stage {
    |g: Ground, before: Events, after: Events|
        exists|holds: Seq<spec_fn(Event) -> bool>| #[trigger]
            decided_all(g, stages, holds) && super::super::in_any_order(
                before.filter(
                    |e: Event| joins::has_the_key(before, fields, holds, prefilter, e) != negated,
                ),
                after,
            ) && if negated {
                joins::self_join_filter_not(rows_asked(g), before, fields, holds, prefilter, after)
            } else {
                joins::self_join_filter(rows_asked(g), before, fields, holds, prefilter, after)
            }
}

/// The parameter of `selfJoin()` that names the fields it keeps. It is a function of its own:
/// an `if` written in `self_join_says` ends up in a trigger there, and Z3 drops such a trigger.
pub open spec fn kept_by(collect: bool) -> Text {
    if collect {
        "collect"@
    } else {
        "select"@
    }
}

/// `selfJoin()` (functions-selfjoin): `field`, `where` and `prefilter` as for
/// `selfJoinFilter()`; `postfilter`, false; `limit`, 20000, at least 1, and no more
/// than "GroupMaxLimit … 1,000,000"; and one of `collect` and `select`, the fields that
/// the embedded `groupBy()` takes with `collect()` or `selectLast()`. With neither, or
/// both, no page says what it gives. The clauses of `postfilter` are read from the columns
/// behind the stage, and are stages over its rows.
pub open spec fn self_join_says(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool
    decreases room(depth), 2nat, 0nat, 0nat,
{
    let args = args_of(call);
    let collect = argument(args, "collect"@) is Some;
    let kept = names_given(args, kept_by(collect));
    match (
        names_given(args, "field"@),
        braced_given(args, "where"@),
        switch(args, "prefilter"@, false),
        switch(args, "postfilter"@, false),
        number_given(args, "limit"@, self_join_keys(), 1, Some(1000000)),
        kept,
    ) {
        (Some(fields), Some(clauses), Some(pre), Some(post), Some(limit), Some(kept)) => {
            &&& !call.stray
            &&& once_each(args)
            &&& of_parameters(
                args,
                seq![
                    "collect"@,
                    "field"@,
                    "limit"@,
                    "postfilter"@,
                    "prefilter"@,
                    "select"@,
                    "where"@,
                ],
            )
            &&& collect != (argument(args, "select"@) is Some)
            &&& fields.len() > 0
            &&& clauses.len() > 0
            &&& kept.len() > 0
            &&& exists|stages: Seq<Stage>, again: Seq<Stage>|
                #![trigger self_joined(stages, again, fields, pre, post, limit, kept, collect)]
                inners(query, before, clauses, depth, stages) && (post ==> inners(
                    query,
                    after,
                    clauses,
                    depth,
                    again,
                )) && stage == self_joined(stages, again, fields, pre, post, limit, kept, collect)
        },
        _ => false,
    }
}

/// [`self_join_says`] of the parts that it reads.
pub proof fn lemma_self_join_of(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    fields: Seq<Text>,
    clauses: Seq<Pipeline>,
    pre: bool,
    post: bool,
    limit: nat,
    kept: Seq<Text>,
    stages: Seq<Stage>,
    again: Seq<Stage>,
    stage: Stage,
    after: Layout,
)
    requires
        names_given(args_of(call), "field"@) == Some(fields),
        braced_given(args_of(call), "where"@) == Some(clauses),
        switch(args_of(call), "prefilter"@, false) == Some(pre),
        switch(args_of(call), "postfilter"@, false) == Some(post),
        number_given(args_of(call), "limit"@, self_join_keys(), 1, Some(1000000)) == Some(limit),
        names_given(args_of(call), kept_by(argument(args_of(call), "collect"@) is Some)) == Some(
            kept,
        ),
        !call.stray,
        once_each(args_of(call)),
        of_parameters(
            args_of(call),
            seq!["collect"@, "field"@, "limit"@, "postfilter"@, "prefilter"@, "select"@, "where"@],
        ),
        (argument(args_of(call), "collect"@) is Some) != (argument(
            args_of(call),
            "select"@,
        ) is Some),
        fields.len() > 0,
        clauses.len() > 0,
        kept.len() > 0,
        inners(query, before, clauses, depth, stages),
        post ==> inners(query, after, clauses, depth, again),
        stage == self_joined(
            stages,
            again,
            fields,
            pre,
            post,
            limit,
            kept,
            argument(args_of(call), "collect"@) is Some,
        ),
    ensures
        self_join_says(query, before, call, depth, stage, after),
{
    let args = args_of(call);
    let collect = argument(args, "collect"@) is Some;
    // The terms that the match of the meaning reads, and the witness of its quantifier.
    assert(names_given(args, "field"@)->0 == fields);
    assert(braced_given(args, "where"@)->0 == clauses);
    assert(switch(args, "prefilter"@, false)->0 == pre);
    assert(switch(args, "postfilter"@, false)->0 == post);
    assert(number_given(args, "limit"@, self_join_keys(), 1, Some(1000000))->0 == limit);
    assert(names_given(args, kept_by(collect))->0 == kept);
    assert(exists|a: Seq<Stage>, b: Seq<Stage>|
        #![trigger self_joined(a, b, fields, pre, post, limit, kept, collect)]
        inners(query, before, clauses, depth, a) && (post ==> inners(
            query,
            after,
            clauses,
            depth,
            b,
        )) && stage == self_joined(a, b, fields, pre, post, limit, kept, collect));
    reveal(self_join_says);
}

/// The one row the embedded `groupBy()` gives for the events of a key.
pub open spec fn kept_row(
    q: Asked,
    events: Events,
    fields: Seq<Text>,
    collect: bool,
    row: Event,
) -> bool {
    if collect {
        exists|rows: Events| #[trigger]
            aggregates::collect(
                q,
                events,
                fields,
                aggregates::collect_limit_default(),
                aggregates::separator_default(),
                true,
                rows,
            ) && rows.len() == 1 && row == rows[0]
    } else {
        exists|rows: Events| #[trigger]
            aggregates::select_last(q, events, fields, rows) && rows.len() == 1 && row == rows[0]
    }
}

/// The embedded `groupBy()` of `selfJoin()`: one row for each key of the events that it is
/// given, in any order, with what `collect()` or `selectLast()` gives of them.
pub open spec fn key_rows(fields: Seq<Text>, limit: nat, kept: Seq<Text>, collect: bool) -> Stage {
    |g: Ground, before: Events, after: Events|
        exists|read: Events| #[trigger]
            super::super::in_any_order(before, read) && joins::grouped(
                read,
                fields,
                limit,
                |events: Events, row: Event| kept_row(rows_asked(g), events, kept, collect, row),
                after,
            )
}

/// The stage of `selfJoin()` whose clauses are `stages`: the events of the keys that meet
/// every clause, exactly as [`keys_filtered`] takes them, grouped by their keys. With `post`
/// the rows then pass `again`, the clauses as stages over the columns behind the grouping:
/// "re-run the and of the where clauses after collating results" (functions-selfjoin).
pub open spec fn self_joined(
    stages: Seq<Stage>,
    again: Seq<Stage>,
    fields: Seq<Text>,
    pre: bool,
    post: bool,
    limit: nat,
    kept: Seq<Text>,
    collect: bool,
) -> Stage {
    let collated = then(
        keys_filtered(stages, fields, pre, false),
        key_rows(fields, limit, kept, collect),
    );
    if post {
        then(collated, piped(again))
    } else {
        collated
    }
}

// ---- Files and tables
/// The stages a query's text is read as. It is what `reading::pipeline` gives of the
/// parser's tree of the text, which is trusted as that reading is.
pub uninterp spec fn read_as(query: Text) -> Pipeline;

/// Whether a stage is a `defineTable()` of the table `name`.
pub open spec fn defines(step: Step, name: Text) -> bool {
    step.is matches Written::Call(call) && call.name@ == "defineTable"@ && (argument(
        args_of(call),
        "name"@,
    ) matches Some(arg) && spelled(arg) == Some(name))
}

/// A `defineTable()` that a stage of a query may read the table of.
pub ghost struct Defined {
    /// The text it stands in: the query's, or that of a saved search.
    pub query: Text,
    /// The call.
    pub call: Call,
    /// How many saved searches, each called by the one before, that text is in.
    pub within: nat,
}

/// The `defineTable()` of the table `name` that a stage of a text is, or that the saved
/// search has which the stage calls, where that is no more than [`DEPTH`] deep.
pub open spec fn defined_by(query: Text, step: Step, name: Text, within: nat) -> Option<Defined>
    decreases room(within), 0nat,
{
    if defines(step, name) {
        match step.is {
            Written::Call(call) => Some(Defined { query, call, within }),
            _ => None,
        }
    } else if step.is is Saved && within < DEPTH {
        match saved_search(query, step.at) {
            Some((text, body)) => last_defining(text, body.steps@, name, within + 1),
            None => None,
        }
    } else {
        None
    }
}

/// The last `defineTable()` of the table `name` that some stages of a text have.
pub open spec fn last_defining(query: Text, steps: Seq<Step>, name: Text, within: nat) -> Option<
    Defined,
>
    decreases room(within), 1 + steps.len(),
{
    if steps.len() == 0 {
        None
    } else {
        match defined_by(query, steps.last(), name, within) {
            Some(one) => Some(one),
            None => last_defining(query, steps.drop_last(), name, within),
        }
    }
}

/// The call of `defineTable()` that names this table in the query, where it has one:
/// the name is "Used to reference the table in other functions within the primary
/// query", and the function "Must Come Before Main query" (functions-definetable). So
/// it is one of the query's own stages, and not one of a subquery. Or it is one of the
/// stages of a saved search that is a stage of the query: "To use the same ad-hoc table
/// across multiple queries, it is recommended to define them using the defineTable()
/// function within a saved query. You can then reference this saved query in multiple
/// main queries" (query-joins-methods-adhoc-tables). No page says the same of a saved
/// search that reads a table of the query which calls it.
/// Of two with one name it is the last: the page does not say which counts.
pub open spec fn defined_table(query: Text, name: Text) -> Option<Defined> {
    last_defining(query, read_as(query).steps@, name, 0)
}

/// The rows a file or a table may have, in a run.
pub type Rows = spec_fn(Ground, Events) -> bool;

/// The rows of a lookup file, "An uploaded file" (functions-readfile): a reference of
/// the environment, by the name the query writes, in the order of its rows.
pub open spec fn file_rows(name: Text) -> Rows {
    |g: Ground, rows: Events| rows == (g.env.references)(name).map_values(|r: Record| file_row(r))
}

/// The columns `defineTable()` takes: "If set to * all fields will be included".
pub open spec fn table_include(args: Seq<(Text, Arg)>) -> Option<Include> {
    match argument(args, "include"@) {
        None => None,
        Some(arg) => if spelled(arg) == Some("*"@) {
            Some(Include::All)
        } else {
            match names_given(args, "include"@) {
                Some(names) => Some(Include::Only(names)),
                None => None,
            }
        },
    }
}

/// `defineTable(query, name, include, start, end, view)` (functions-definetable): the
/// rows its subquery gives, each with the columns of `include`, which is "required".
pub open spec fn defined_says(query: Text, call: Call, depth: nat, rows: Rows) -> bool
    decreases room(depth), 2nat, 0nat, 0nat,
{
    let args = args_of(call);
    let sub = match argument(args, "query"@) {
        Some(arg) => braced(arg),
        None => None,
    };
    let name = match argument(args, "name"@) {
        Some(arg) => spelled(arg),
        None => None,
    };
    match (sub, table_include(args), name) {
        (Some(p), Some(include), Some(name)) => {
            &&& !call.stray
            &&& once_each(args)
            &&& of_parameters(args, seq!["query"@, "name"@, "include"@, "start"@, "end"@, "view"@])
            &&& name.len() > 0
            &&& exists|s: Stage| #[trigger]
                stage_tried(s) && inner(query, first_layout(), p, depth, s) && rows == table_rows(
                    source_of(query, args),
                    s,
                    include,
                )
        },
        _ => false,
    }
}

/// A trigger for a reading of a subquery: one that names no function of the recursion.
pub open spec fn stage_tried(stage: Stage) -> bool {
    true
}

/// The same for the rows of a table.
pub open spec fn rows_tried(rows: Rows) -> bool {
    true
}

/// The rows of a table whose subquery is `sub`, over the events of `source_may`.
pub open spec fn table_rows(source_may: May, sub: Stage, include: Include) -> Rows {
    |g: Ground, table: Events|
        exists|source: Events| #[trigger]
            source_may(g, source) && joins::table_of(
                rows_asked(g),
                source,
                |s: Events, r: Events| sub(g, s, r),
                include,
                table,
            )
}

/// What a name of a file or a table stands for: the table the query defines by that
/// name, each saved search around its call one level deeper, else the lookup file. "In case of ad-hoc tables, you can alternatively use
/// table as an alias of the file parameter" (functions-match, functions-readfile).
pub open spec fn named_rows(query: Text, name: Text, depth: nat, rows: Rows) -> bool
    decreases room(depth), 2nat, 0nat, 1nat,
{
    match defined_table(query, name) {
        Some(one) => one.call.name@ == "defineTable"@ && defined_says(
            one.query,
            one.call,
            depth + one.within,
            rows,
        ),
        None => rows == file_rows(name),
    }
}

/// The name of the file or table a call reads: `file`, which "can be omitted", or its
/// alias `table`.
pub open spec fn file_named(args: Seq<(Text, Arg)>) -> Option<Text> {
    match (argument(args, "file"@), argument(args, "table"@)) {
        (Some(arg), None) => spelled(arg),
        (None, Some(arg)) => spelled(arg),
        _ => None,
    }
}

// ---- match() and matchAsArray()
/// How `match()` compares (functions-match): `mode`, "string" unless given, or the
/// deprecated `glob=true`, for which the page says to "Use mode parameter with the glob
/// option instead". `matchAsArray()` "supports only exact matching mode, therefore,
/// the mode parameter is not available" (functions-matchasarray).
pub open spec fn mode_given(args: Seq<(Text, Arg)>, array: bool) -> Option<Mode> {
    match (argument(args, "mode"@), argument(args, "glob"@)) {
        (None, None) => Some(Mode::Exact),
        (Some(arg), None) => if array {
            None
        } else if spelled(arg) == Some("string"@) {
            Some(Mode::Exact)
        } else if spelled(arg) == Some("cidr"@) {
            Some(Mode::Cidr)
        } else if spelled(arg) == Some("glob"@) {
            Some(Mode::Glob)
        } else {
            None
        },
        (None, Some(_)) => if array {
            None
        } else {
            match switch(args, "glob"@, false) {
                Some(true) => Some(Mode::Glob),
                Some(false) => Some(Mode::Exact),
                None => None,
            }
        },
        _ => None,
    }
}

/// `include` of `match()`: "If no argument is given, include all columns, except the
/// key columns". The page gives `*` no meaning here.
pub open spec fn columns_included(args: Seq<(Text, Arg)>) -> Option<Include> {
    match argument(args, "include"@) {
        None => Some(Include::All),
        Some(_) => match names_given(args, "include"@) {
            Some(names) => if names.contains("*"@) {
                None
            } else {
                Some(Include::Only(names))
            },
            None => None,
        },
    }
}

/// `nrows`: of `match()` "1", "max" for the most, 500; of `matchAsArray()` "required",
/// from 1 to 10.
pub open spec fn rows_given(args: Seq<(Text, Arg)>, array: bool) -> Option<nat> {
    if array {
        if argument(args, "nrows"@) is Some {
            number_given(args, "nrows"@, 1, 1, Some(10))
        } else {
            None
        }
    } else {
        match argument(args, "nrows"@) {
            Some(arg) => if spelled(arg) == Some("max"@) {
                Some(match_most_rows())
            } else {
                number_given(args, "nrows"@, match_rows(), 1, Some(match_most_rows()))
            },
            None => Some(match_rows()),
        }
    }
}

/// The parameters of `match()` or `matchAsArray()` (functions-match): `field`;
/// `column`, which "defaults to the field parameter", "must have the same length";
/// `mode` with "glob does not support multi-column matching"; `ignoreCase`, false;
/// `include`; `nrows`; `strict`, true.
pub open spec fn lookup_given(args: Seq<(Text, Arg)>, array: bool) -> Option<Lookup> {
    let fields = names_given(args, "field"@);
    let columns = if argument(args, "column"@) is Some {
        names_given(args, "column"@)
    } else {
        fields
    };
    match (
        fields,
        columns,
        mode_given(args, array),
        switch(args, "ignoreCase"@, false),
        columns_included(args),
        rows_given(args, array),
        switch(args, "strict"@, true),
    ) {
        (
            Some(fields),
            Some(columns),
            Some(mode),
            Some(ignore_case),
            Some(include),
            Some(nrows),
            Some(strict),
        ) => if fields.len() > 0 && columns.len() == fields.len() && (mode is Glob ==> fields.len()
            == 1) {
            Some(Lookup { fields, columns, mode, ignore_case, include, nrows, strict })
        } else {
            None
        },
        _ => None,
    }
}

/// `asArray` of `matchAsArray()`: "Name of the output array", written with its `[]`;
/// "_now" unless given (functions-matchasarray).
pub open spec fn array_named(args: Seq<(Text, Arg)>) -> Option<Text> {
    match argument(args, "asArray"@) {
        None => Some("_now"@),
        Some(arg) => match name_in(arg) {
            Some(n) => if n.len() > 2 && n.skip(n.len() - 2) == "[]"@ {
                Some(n.take(n.len() - 2))
            } else {
                None
            },
            None => None,
        },
    }
}

/// `match()`, `matchAsArray()` and their negations. A negated one "acts as a filter
/// and does not perform any transformation", and its `include` "is disregarded"
/// (functions-match).
pub open spec fn match_says(
    query: Text,
    call: Call,
    depth: nat,
    array: bool,
    negated: bool,
    stage: Stage,
) -> bool
    decreases room(depth), 2nat, 0nat, 2nat,
{
    let args = args_of(call);
    let parameters = if array {
        seq![
            "asArray"@,
            "column"@,
            "field"@,
            "file"@,
            "table"@,
            "ignoreCase"@,
            "include"@,
            "nrows"@,
            "strict"@,
        ]
    } else {
        seq![
            "column"@,
            "field"@,
            "file"@,
            "table"@,
            "glob"@,
            "ignoreCase"@,
            "include"@,
            "mode"@,
            "nrows"@,
            "strict"@,
        ]
    };
    match (file_named(args), lookup_given(args, array), array_named(args)) {
        (Some(name), Some(t), Some(into)) => {
            &&& !call.stray
            &&& once_each(args)
            &&& of_parameters(args, parameters)
            &&& name.len() > 0
            &&& exists|rows: Rows| #[trigger]
                rows_tried(rows) && named_rows(query, name, depth, rows) && stage
                    == if asks_for_many(t, array, negated) {
                    looked_up_counted(rows, t, source_at(query, call.at))
                } else {
                    looked_up(rows, t, array, into, negated)
                }
        },
        _ => false,
    }
}

/// Whether a module asks LogScale for a key with more rows than one: a plain `match()` of
/// one row, by exact values, of columns that `include` names.
pub open spec fn asks_for_many(t: Lookup, array: bool, negated: bool) -> bool {
    &&& !array
    &&& !negated
    &&& t.mode is Exact
    &&& t.nrows == 1
    &&& t.include matches Include::Only(names) && names.len() > 0
}

/// The stage of such a lookup. The text `written` is that of the call.
pub open spec fn looked_up_counted(rows: Rows, t: Lookup, written: Text) -> Stage {
    |g: Ground, before: Events, after: Events|
        exists|table: Events| #[trigger]
            rows(g, table) && joins::each_makes(
                before,
                |e: Event, made: Events|
                    joins::match_event_counted(
                        rows_asked(g),
                        table,
                        t,
                        e,
                        made,
                        |name: Text| joins::row_answer(g.env, written, name, e, t.fields),
                    ),
                after,
            )
}

/// The stage of a lookup in the rows `rows`.
pub open spec fn looked_up(rows: Rows, t: Lookup, array: bool, into: Text, negated: bool) -> Stage {
    |g: Ground, before: Events, after: Events|
        exists|table: Events| #[trigger]
            rows(g, table) && if negated {
                joins::match_table_not(rows_asked(g), before, table, t, after)
            } else if array {
                joins::match_as_array(rows_asked(g), before, table, t, into, after)
            } else {
                joins::match_table(rows_asked(g), before, table, t, after)
            }
}

// ---- readFile() and defineTable() as stages
/// The rows of each name, one by one.
pub open spec fn all_rows(g: Ground, tables: Seq<Rows>, files: Seq<Events>) -> bool {
    files.len() == tables.len() && forall|i: int|
        0 <= i < tables.len() ==> (#[trigger] tables[i])(g, files[i])
}

/// `limit` of `readFile()`: "Minimum 1", none unless given.
pub open spec fn read_limit(args: Seq<(Text, Arg)>) -> Option<Option<nat>> {
    match argument(args, "limit"@) {
        None => Some(None),
        Some(_) => match number_given(args, "limit"@, 1, 1, None) {
            Some(n) => Some(Some(n)),
            None => None,
        },
    }
}

/// `readFile(file, include, limit)` (functions-readfile): "The name of the input files
/// or input tables", each its own argument or an array, and `table` its alias;
/// `include`, "If no argument is given, all columns are included".
pub open spec fn read_file_says(query: Text, call: Call, depth: nat, stage: Stage) -> bool
    decreases room(depth), 2nat, 0nat, 2nat,
{
    let args = args_of(call);
    let named = items_given(args, "file"@) + items_given(args, "table"@);
    let include = match argument(args, "include"@) {
        None => Some(Include::All),
        Some(_) => match names_given(args, "include"@) {
            Some(names) => Some(Include::Only(names)),
            None => None,
        },
    };
    match (include, read_limit(args)) {
        (Some(include), Some(limit)) => {
            &&& !call.stray
            &&& once_but(args, seq!["file"@, "table"@])
            &&& of_parameters(args, seq!["file"@, "table"@, "include"@, "limit"@])
            &&& named.len() > 0
            &&& forall|i: int| 0 <= i < named.len() ==> named_text(#[trigger] named[i])
            &&& exists|tables: Seq<Rows>|
                #![trigger tables.len()]
                tables.len() == named.len() && (forall|i: int|
                    0 <= i < named.len() ==> named_rows(
                        query,
                        spelled(named[i])->0,
                        depth,
                        #[trigger] tables[i],
                    )) && stage == in_any_order(read_stage(tables, include, limit))
        },
        _ => false,
    }
}

/// Whether an argument writes a name that is not empty.
pub open spec fn named_text(arg: Arg) -> bool {
    match spelled(arg) {
        Some(n) => n.len() > 0,
        None => false,
    }
}

/// The stage of `readFile()` of these files and tables, in the order of their rows.
/// The rows of a module's table of a file stand in no order that it keeps, so the
/// stages behind take them in any (`in_any_order`, as behind a sort).
pub open spec fn read_stage(tables: Seq<Rows>, include: Include, limit: Option<nat>) -> Stage {
    |g: Ground, before: Events, after: Events|
        exists|files: Seq<Events>| #[trigger]
            all_rows(g, tables, files) && joins::read_file(
                rows_asked(g),
                before,
                files,
                include,
                limit,
                after,
            )
}

/// `defineTable()` as a stage: the events go on as they are.
pub open spec fn define_stage() -> Stage {
    |g: Ground, before: Events, after: Events| joins::define_table(rows_asked(g), before, after)
}

// ---- The joins as stages
/// `join()`, `selfJoin()`, `selfJoinFilter()`, `match()`, `matchAsArray()`,
/// `defineTable()` and `readFile()`.
pub open spec fn join_means(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool
    decreases room(depth), 3nat, 0nat, 0nat,
{
    let name = call.name@;
    if name == "join"@ {
        join_says(query, call, depth, false, stage)
    } else if name == "selfJoin"@ {
        self_join_says(query, before, call, depth, stage, after)
    } else if name == "selfJoinFilter"@ {
        self_join_filter_says(query, before, call, depth, false, stage)
    } else if name == "match"@ {
        match_says(query, call, depth, false, false, stage)
    } else if name == "matchAsArray"@ {
        match_says(query, call, depth, true, false, stage)
    } else if name == "defineTable"@ {
        stage == define_stage() && exists|rows: Rows| #[trigger]
            rows_tried(rows) && defined_says(query, call, depth, rows)
    } else if name == "readFile"@ {
        read_file_says(query, call, depth, stage)
    } else {
        false
    }
}

/// `!join()`, `!selfJoinFilter()`, `!match()` and `!matchAsArray()`.
pub open spec fn join_not_means(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool
    decreases room(depth), 3nat, 0nat, 0nat,
{
    let name = call.name@;
    if name == "join"@ {
        join_says(query, call, depth, true, stage)
    } else if name == "selfJoinFilter"@ {
        self_join_filter_says(query, before, call, depth, true, stage)
    } else if name == "match"@ {
        match_says(query, call, depth, false, true, stage)
    } else if name == "matchAsArray"@ {
        match_says(query, call, depth, true, true, stage)
    } else {
        false
    }
}

// ---- The functions that read the rows in their order
/// `current`: "include" unless given, or "exclude" (functions-accumulate,
/// -slidingwindow, -slidingtimewindow).
pub open spec fn current_given(args: Seq<(Text, Arg)>) -> Option<bool> {
    match either_word(args, "current"@, "include"@, "exclude"@) {
        Some(excluded) => Some(!excluded),
        None => None,
    }
}

/// The function given for `function`, which "can be omitted", as a stage.
pub open spec fn function_says(
    query: Text,
    cols: Layout,
    args: Seq<(Text, Arg)>,
    depth: nat,
    stage: Stage,
) -> bool
    decreases room(depth), 2nat, 0nat, 0nat,
{
    match argument(args, "function"@) {
        Some(arg) => applied(query, cols, arg, depth, stage),
        None => false,
    }
}

/// `session()`'s function where none is given: "count(as=_count)" (functions-session).
pub open spec fn session_count(g: Ground) -> aggregates::Function {
    |events: Events, rows: Events|
        aggregates::count(rows_asked(g), events, None, false, aggregates::count_as(), rows)
}

/// A function that reads the rows in their order, with its function as `f`.
pub open spec fn with_function(
    query: Text,
    cols: Layout,
    args: Seq<(Text, Arg)>,
    depth: nat,
    stage: Stage,
    made: spec_fn(Stage) -> Stage,
) -> bool
    decreases room(depth), 2nat, 0nat, 1nat,
{
    exists|f: Stage| #[trigger] function_says(query, cols, args, depth, f) && stage == made(f)
}

/// `accumulate(function, current)` (functions-accumulate).
pub open spec fn accumulated(current: bool) -> spec_fn(Stage) -> Stage {
    |f: Stage|
        |g: Ground, b: Events, a: Events|
            aggregates::accumulate(rows_asked(g), b, function_of(g, f), current, a)
}

/// `slidingWindow(function, events, current)` (functions-slidingwindow).
pub open spec fn windowed(size: nat, current: bool) -> spec_fn(Stage) -> Stage {
    |f: Stage|
        |g: Ground, b: Events, a: Events|
            aggregates::sliding_window(rows_asked(g), b, function_of(g, f), size, current, a)
}

/// `slidingTimeWindow(function, span, timestampfield, current)`
/// (functions-slidingtimewindow).
pub open spec fn timed_window(span: int, field: Text, current: bool) -> spec_fn(Stage) -> Stage {
    |f: Stage|
        |g: Ground, b: Events, a: Events|
            aggregates::sliding_time_window(
                rows_asked(g),
                b,
                function_of(g, f),
                span,
                field,
                current,
                a,
            )
}

/// `session(function, maxpause)` (functions-session).
pub open spec fn sessioned(pause: int) -> spec_fn(Stage) -> Stage {
    |f: Stage|
        |g: Ground, b: Events, a: Events|
            aggregates::session(rows_asked(g), b, pause, function_of(g, f), a)
}

/// `slidingTimeWindow()`'s field: "Either @timestamp or @ingestTimestamp depending on
/// what is selected for the query"; a run here searches by `@timestamp`.
pub open spec fn time_field(args: Seq<(Text, Arg)>) -> Option<Text> {
    match argument(args, "timestampfield"@) {
        Some(arg) => match name_in(arg) {
            Some(n) => if n.len() > 0 {
                Some(n)
            } else {
                None
            },
            None => None,
        },
        None => Some("@timestamp"@),
    }
}

/// `neighbor()`'s `prefix`: "_neighbor" unless given.
pub open spec fn prefix_given(args: Seq<(Text, Arg)>) -> Option<Text> {
    match argument(args, "prefix"@) {
        Some(arg) => match name_in(arg) {
            Some(n) => if n.len() > 0 {
                Some(n)
            } else {
                None
            },
            None => None,
        },
        None => Some(aggregates::prefix_default()),
    }
}

/// `neighbor(include, direction, distance, prefix)` (functions-neighbor): `include` is
/// "required" and "can be omitted"; `direction` "preceding" unless "succeeding";
/// `distance` 1, at most 10000.
pub open spec fn neighbor_says(args: Seq<(Text, Arg)>, stage: Stage) -> bool {
    match (
        names_given(args, "include"@),
        either_word(args, "direction"@, "preceding"@, "succeeding"@),
        number_given(args, "distance"@, aggregates::distance_default() as nat, 1, Some(10000)),
        prefix_given(args),
    ) {
        (Some(include), Some(succeeding), Some(distance), Some(prefix)) => {
            &&& of_parameters(args, seq!["direction"@, "distance"@, "include"@, "prefix"@])
            &&& include.len() > 0
            &&& stage == (|g: Ground, b: Events, a: Events|
                aggregates::neighbor(
                    rows_asked(g),
                    b,
                    include,
                    prefix,
                    distance as int,
                    succeeding,
                    a,
                ))
        },
        _ => false,
    }
}

/// `partition(function, condition, split)` (functions-partition): the condition is "a
/// non-aggregate subquery", and the split "before" unless "after".
pub open spec fn partition_says(
    query: Text,
    cols: Layout,
    args: Seq<(Text, Arg)>,
    depth: nat,
    stage: Stage,
) -> bool
    decreases room(depth), 2nat, 0nat, 1nat,
{
    match (either_word(args, "split"@, "before"@, "after"@), argument(args, "condition"@)) {
        (Some(split_after), Some(condition)) => {
            &&& of_parameters(args, seq!["condition"@, "function"@, "split"@])
            &&& !is_array(condition)
            &&& exists|f: Stage, c: Stage|
                #![trigger function_says(query, cols, args, depth, f), applied(query, cols, condition, depth, c)]
                function_says(query, cols, args, depth, f) && applied(
                    query,
                    cols,
                    condition,
                    depth,
                    c,
                ) && stage == partitioned(f, c, split_after)
        },
        _ => false,
    }
}

/// `accumulate()`, `neighbor()`, `partition()`, `session()`, `slidingWindow()` and
/// `slidingTimeWindow()`, from their pages' parameters. `current` is "include" unless
/// "exclude"; `events` of `slidingWindow()` is "required", from 1 to 10000; `span` of
/// `slidingTimeWindow()` is "required"; `session()` has "count(as=_count)" for its
/// function and "15m" for its `maxpause` unless given.
pub open spec fn sequence_means(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool
    decreases room(depth), 3nat, 0nat, 0nat,
{
    let name = call.name@;
    let args = args_of(call);
    &&& !call.stray
    &&& once_each(args)
    &&& if name == "accumulate"@ {
        match current_given(args) {
            Some(current) => of_parameters(args, seq!["current"@, "function"@]) && with_function(
                query,
                before,
                args,
                depth,
                stage,
                accumulated(current),
            ),
            None => false,
        }
    } else if name == "slidingWindow"@ {
        match (
            current_given(args),
            argument(args, "events"@),
            number_given(args, "events"@, 1, 1, Some(10000)),
        ) {
            (Some(current), Some(_), Some(size)) => of_parameters(
                args,
                seq!["current"@, "events"@, "function"@],
            ) && with_function(query, before, args, depth, stage, windowed(size, current)),
            _ => false,
        }
    } else if name == "slidingTimeWindow"@ {
        match (current_given(args), span_given(args, "span"@), time_field(args)) {
            (Some(current), Some(Some(span)), Some(field)) => of_parameters(
                args,
                seq!["current"@, "function"@, "span"@, "timestampfield"@],
            ) && span > 0 && with_function(
                query,
                before,
                args,
                depth,
                stage,
                timed_window(span, field, current),
            ),
            _ => false,
        }
    } else if name == "neighbor"@ {
        neighbor_says(args, stage)
    } else if name == "partition"@ {
        partition_says(query, before, args, depth, stage)
    } else if name == "session"@ {
        match span_given(args, "maxpause"@) {
            Some(pause) => {
                let pause = match pause {
                    Some(p) => p,
                    None => aggregates::max_pause_default(),
                };
                &&& of_parameters(args, seq!["function"@, "maxpause"@])
                &&& pause > 0
                &&& if argument(args, "function"@) is Some {
                    with_function(query, before, args, depth, stage, sessioned(pause))
                } else {
                    stage == (|g: Ground, b: Events, a: Events|
                        aggregates::session(rows_asked(g), b, pause, session_count(g), a))
                }
            },
            None => false,
        }
    } else {
        false
    }
}

/// The stage of `partition()` whose function is `f` and whose condition is `c`.
pub open spec fn partitioned(f: Stage, c: Stage, split_after: bool) -> Stage {
    |g: Ground, before: Events, after: Events|
        exists|holds: spec_fn(Event) -> bool| #[trigger]
            decided(g, c, holds) && aggregates::partition(
                rows_asked(g),
                before,
                holds,
                split_after,
                function_of(g, f),
                after,
            )
}

// ---- correlate()
/// A named query as the call writes it, `Name: { … } attribute: value`: its name, its
/// pipeline and its attributes.
pub open spec fn named_query(arg: Arg) -> Option<(Text, Pipeline, Seq<(Text, Expr)>)> {
    match arg.is {
        Given::Expr(x) => match x.is {
            Kind::Named(n, Some(p)) => Some((n@, p, Seq::empty())),
            _ => None,
        },
        Given::With(x, attrs) => match x.is {
            Kind::Named(n, Some(p)) => Some(
                (n@, p, attrs@.map_values(|a: (String, Expr)| (a.0@, a.1))),
            ),
            _ => None,
        },
        _ => None,
    }
}

/// The attributes as arguments.
pub open spec fn attr_args(attrs: Seq<(Text, Expr)>) -> Seq<(Text, Arg)> {
    attrs.map_values(|a: (Text, Expr)| (a.0, Arg { at: a.1.at, is: Given::Expr(a.1) }))
}

/// Whether a step is a link, `field <=> other`.
pub open spec fn is_link(s: Step) -> bool {
    s.is is Link
}

/// Whether no step but a link stands behind a link: "NAME: { QUERY [| LINK]* }"
/// (functions-correlate).
pub open spec fn links_last(steps: Seq<Step>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < steps.len() && is_link(#[trigger] steps[i]) ==> is_link(#[trigger] steps[j])
}

/// The links of some steps: the field, and what it is linked to as written.
pub open spec fn links_of(steps: Seq<Step>) -> Seq<(Text, Text)> {
    steps.filter(|s: Step| is_link(s)).map_values(
        |s: Step|
            match s.is {
                Written::Link(field, other) => (field@, other@),
                _ => (Seq::empty(), Seq::empty()),
            },
    )
}

/// The steps that are no links.
pub open spec fn unlinked(steps: Seq<Step>) -> Seq<Step> {
    steps.filter(|s: Step| !is_link(s))
}

/// A named query as it is read.
pub ghost struct Queried {
    /// Its name.
    pub name: Text,
    /// What its filters may mean, and what they set.
    pub stage: Stage,
    /// The fields of its `include`.
    pub include: Include,
    /// Its links as written.
    pub links: Seq<(Text, Text)>,
}

/// An aggregation query as it is read.
pub ghost struct Aggregated {
    /// Its name.
    pub name: Text,
    /// What its filters may mean.
    pub filters: Stage,
    /// What its aggregate function may mean.
    pub aggregate: Stage,
    /// Its links as written.
    pub links: Seq<(Text, Text)>,
    /// `after`: the name of a query and an offset in milliseconds.
    pub after: Option<(Text, int)>,
    /// `before`.
    pub before: Option<(Text, int)>,
}

/// `include` of a named query: "the list of fields to extract from each event", or
/// `*` "to include all fields"; none unless given (functions-correlate).
pub open spec fn query_include(attrs: Seq<(Text, Expr)>) -> Option<Include> {
    let args = attr_args(attrs);
    match argument(args, "include"@) {
        None => Some(Include::Only(Seq::empty())),
        Some(arg) => if spelled(arg) == Some("*"@) {
            Some(Include::All)
        } else {
            match names_given(args, "include"@) {
                Some(names) => Some(Include::Only(names)),
                None => None,
            }
        },
    }
}

/// A named query of `correlate()` read from the columns `cols`: "The query cannot
/// contain aggregate query functions", and its only attribute is `include`.
pub open spec fn query_says(query: Text, cols: Layout, arg: Arg, depth: nat, read: Queried) -> bool
    decreases room(depth), 1nat, 0nat, 4nat,
{
    match named_query(arg) {
        Some((name, p, attrs)) => {
            let args = attr_args(attrs);
            &&& name.len() > 0
            &&& read.name == name
            &&& once_each(args)
            &&& of_parameters(args, seq!["include"@])
            &&& query_include(attrs) == Some(read.include)
            &&& links_last(p.steps@)
            &&& read.links == links_of(p.steps@)
            &&& inner_steps(query, cols, unlinked(p.steps@), depth, read.stage)
        },
        None => false,
    }
}

/// Where the first `c` of a text is; -1 where it has none.
pub open spec fn first_at(t: Text, c: char) -> int
    decreases t.len(),
{
    if t.len() == 0 {
        -1
    } else if t[0] == c {
        0
    } else {
        let rest = first_at(t.skip(1), c);
        if rest < 0 {
            -1
        } else {
            rest + 1
        }
    }
}

/// `after: "Name"` or `"Name +5m"`: a query's name and an offset; `-` before it too.
pub open spec fn anchor_text(t: Text) -> Option<(Text, int)> {
    let space = first_at(t, ' ');
    if space < 0 {
        if t.len() > 0 {
            Some((t, 0))
        } else {
            None
        }
    } else {
        let rest = t.skip(space + 1);
        if space > 0 && rest.len() > 1 && (rest[0] == '+' || rest[0] == '-') {
            match duration_millis(rest.skip(1)) {
                Some(n) => Some(
                    (
                        t.take(space),
                        if rest[0] == '+' {
                            n
                        } else {
                            -n
                        },
                    ),
                ),
                None => None,
            }
        } else {
            None
        }
    }
}

/// An anchor given for an attribute; none where it is not.
pub open spec fn anchor_given(args: Seq<(Text, Arg)>, name: Text) -> Option<Option<(Text, int)>> {
    match argument(args, name) {
        None => Some(None),
        Some(arg) => match spelled(arg) {
            Some(t) => match anchor_text(t) {
                Some(a) => Some(Some(a)),
                None => None,
            },
            None => None,
        },
    }
}

/// An aggregation query (functions-correlate, "Aggregation Queries"): "a name, a filter
/// pipeline ending in a single-row aggregate function, optional link constraints …
/// and optional temporal constraints (after and before)". No other attribute is one.
pub open spec fn aggregation_says(
    query: Text,
    cols: Layout,
    arg: Arg,
    depth: nat,
    read: Aggregated,
) -> bool
    decreases room(depth), 1nat, 0nat, 4nat,
{
    match named_query(arg) {
        Some((name, p, attrs)) => {
            let args = attr_args(attrs);
            let steps = p.steps@;
            &&& name.len() > 0
            &&& read.name == name
            &&& once_each(args)
            &&& of_parameters(args, seq!["after"@, "before"@])
            &&& anchor_given(args, "after"@) == Some(read.after)
            &&& anchor_given(args, "before"@) == Some(read.before)
            &&& steps.len() > 0
            &&& !is_link(steps.last())
            &&& links_last(steps.drop_last())
            &&& read.links == links_of(steps)
            &&& inner_ending(query, cols, unlinked(steps), depth, read.filters, read.aggregate)
        },
        None => false,
    }
}

/// The named queries, each read.
pub open spec fn queries_say(
    query: Text,
    cols: Layout,
    args: Seq<Arg>,
    depth: nat,
    reads: Seq<Queried>,
) -> bool
    decreases room(depth), 1nat, 0nat, 5nat,
{
    reads.len() == args.len() && forall|i: int|
        0 <= i < args.len() ==> query_says(query, cols, args[i], depth, #[trigger] reads[i])
}

/// The aggregation queries, each read.
pub open spec fn aggregations_say(
    query: Text,
    cols: Layout,
    args: Seq<Arg>,
    depth: nat,
    reads: Seq<Aggregated>,
) -> bool
    decreases room(depth), 1nat, 0nat, 5nat,
{
    reads.len() == args.len() && forall|i: int|
        0 <= i < args.len() ==> aggregation_says(query, cols, args[i], depth, #[trigger] reads[i])
}

/// The number of the query of this name; none where no query has it.
pub open spec fn place_of(names: Seq<Text>, n: Text) -> Option<int> {
    if exists|i: int| 0 <= i < names.len() && names[i] == n {
        Some(choose|i: int| 0 <= i < names.len() && names[i] == n)
    } else {
        None
    }
}

/// What a link is linked to: `Other.field`, a field of the query `Other`
/// (`ComputerName <=> QueryName.FieldName`); else a link variable, which the links of
/// several queries name ("The link variable declaration", `user.email <=> UserID`).
pub open spec fn linked_to(names: Seq<Text>, other: Text) -> Option<(int, Text)> {
    let dot = first_at(other, '.');
    if dot > 0 {
        match place_of(names, other.take(dot)) {
            Some(n) => Some((n, other.skip(dot + 1))),
            None => None,
        }
    } else {
        None
    }
}

/// Every link as written, with the number of its query.
pub open spec fn mentions(reads: Seq<Queried>) -> Seq<(int, Text, Text)> {
    Seq::new(
        reads.len(),
        |n: int| reads[n].links.map_values(|l: (Text, Text)| (n, l.0, l.1)),
    ).flatten()
}

/// Whether what stands before the dot of a link's other side is the name of a query: no
/// page gives a link variable a dot, so a name no query has is not read as one.
pub open spec fn dotted_name_a_query(names: Seq<Text>, all: Seq<(int, Text, Text)>) -> bool {
    forall|k: int|
        0 <= k < all.len() && first_at((#[trigger] all[k]).2, '.') > 0 ==> linked_to(
            names,
            all[k].2,
        ) is Some
}

/// The links that one link as written makes: to the field of another query; or, of a
/// variable, to every link of the same variable, its own too, so that the field is
/// there.
pub open spec fn links_at(names: Seq<Text>, all: Seq<(int, Text, Text)>, k: int) -> Seq<Link> {
    let m = all[k];
    match linked_to(names, m.2) {
        Some((other, field)) => seq![Link { node: m.0, field: m.1, other, other_field: field }],
        None => all.filter(
            |o: (int, Text, Text)| linked_to(names, o.2) is None && o.2 == m.2,
        ).map_values(
            |o: (int, Text, Text)| Link { node: m.0, field: m.1, other: o.0, other_field: o.1 },
        ),
    }
}

/// The links of the named queries.
pub open spec fn links_made(names: Seq<Text>, reads: Seq<Queried>) -> Seq<Link> {
    let all = mentions(reads);
    Seq::new(all.len(), |k: int| links_at(names, all, k)).flatten()
}

/// The links of an aggregation: "filter only against values already established", so
/// each names a field of a named query.
pub open spec fn extra_links(names: Seq<Text>, links: Seq<(Text, Text)>) -> Option<Seq<Link>> {
    if forall|i: int| 0 <= i < links.len() ==> linked_to(names, (#[trigger] links[i]).1) is Some {
        Some(
            links.map_values(
                |l: (Text, Text)|
                    Link {
                        node: -1,
                        field: l.0,
                        other: (linked_to(names, l.1)->0).0,
                        other_field: (linked_to(names, l.1)->0).1,
                    },
            ),
        )
    } else {
        None
    }
}

/// An anchor of an aggregation, its query by number.
pub open spec fn anchored(names: Seq<Text>, a: Option<(Text, int)>) -> Option<Option<Anchor>> {
    match a {
        None => Some(None),
        Some((name, offset)) => match place_of(names, name) {
            Some(n) => Some(Some(Anchor { node: n, offset })),
            None => None,
        },
    }
}

/// What `correlate()` is asked beside its queries.
pub ghost struct Asks {
    /// The fields of `globalConstraints`.
    pub global: Seq<Text>,
    /// `sequence`: whether the events of a match must come in order.
    pub sequence: bool,
    /// The fields of `sequenceBy`, by which a sequence is ordered, `@timestamp` where not given.
    pub sequence_by: Seq<Text>,
    /// `jitterTolerance` in milliseconds, never negative, where given.
    pub jitter: Option<int>,
    /// `within` in milliseconds, above zero, where given.
    pub within: Option<int>,
    /// `maxPerRoot`: the most matches for one event of the root query.
    pub per_root: nat,
    /// The number of the `root` query among the queries, the first where not given.
    pub root: int,
    /// `includeMatchesOnceOnly`: whether two matches may not share an event, of the same query or
    /// of any (the open value `cql:once_scope`).
    pub once: bool,
    /// `includeConstraintValues`: whether a match shows the fields that constraints name.
    pub include_constraints: bool,
}

/// The parameters of `correlate()` beside its queries (functions-correlate):
/// `globalConstraints`; `includeConstraintValues`, true; `includeMatchesOnceOnly`,
/// false; `iterationLimit`, 5, at most 10, which bounds the work and not what is found;
/// `jitterTolerance`, "Only relevant if sequence is set to true", "less than or equal to
/// within"; `maxPerRoot`, 1; `root`, the "first query" unless named; `sequence`, false;
/// `sequenceBy`, which "Requires sequence=true" and "Defaults to the timestamp";
/// `within`.
pub open spec fn asks_given(args: Seq<(Text, Arg)>, names: Seq<Text>) -> Option<Asks> {
    let sequence = switch(args, "sequence"@, false);
    let by = if argument(args, "sequenceBy"@) is Some {
        names_given(args, "sequenceBy"@)
    } else {
        Some(by_time())
    };
    let root = match argument(args, "root"@) {
        None => Some(0int),
        Some(arg) => match spelled(arg) {
            Some(n) => place_of(names, n),
            None => None,
        },
    };
    match (
        names_or_none(args, "globalConstraints"@),
        sequence,
        by,
        span_given(args, "jitterTolerance"@),
        span_given(args, "within"@),
        number_given(args, "maxPerRoot"@, per_root(), 1, None),
        root,
        switch(args, "includeMatchesOnceOnly"@, false),
        switch(args, "includeConstraintValues"@, true),
        number_given(args, "iterationLimit"@, 5, 1, Some(10)),
    ) {
        (
            Some(global),
            Some(sequence),
            Some(sequence_by),
            Some(jitter),
            Some(within),
            Some(per_root),
            Some(root),
            Some(once),
            Some(include_constraints),
            Some(_),
        ) => if (argument(args, "sequenceBy"@) is Some ==> sequence && sequence_by.len() > 0) && (
        jitter is Some ==> sequence) && (jitter matches Some(j) ==> j >= 0 && (within matches Some(
            w,
        ) ==> j <= w)) && (within matches Some(w) ==> w > 0) {
            Some(
                Asks {
                    global,
                    sequence,
                    sequence_by,
                    jitter,
                    within,
                    per_root,
                    root,
                    once,
                    include_constraints,
                },
            )
        } else {
            None
        },
        _ => None,
    }
}

/// `correlate()` (functions-correlate): "Define two or more queries. Each query has a
/// unique name". Its queries read the events that come to it, with their columns.
pub open spec fn correlate_means(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool
    decreases room(depth), 3nat, 0nat, 0nat,
{
    let args = args_of(call);
    let queries = items_given(args, "query"@);
    let extras = items_given(args, "aggregation"@);
    let names = Seq::new(
        queries.len(),
        |i: int|
            match named_query(queries[i]) {
                Some(q) => q.0,
                None => Seq::empty(),
            },
    );
    &&& !call.stray
    &&& once_but(args, seq!["query"@])
    &&& of_parameters(
        args,
        seq![
            "query"@,
            "aggregation"@,
            "globalConstraints"@,
            "includeConstraintValues"@,
            "includeMatchesOnceOnly"@,
            "iterationLimit"@,
            "jitterTolerance"@,
            "maxPerRoot"@,
            "root"@,
            "sequence"@,
            "sequenceBy"@,
            "within"@,
        ],
    )
    &&& queries.len() >= 2
    &&& names.no_duplicates()
    &&& match asks_given(args, names) {
        Some(asks) => exists|reads: Seq<Queried>, aggregations: Seq<Aggregated>|
            #![trigger queries_say(query, before, queries, depth, reads), aggregations_say(query, before, extras, depth, aggregations)]
            queries_say(query, before, queries, depth, reads) && aggregations_say(
                query,
                before,
                extras,
                depth,
                aggregations,
            ) && correlated(names, reads, aggregations, asks) == Some(stage),
        None => false,
    }
}

/// An aggregation query of a run.
pub open spec fn extra_of(g: Ground, names: Seq<Text>, a: Aggregated) -> Option<Extra> {
    match (extra_links(names, a.links), anchored(names, a.after), anchored(names, a.before)) {
        (Some(links), Some(after), Some(before)) => Some(
            Extra {
                name: a.name,
                query: |i: Events, o: Events| (a.filters)(g, i, o),
                links,
                after,
                before,
                aggregate: |events: Events, row: Event|
                    exists|rows: Events| #[trigger]
                        (a.aggregate)(g, events, rows) && (rows.len() == 1 && row == rows[0]
                            || rows.len() == 0 && row == aggregates::nothing()),
            },
        ),
        _ => None,
    }
}

/// The call of a run, its queries as read.
pub open spec fn correlation(
    g: Ground,
    names: Seq<Text>,
    reads: Seq<Queried>,
    extras: Seq<Extra>,
    asks: Asks,
) -> Correlate {
    Correlate {
        nodes: reads.map_values(
            |r: Queried|
                Node {
                    name: r.name,
                    query: |i: Events, o: Events| (r.stage)(g, i, o),
                    include: r.include,
                },
        ),
        links: links_made(names, reads),
        global: asks.global,
        sequence: asks.sequence,
        sequence_by: asks.sequence_by,
        jitter: asks.jitter,
        within: asks.within,
        per_root: asks.per_root,
        root: asks.root,
        once: asks.once,
        include_constraints: asks.include_constraints,
        aggregations: extras,
    }
}

/// The stage of `correlate()`, where each aggregation's links and anchors name queries
/// it has.
pub open spec fn correlated(
    names: Seq<Text>,
    reads: Seq<Queried>,
    aggregations: Seq<Aggregated>,
    asks: Asks,
) -> Option<Stage> {
    if dotted_name_a_query(names, mentions(reads)) && forall|i: int|
        0 <= i < aggregations.len() ==> extra_links(
            names,
            (#[trigger] aggregations[i]).links,
        ) is Some && anchored(names, aggregations[i].after) is Some && anchored(
            names,
            aggregations[i].before,
        ) is Some {
        Some(
            |g: Ground, before: Events, after: Events|
                joins::correlate(
                    rows_asked(g),
                    before,
                    correlation(
                        g,
                        names,
                        reads,
                        aggregations.map_values(|a: Aggregated| extra_of(g, names, a)->0),
                        asks,
                    ),
                    after,
                ),
        )
    } else {
        None
    }
}

} // verus!
