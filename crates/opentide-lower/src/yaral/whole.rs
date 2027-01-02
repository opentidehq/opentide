//! The plan of a whole query, from its joined rows to the steps that say what comes after its
//! `condition`.
//!
//! What is proved: `plans::materialize` gives a box, or a plan of which [`is_whole`] says
//! what it is made of. Its rows before `dedup`, `order`, `limit` and `select` (`Whole::mid`) are,
//! for a query that groups, those of the groups for which `condition` is met
//! ([`lemma_whole_groups`]), and for one that does not those of its events, one for each choice
//! of events where a choice may have several ([`lemma_whole_events`]). The steps behind stand
//! over just those rows ([`lemma_behind`]).
//!
//! `query::assemble` gives such a plan of the query's own sections ([`is_plan_of`]): the columns
//! are what `outcome` makes of its lines and the filters what `condition` makes of its own.
//!
//! Where the joins of a query are plain ([`joins_plainly`]), the plan also says what its joined rows
//! are made of ([`is_joined_up`]: the joins of its inputs, or the rows of the one that it has,
//! [`lone_as`]), from which `yaral::tied` has what the lemmas here take as a
//! premise of the lowering (`comes_before`, `are_conditions`).
//!
//! Left out: a query with the box for windows without events beside it (`Whole::beside`), and
//! what is taken as a premise: what the joined rows are (`are_joined`, `events_ask`), which
//! `yaral::entire` has of an ordinary query.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::env::{Scope, Stop, Table};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value};
use opentide_yaral::reading::{Part, Query};
use vstd::prelude::*;
use vstd::std_specs::btree::btree_set_inv;

#[cfg(verus_keep_ghost)]
use super::plans::equals_in_events;

use super::conditions::{are_conditions, ctx_above, lines_covered};
use super::event_row::lines_leave_room;
use super::exists::denies_none;
use super::fields::Zero;
use super::fits::{grows, proved_in, read_term};
use super::found::stands_over;
use super::found_events::{events_ask, events_found, lemma_events_found};
use super::found_groups::{are_found_of, are_joined, groups_ask, lemma_gathered_groups};
use super::group_row::{comes_before, in_turn};
use super::grouped::{Aim, is_by_events};
use super::grouping::{are_keys, are_said, names_of};
use super::joins::{all_there, events_at, events_sized, input_over, joined_as, may_time, pivot_of};
use super::kept_once::{
    are_kept_ids, events_stand, is_once, lemma_events_once, lemma_first_behind, lemma_ids_kept,
    reads_ids, those_met,
};
use super::keyed::are_ids;
use super::lines::{Steps, are_lines, columns_of, steps_through};
use super::linked::Chained;
use super::meaning::stages::after::Found;
use super::meaning::stages::events::{Ctx as Pages, Member};
use super::meaning::stages::groups::{Group, Span, window_of};
use super::page::{rows_fit, same_picked};
use super::paired::{Link, spine};
use super::plans::{
    are_behind, are_gathered, are_steps, ends_there, has_copies, keeps_once, only_filters,
    zeros_put,
};
use super::query::{Events, Outcomes, Window, WindowKind};
use super::steps::is_over;
use super::stood::is_joined;
use super::tail::After;
use super::{Ctx, Lowering};
use crate::form::{Aggregate, Predicate, Term};
use crate::made::says_plan;
use crate::told::rows::within;

verus! {

/// What the plan of a query is made of.
pub(super) ghost struct Whole<'a, 's> {
    /// The lowering when the rows are gathered, and when the steps behind them are made.
    pub l: Lowering<'a, 's>,
    pub then: Lowering<'a, 's>,
    /// The joined rows, and the rows for which the condition is met.
    pub from: formal::Json,
    pub mid: formal::Json,
    /// The window with the input that its bounds are read from.
    pub bounds: Option<(int, WindowKind, int)>,
    pub counts: Seq<Aggregate>,
    /// Whether the box for the windows without events stands beside the groups.
    pub beside: bool,
    /// What the query says after `condition`, the columns of the counts, and all the steps.
    pub tail: Seq<(After, ByteSpan)>,
    pub counted: Seq<String>,
    pub steps: Seq<(After, ByteSpan)>,
}

/// The keys of the groups of a query, where it groups.
pub(super) open spec fn taken_by(grouped: bool, keys: Seq<(String, Term)>) -> Option<
    Seq<(String, Term)>,
> {
    if grouped {
        Some(keys)
    } else {
        None
    }
}

/// Whether a plan is that of a whole query: over the joined rows what `are_gathered` says, by
/// these keys and this window where the query groups, and over that the steps behind it. A rule
/// without a group whose events may be copied keeps one row for each choice of events first.
/// Where the box for the windows without events stands beside, nothing is said of the rows below.
pub(super) open spec fn is_whole(
    of: Whole,
    j: formal::Json,
    keys: Option<Seq<(String, Term)>>,
    window: Option<Window>,
    outcomes: Outcomes,
    filters: Seq<(Predicate, ByteSpan)>,
) -> bool {
    &&& of.then == (Lowering { session: of.then.session, ..of.l })
    &&& match window {
        Some(w) => of.bounds matches Some((_, kind, seconds)) && kind == w.kind && seconds
            == w.seconds,
        None => of.bounds is None,
    }
    &&& of.bounds matches Some((first, _, _)) ==> reads_time(of.l, first)
    &&& of.beside ==> (window matches Some(w) && w.kind is Tumbling)
    &&& of.beside || are_gathered(
        of.l,
        of.mid,
        of.from,
        match keys {
            Some(keys) => Some((keys, of.bounds, of.counts)),
            None => None,
        },
        outcomes,
        filters,
    )
    &&& are_steps(
        of.then,
        of.steps,
        keys is None && !of.l.search && has_copies(of.l),
        of.tail,
        of.counted,
    )
    &&& keys is None ==> of.counted.len() == 0
    &&& of.l.counts@.len() == 0
    &&& forall|k: int| 0 <= k < of.counted.len() ==> of_count((#[trigger] of.counted[k])@)
    &&& are_behind(j, of.mid, of.steps)
}

/// Whether an input is one with a time, where some input is of events (`Lowering::timed_first`).
pub(super) open spec fn reads_time(l: Lowering, first: int) -> bool {
    forall|i: int| 0 <= i < l.inputs@.len() && #[trigger] events_at(l, i) ==> may_time(l, first)
}

/// Whether a column is that of the count of a `#` variable, by the `$` before its name.
pub(super) open spec fn of_count(name: Text) -> bool {
    name.len() > 0 && name[0] == '$'
}

/// Whether the box for the windows without events stands beside the groups only where the window
/// is a block and the condition may hold of one (`exists::denies_none`).
pub(super) open spec fn is_beside(of: Whole, window: Option<Window>, query: Query) -> bool {
    of.beside ==> (window matches Some(w) && w.kind is Tumbling) && !denies_none(query)
}

/// Whether a line of `events` gives a variable the column of a data table: the name of what
/// `plans::is_column` answers alone.
pub(super) open spec fn of_a_column(query: Query, name: Text) -> bool {
    equals_in_events(query, name)
}

/// Whether `match` lists a placeholder that a test is made of above the joins: what a function
/// makes, the column of a data table, or a field whose zero is no value (`$e.metadata`, a whole
/// time). The field of an event, as `$ip = $e1.principal.ip`, is none of them.
pub(super) open spec fn asks_a_value(l: Lowering, query: Query, name: Text) -> bool {
    &&& l.keys.has(name)
    &&& l.placeholders.at(name) matches Some(found) && {
        ||| found.made
        ||| found.zero is None
        ||| of_a_column(query, name)
        ||| found.zero matches Some(Zero::Message)
    }
}

/// Whether `Lowering::value_tests` may keep the joined rows by a value of a thing of `match`.
pub(super) open spec fn says_values(l: Lowering, query: Query) -> bool {
    exists|name: Text| #[trigger] asks_a_value(l, query, name)
}

/// What the joined rows of a query are made of.
pub(super) ghost struct Joining<'a, 's, 'p> {
    /// The lowering when they are joined.
    pub l: Lowering<'a, 's>,
    /// The lines of `events`, with the filters of the zero values.
    pub last: Events<'p>,
    /// The inputs in the order of the joins, and the joins with their plan.
    pub chain: Chained,
    pub links: Seq<Link>,
    pub j: formal::Json,
}

/// Whether a plan is that of the rows of the one input of a query, which nothing joins: its columns
/// have no variable's name before them.
pub(super) open spec fn lone_as(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    chain: Chained,
    links: Seq<Link>,
) -> bool {
    &&& links.len() == 1 && chain.len() == 1
    &&& links[0].var == l.inputs@[chain[0].0 as int].var@
    &&& exists|base: formal::Json| #[trigger]
        input_over(l, events, window, chain[0].0 as int, links[0].plan, base)
}

/// Whether some links are the inputs of a query in the order of the joins, or the one that it has.
pub(super) open spec fn linked_as(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    chain: Chained,
    links: Seq<Link>,
) -> bool {
    if l.inputs@.len() == 1 {
        lone_as(l, events, window, chain, links)
    } else {
        joined_as(l, events, window, chain, links)
    }
}

/// Whether the joins of a query are plain: a rule of inputs that all have to be there,
/// with no condition on several of them but keys, no window before or after an event, and nothing
/// behind its `condition`.
pub(super) open spec fn joins_plainly(
    l: Lowering,
    events: Events,
    query: Query,
    window: Option<Window>,
) -> bool {
    &&& !l.search
    &&& ends_there(query)
    &&& proved_in(l)
    &&& all_there(l)
    &&& l.inputs@.len() > 0
    &&& events_sized(l, events)
    &&& events.wheres@.len() == 0
    &&& window matches Some(w) ==> pivot_of(w.kind) is None
}

/// Whether the rows below the `group` or the columns of a query are the joins of all its inputs,
/// by the lines of `events` and the filters of the zero values, where its joins are plain.
pub(super) open spec fn is_joined_up(
    of: Whole,
    join: Joining,
    l: Lowering,
    events: Events,
    query: Query,
    window: Option<Window>,
    grouped: bool,
) -> bool {
    &&& only_filters(events, join.last)
    &&& zeros_put(l, query, events, join.last)
    &&& grows(l, join.l)
    &&& super::columns::spares_names(join.l.inputs@)
    &&& l.optional@.is_empty() ==> super::relaid::laid_anew(join.l, query)
    &&& of.l == (Lowering { counts: of.l.counts, ..join.l })
    &&& of.counts.len() == join.l.counts@.len()
    &&& of.then.session.source() == of.l.session.source()
    &&& of.then.session.large() == of.l.session.large()
    &&& grouped ==> of.counted.len() == of.counts.len()
    &&& of.counted.len() > 0 ==> super::exists::may_count(join.l, query)
    &&& of.tail.len() == 0
    &&& join.chain.len() == l.inputs@.len()
    &&& forall|a: int|
        0 <= a < join.chain.len() ==> (#[trigger] join.chain[a]).0 < l.inputs@.len()
            && join.chain[a].1@.len() == 0
    &&& forall|k: usize| k < l.inputs@.len() ==> #[trigger] is_joined(join.chain, k)
    &&& linked_as(join.l, join.last, window, join.chain, join.links)
    &&& spine(join.j, join.links, join.links.len() as int)
    &&& if grouped {
        of.from == join.j || says_values(of.l, query)
    } else {
        of.from == join.j
    }
}

/// What the lowering makes of the sections of a query, behind its events.
pub(super) ghost struct Made<'a, 's> {
    /// The lowering before `outcome` and after `condition`.
    pub first: Lowering<'a, 's>,
    pub last: Lowering<'a, 's>,
    /// Whether `match` lists keys, and whether the query groups its joined rows.
    pub by: bool,
    pub grouped: bool,
    pub keys: Seq<(String, Term)>,
    pub window: Option<Window>,
    pub outcomes: Outcomes,
    pub filters: Seq<(Predicate, ByteSpan)>,
}

/// Whether the columns are what `outcome` makes of its lines, and the filters what `condition`
/// makes of its own, where `yaral::lines` and `yaral::conditions` prove those lines.
pub(super) open spec fn is_made(made: Made, steps: Steps, query: Query) -> bool {
    &&& steps_through(steps, query.outcome@, made.by, made.grouped)
    &&& made.by == (made.keys.len() > 0)
    &&& steps.at[0] == made.first
    &&& columns_of(made.outcomes) == steps.made[query.outcome@.len() as int]
    &&& proved_in(steps.at[query.outcome@.len() as int])
    &&& btree_set_inv(&steps.at[query.outcome@.len() as int].optional) && lines_covered(
        query.condition@,
    ) ==> grows(steps.at[query.outcome@.len() as int], made.last) && exists|of: Seq<Part>|
     #[trigger]
        are_conditions(
            steps.at[query.outcome@.len() as int],
            made.last,
            ctx_above(made.grouped),
            made.filters,
            of,
            query.condition@,
        )
}

/// Whether a plan is that of this query: made, as `is_whole` says, of what `outcome` and
/// `condition` make of its lines, where those are proved, and with the box for the windows without
/// events just where that was given.
pub(super) open spec fn is_plan_of(of: Whole, made: Made, j: formal::Json, query: Query) -> bool {
    &&& is_whole(of, j, taken_by(made.grouped, made.keys), made.window, made.outcomes, made.filters)
    &&& is_beside(of, made.window, query)
    &&& proved_in(made.first) && are_lines(made.first, query.outcome@, made.grouped) ==> exists|
        steps: Steps,
    | #[trigger]
        is_made(made, steps, query)
}

/// What `outcome` and `condition` say of what they make is what a plan is asked of.
pub(super) proof fn lemma_made(made: Made, then: Lowering, query: Query)
    requires
        made.by == (made.keys.len() > 0),
        proved_in(made.first) && are_lines(made.first, query.outcome@, made.grouped) ==> {
            &&& proved_in(then)
            &&& exists|steps: Steps|
                {
                    &&& #[trigger] steps_through(steps, query.outcome@, made.by, made.grouped)
                    &&& steps.at[0] == made.first && steps.at.last() == then
                    &&& steps.made.last() == columns_of(made.outcomes)
                }
        },
        proved_in(then) && btree_set_inv(&then.optional) && lines_covered(query.condition@) ==> {
            &&& grows(then, made.last)
            &&& exists|of: Seq<Part>| #[trigger]
                are_conditions(
                    then,
                    made.last,
                    ctx_above(made.grouped),
                    made.filters,
                    of,
                    query.condition@,
                )
        },
    ensures
        proved_in(made.first) && are_lines(made.first, query.outcome@, made.grouped) ==> exists|
            steps: Steps,
        | #[trigger]
            is_made(made, steps, query),
{
    hide(proved_in);
    hide(are_lines);
    hide(are_conditions);
    hide(grows);
    if proved_in(made.first) && are_lines(made.first, query.outcome@, made.grouped) {
        let steps = choose|steps: Steps|
            {
                &&& #[trigger] steps_through(steps, query.outcome@, made.by, made.grouped)
                &&& steps.at[0] == made.first && steps.at.last() == then
                &&& steps.made.last() == columns_of(made.outcomes)
            };
        assert(is_made(made, steps, query));
    }
}

/// What stands over the rows that meet the condition, where no choice of events has several rows
/// to keep one of: what the query says after its `condition`, and then the counts taken away.
/// Else a `keep` stands below that, over the rows.
pub(super) proof fn lemma_behind(whole: Whole, j: formal::Json, once: bool) -> (r: (
    formal::Json,
    Seq<(After, ByteSpan)>,
))
    requires
        whole.then == (Lowering { session: whole.then.session, ..whole.l }),
        are_steps(whole.then, whole.steps, once, whole.tail, whole.counted),
        are_behind(j, whole.mid, whole.steps),
    ensures
        are_behind(j, r.0, r.1),
        are_steps(whole.then, r.1, false, whole.tail, whole.counted),
        if once {
            whole.steps.len() > 0 && keeps_once(whole.l, whole.steps[0].0) && is_over(
                r.0,
                whole.steps[0].0,
                whole.mid,
            )
        } else {
            r.0 == whole.mid
        },
{
    let steps = whole.steps;
    let (kept, dropped) = choose|kept: Seq<(After, ByteSpan)>, dropped: Seq<(After, ByteSpan)>|
        {
            &&& steps == #[trigger] (kept + whole.tail + dropped)
            &&& if once {
                kept.len() == 1 && keeps_once(whole.then, kept[0].0)
            } else {
                kept.len() == 0
            }
            &&& if whole.counted.len() > 0 {
                dropped.len() == 1 && (dropped[0].0 matches After::Unselect(names) && names@
                    == whole.counted)
            } else {
                dropped.len() == 0
            }
        };
    if once {
        let none = Seq::<(After, ByteSpan)>::empty();
        assert(steps[0] == kept[0]);
        assert(steps.skip(1) =~= none + whole.tail + dropped);
        lemma_same_once(whole.then, whole.l, kept[0].0);
        (lemma_first_behind(j, whole.mid, steps), steps.skip(1))
    } else {
        (whole.mid, steps)
    }
}

/// The ids of the events are read alike whatever the session was told.
proof fn lemma_same_once(a: Lowering, b: Lowering, step: After)
    requires
        a == (Lowering { session: a.session, ..b }),
        keeps_once(a, step),
    ensures
        keeps_once(b, step),
{
    let of = lemma_ids_kept(a, step);
    let keys = choose|keys: Seq<(String, Term)>| #[trigger] reads_ids(a, step, keys, of);
    assert forall|c: int| 0 <= c < of.len() implies read_term(
        b,
        #[trigger] of[c],
        "$id"@,
        Ctx::Above,
    ) == read_term(a, of[c], "$id"@, Ctx::Above) by {}
    assert(are_ids(b, keys, of, b.inputs@.len()));
}

/// What the parts of the plan of a query that groups are.
proof fn lemma_parts(
    whole: Whole,
    j: formal::Json,
    keys: Seq<(String, Term)>,
    window: Option<Window>,
    outcomes: Outcomes,
    filters: Seq<(Predicate, ByteSpan)>,
)
    requires
        is_whole(whole, j, Some(keys), window, outcomes, filters),
        !whole.beside,
    ensures
        are_behind(j, whole.mid, whole.steps),
        are_steps(whole.then, whole.steps, false, whole.tail, whole.counted),
        are_gathered(
            whole.l,
            whole.mid,
            whole.from,
            Some((keys, whole.bounds, whole.counts)),
            outcomes,
            filters,
        ),
{
    hide(are_steps);
    hide(are_behind);
    hide(are_gathered);
}

/// The rows of a query that groups, before what it says after its `condition`: a row for each
/// group for which the condition is met (`found_groups::lemma_gathered_groups`), over the joined
/// rows, and the steps that the query says stand over them.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(super) proof fn lemma_whole_groups(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    grouped: bool,
    m: int,
    w: World,
    whole: Whole,
    j: formal::Json,
    keys: Seq<(String, Term)>,
    window: Option<Window>,
    outcomes: Outcomes,
    aims: Seq<Aim>,
    filters: Seq<(Predicate, ByteSpan)>,
    of: Seq<Part>,
    p: means::Plan,
    at: Scope,
) -> (r: (Seq<(String, Term)>, means::Plan, Scope))
    requires
        steps_through(steps, ctx.query.outcome@, grouped, true),
        grouped || m == ctx.query.outcome@.len(),
        proved_in(steps.at[0]),
        columns_of(outcomes) == steps.made[ctx.query.outcome@.len() as int],
        comes_before(steps.at[ctx.query.outcome@.len() as int], l),
        are_conditions(
            steps.at[ctx.query.outcome@.len() as int],
            l,
            Ctx::Grouped,
            filters,
            of,
            ctx.query.condition@,
        ),
        is_whole(whole, j, Some(keys), window, outcomes, filters),
        !whole.beside,
        says_plan(whole.mid, p),
        w.env == ctx.base.env,
        !is_by_events(ctx),
        window_of(ctx.query) is Some ==> window is Some,
    ensures
        are_behind(j, whole.mid, whole.steps),
        are_steps(whole.then, whole.steps, false, whole.tail, whole.counted),
        are_keys(whole.l, keys, whole.bounds, r.0),
        are_said(r.0),
        says_plan(whole.from, r.1),
        within(r.2, at),
        table(w, r.1, r.2) is Err ==> table(w, p, at) is Err,
        table(w, r.1, r.2) matches Ok(rows) ==> forall|
            windows: Seq<Option<Span>>,
            members: Seq<Member>,
            values: spec_fn(Record) -> Seq<Value>,
            good: spec_fn(Record) -> bool,
        | #[trigger]
            are_joined(
                l,
                ctx,
                m,
                w,
                at,
                r.0,
                outcomes.aggregates@ + whole.counts,
                aims,
                windows,
                members,
                values,
                good,
                rows,
            ) && groups_ask(steps, l, ctx, m, w, at, windows, members, names_of(r.0), aims) ==> (
            table(w, p, at) matches Ok(out) && are_found_of(
                l,
                ctx,
                m,
                w,
                at,
                windows,
                members,
                out,
            )),
{
    hide(are_conditions);
    hide(comes_before);
    hide(are_gathered);
    hide(are_keys);
    hide(are_found_of);
    hide(are_joined);
    hide(groups_ask);
    hide(steps_through);
    hide(are_steps);
    hide(are_behind);
    hide(is_whole);
    assert(window is Some ==> whole.bounds is Some) by {
        reveal(is_whole);
    }
    lemma_parts(whole, j, keys, window, outcomes, filters);
    lemma_gathered_groups(
        steps,
        l,
        ctx,
        grouped,
        m,
        w,
        whole.l,
        whole.mid,
        whole.from,
        keys,
        whole.bounds,
        whole.counts,
        outcomes,
        aims,
        filters,
        of,
        p,
        at,
    )
}

/// Whether some rows are those of a query that does not group, before what it says after its
/// `condition`: those of the joined rows for which the condition is met, or one of them for each
/// choice of events, by the ids of these inputs: each row has what the pages say of the detection
/// in its place, before the choice and after it.
pub(super) open spec fn are_events_of(
    l: Lowering,
    ctx: Pages,
    once: Option<Seq<int>>,
    w: World,
    at: Scope,
    groups: Seq<Group>,
    out: Table,
) -> bool {
    match once {
        None => rows_fit(l, Ctx::Above, w, at, out, those_met(ctx, groups)),
        Some(ids) => exists|met: Table, after: Seq<Found>| #[trigger]
            is_once(l, ids, met, those_met(ctx, groups), out, after) && same_picked(
                met,
                those_met(ctx, groups),
                out,
                after,
            ) && rows_fit(l, Ctx::Above, w, at, met, those_met(ctx, groups)) && rows_fit(
                l,
                Ctx::Above,
                w,
                at,
                out,
                after,
            ),
    }
}

/// The rows of a query that does not group, before what it says after its `condition`
/// (`are_events_of`), and the steps that the query says stand over them: `next` is their plan.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_whole_events(
    steps: Steps,
    ctx: Pages,
    grouped: bool,
    w: World,
    whole: Whole,
    j: formal::Json,
    window: Option<Window>,
    outcomes: Outcomes,
    filters: Seq<(Predicate, ByteSpan)>,
    parts: Seq<Part>,
    at: Scope,
) -> (r: (formal::Json, Seq<(After, ByteSpan)>, Option<Seq<int>>))
    requires
        steps_through(steps, ctx.query.outcome@, grouped, false),
        proved_in(steps.at[0]),
        in_turn(ctx.query.outcome@, 0),
        outcomes.rows@ == steps.made[ctx.query.outcome@.len() as int].rows,
        comes_before(steps.at[ctx.query.outcome@.len() as int], whole.l),
        whole.l.defined == steps.at[ctx.query.outcome@.len() as int].defined,
        lines_leave_room(steps, ctx.query.outcome@, whole.l),
        are_conditions(
            steps.at[ctx.query.outcome@.len() as int],
            whole.l,
            Ctx::Above,
            filters,
            parts,
            ctx.query.condition@,
        ),
        is_whole(whole, j, None, window, outcomes, filters),
        !whole.beside,
    ensures
        are_behind(j, r.0, r.1),
        are_steps(whole.then, r.1, false, whole.tail, whole.counted),
        r.2 is Some == (!whole.l.search && has_copies(whole.l)),
        r.2 matches Some(ids) ==> are_kept_ids(whole.l, whole.steps[0].0, ids),
        forall|p: means::Plan| #[trigger]
            says_plan(r.0, p) ==> gives_events(steps, ctx, w, whole, at, r.2, p),
{
    hide(are_conditions);
    hide(comes_before);
    hide(steps_through);
    hide(are_steps);
    hide(are_behind);
    hide(stands_over);
    hide(keeps_once);
    hide(rows_fit);
    hide(is_once);
    hide(events_ask);
    hide(are_kept_ids);
    let once = !whole.l.search && has_copies(whole.l);
    let (next, rest) = lemma_behind(whole, j, once);
    let ids = if once {
        Some(lemma_ids_kept(whole.l, whole.steps[0].0))
    } else {
        None
    };
    assert forall|p: means::Plan| #[trigger] says_plan(next, p) implies gives_events(
        steps,
        ctx,
        w,
        whole,
        at,
        ids,
        p,
    ) by {
        if once {
            let source = lemma_events_once(
                steps,
                whole.l,
                ctx,
                grouped,
                w,
                whole.steps[0].0,
                ids->0,
                next,
                whole.mid,
                whole.from,
                outcomes.rows@,
                filters,
                parts,
                p,
                at,
            );
            assert(gives_events_of(steps, ctx, w, whole, at, ids, p, source.0, source.1));
        } else {
            let source = lemma_events_found(
                steps,
                whole.l,
                ctx,
                grouped,
                w,
                whole.mid,
                whole.from,
                outcomes.rows@,
                filters,
                parts,
                p,
                at,
            );
            assert(gives_events_of(steps, ctx, w, whole, at, ids, p, source.0, source.1));
        }
    }
    (next, rest, ids)
}

/// Where the rows below the `keep` are read, and the others.
pub(super) open spec fn below(once: Option<Seq<int>>, at: Scope) -> Scope {
    if once is Some {
        at.part(0)
    } else {
        at
    }
}

/// Whether a plan gives the rows of `are_events_of` wherever its joined rows are those of the
/// events, and stops where they do.
pub(super) open spec fn gives_events(
    steps: Steps,
    ctx: Pages,
    w: World,
    whole: Whole,
    at: Scope,
    once: Option<Seq<int>>,
    p: means::Plan,
) -> bool {
    exists|source: means::Plan, there: Scope| #[trigger]
        gives_events_of(steps, ctx, w, whole, at, once, p, source, there)
}

/// The same of the plan of the joined rows and where it is read.
pub(super) open spec fn gives_events_of(
    steps: Steps,
    ctx: Pages,
    w: World,
    whole: Whole,
    at: Scope,
    once: Option<Seq<int>>,
    p: means::Plan,
    source: means::Plan,
    there: Scope,
) -> bool {
    &&& says_plan(whole.from, source)
    &&& within(there, at)
    &&& table(w, source, there) matches Err(stop) ==> table(w, p, at) == Err::<Table, Stop>(stop)
    &&& table(w, source, there) matches Ok(rows) ==> forall|groups: Seq<Group>| #[trigger]
        events_ask(steps, whole.l, ctx, w, below(once, at), rows, groups) && (once is Some
            ==> forall|i: int|
            0 <= i < groups.len() ==> events_stand(
                whole.l,
                #[trigger] events_found(ctx, groups)[i],
            )) ==> (table(w, p, at) matches Ok(out) && are_events_of(
            whole.l,
            ctx,
            once,
            w,
            at,
            groups,
            out,
        ))
}

} // verus!
