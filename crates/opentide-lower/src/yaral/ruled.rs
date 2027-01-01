//! The rows of the plan of an ordinary rule with a window, from what the lowering is given.
//!
//! What is proved ([`lemma_rule_rows`]): for a rule whose event variables are required, whose lines of
//! `events` are ordinary (`ordinary::ordinary_lines`), with `match .. over` a tumbling or hopping
//! window and with lines of `outcome` and `condition` of the kinds that are proved, the plan that
//! `assemble` gives has the rows that the written meaning has: one for each group of its
//! events for which `condition` is met, and no other, with what `outcome` gives the variables. It
//! joins `yaral::tied`, which says what the lowering makes of the lines, and `yaral::entire`, which
//! says what rows that has.
//!
//! [`lemma_rule_events`] is the same of a rule without `match`: a row for each choice of events that
//! meets `condition`, or one for each combination of the events' ids. It asks that no two joined
//! rows have the same events (`entire::all_alone`), and no count (`#e`) in `condition`.
//!
//! What stays a premise is of two kinds. Of the code: [`starts_right`](super::tied::starts_right),
//! that no test asks for a value of the things of `match` (`whole::says_values`), that no box
//! for windows without events stands beside the groups (`Whole::beside`), that the filters of the
//! zero values are the right ones (`ordinary::zeros_right`), and what the columns of the
//! placeholders are called (`linked::placed`). Of the world ([`is_fed`], `entire::group_reads`): what the source
//! gives, how large it is, and the types of the fields.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::Scope;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value};
use opentide_yaral::reading::{Part, Window as Matched};
use vstd::prelude::*;

use super::Lowering;
use super::by_window::all_panes;
use super::chosen::all_picks;
use super::conditions::lines_covered;
use super::entire::{
    all_alone, are_groups_of, are_rows_of, events_read, group_reads, joins_all_right, joins_right,
    lemma_query_events, lemma_query_windows, own_in,
};
use super::event_row::lines_leave_room;
use super::fed::{Fed, feeds, own_of_feds};
use super::group_row::in_turn;
use super::grouped::Aim;
use super::grouping::are_keys;
use super::kept_once::are_kept_ids;
use super::lines::{Steps, are_lines};
use super::linked::{Said, all_told, held_of, placed};
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::events::Ctx as Pages;
use super::meaning::stages::events::Picks;
use super::meaning::stages::groups::{Group, Span, keeps, spans_of, window_of};
use super::meaning::stages::reads::{match_by, variables};
use super::members::{options_of, row_of_member};
use super::ordinary::{Made as Lines, inputs_right, ordinary_lines, paned_else, zeros_right};
use super::paired::vars_of;
use super::plans::{are_behind, are_steps, has_copies};
use super::query::{Read, Window, has_joins, read_by};
use super::spans::Lie;
use super::stood::{all_given, plain_query};
use super::tail::After;
use super::tied::{
    are_tied, feds_made, lemma_feds_made, lemma_query_made, lemma_rows_read, starts_right,
};
use super::whole::{Joining, Made, Whole, are_events_of, is_plan_of, joins_plainly, says_values};
use super::windowed::any_row;
use crate::form::Term;
use crate::made::says_plan;
use crate::told::rows::within;
use opentide_core::ByteSpan;

verus! {

/// What the joins are given of the world: `given` says the source, the rows and the place of each
/// input, `panes` the window of each, and `zeros` the placeholder of each filter of a zero
/// value. The columns and the filters of an input are those that the lowering wrote
/// (`tied::fed_with`).
pub(super) ghost struct Given {
    pub s: Scope,
    pub x: Said,
    pub lie: Lie,
    pub given: Seq<Fed>,
    pub zeros: spec_fn(int, int) -> Text,
    pub panes: Seq<Option<Lie>>,
    /// An input whose window is that of the group.
    pub k: int,
}

/// Whether that is what the source gives for the joins of a query.
pub(super) open spec fn is_fed(
    f: Given,
    ctx: Pages,
    w: World,
    asked: Matched,
    window: Window,
    lines: Lines,
    join: Joining,
) -> bool {
    let vars = vars_of(join.links);
    let feds = feds_made(lines, ctx, join, f.given);
    &&& f.given.len() == join.chain.len()
    &&& forall|a: int| 0 <= a < feds.len() ==> placed(join.l, join.chain, a, #[trigger] feds[a])
    &&& zeros_right(lines, ctx, join.chain, vars, feds, f.zeros)
    &&& forall|sp: Span, q: Picks|
        #![trigger spans_of(ctx, asked).contains(sp), all_given(ctx, q)]
        spans_of(ctx, asked).contains(sp) && all_picks(
            vars,
            options_of(ctx, keeps(ctx, Some(sp))),
        ).contains(q) ==> all_given(ctx, q)
    &&& vars.to_set() == variables(ctx.query).to_set()
    &&& inputs_right(lines, ctx, any_row(), join.chain, vars, feds)
    &&& paned_else(join.l, join.chain, window, w, f.s, ctx, asked, f.lie, join.links, feds, f.panes)
    &&& f.x.held == held_of(join.l, feds)
    &&& all_told(
        join.l,
        lines.last,
        Some(window),
        join.chain,
        vars,
        w,
        f.s,
        all_panes(feds, f.panes),
        f.x,
    )
    &&& 0 <= f.k < join.links.len() && f.panes[f.k] is Some
}

/// What the `group` reads of the joined rows.
pub(super) ghost struct Grouped {
    /// How many of the first lines of `outcome` are an aggregate alone; none behind them is.
    pub m: int,
    pub aims: Seq<Aim>,
    pub values: spec_fn(Record) -> Seq<Value>,
    pub good: spec_fn(Record) -> bool,
}

/// Whether the keys and the aggregates read what the pages read of the events (`group_reads`).
pub(super) open spec fn is_grouped(
    g: Grouped,
    f: Given,
    ctx: Pages,
    w: World,
    at: Scope,
    of: Whole,
    made: Made,
    steps: Steps,
    lines: Lines,
    join: Joining,
) -> bool {
    &&& in_turn(ctx.query.outcome@, g.m)
    &&& made.by || g.m == ctx.query.outcome@.len()
    &&& forall|by: Seq<(String, Term)>| #[trigger]
        are_keys(of.l, made.keys, of.bounds, by) ==> group_reads(
            steps,
            made.last,
            ctx,
            g.m,
            w,
            at,
            by,
            made.outcomes.aggregates@ + of.counts,
            g.aims,
            own_in(ctx, vars_of(join.links), feds_made(lines, ctx, join, f.given), f.panes),
            g.values,
            g.good,
        )
}

/// So what `yaral::entire` asks of the joins holds of them.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_joins_fed(
    of: Whole,
    made: Made,
    steps: Steps,
    parts: Seq<Part>,
    f: Given,
    ctx: Pages,
    w: World,
    asked: Matched,
    window: Window,
    lines: Lines,
    join: Joining,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        made.window == Some(window),
        super::joins::pivot_of(window.kind) is None,
        is_fed(f, ctx, w, asked, window, lines, join),
    ensures
        joins_right(
            lines,
            join.l,
            window,
            join.chain,
            w,
            f.s,
            f.x,
            ctx,
            asked,
            f.lie,
            join.links,
            feds_made(lines, ctx, join, f.given),
            f.zeros,
            f.panes,
        ),
        0 <= f.k < join.links.len() && f.panes[f.k] is Some,
{
    hide(super::ordinary::made_right);
    hide(super::ordinary::finds_inputs);
    hide(super::ordinary::joins_all);
    hide(super::conditions::are_conditions);
    hide(super::lines::steps_through);
    hide(super::group_row::comes_before);
    hide(super::joins::joined_as);
    hide(super::paired::spine);
    hide(inputs_right);
    hide(zeros_right);
    hide(all_told);
    hide(placed);
    hide(paned_else);
    hide(spans_of);
    hide(all_picks);
    hide(held_of);
    hide(options_of);
    hide(variables);
    hide(all_given);
    hide(feds_made);
    assert(feds_made(lines, ctx, join, f.given).len() == f.given.len()) by {
        reveal(feds_made);
    }
    lemma_feds_made(ctx, lines, join, f.given);
}

/// The rows of an ordinary rule with a window are those of its meaning.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub(super) proof fn lemma_rule_rows<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    read: Read<'p>,
    asked: Matched,
    window: Window,
    w: World,
    at: Scope,
    p: means::Plan,
) -> (r: (means::Plan, Scope, int))
    requires
// What `assemble` gives.

        is_plan_of(of, made, j, ctx.query),
        has_joins(before, of, made, ctx.query, read),
        says_plan(of.mid, p),
        // The query.
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        plain_query(ctx),
        ordinary_lines(ctx.query),
        window_of(ctx.query) == Some(asked),
        match_by(ctx.query).len() > 0,
        are_lines(made.first, ctx.query.outcome@, true),
        lines_covered(ctx.query.condition@),
        // The lowering, where its code is not proved.
        joins_plainly(made.last, read.events, ctx.query, made.window),
        made.grouped,
        made.window == Some(window),
        forall|first: Lowering, then: Lowering| #[trigger]
            read_by(before, first, then, ctx.query, made.first, read) ==> starts_right(
                first,
                then,
                made.first,
                ctx.query,
            ),
        !says_values(of.l, ctx.query, true),
        !of.beside,
        // The world.
        spans_of(ctx, asked).len() > 0,
        w.env == ctx.base.env,
        forall|
            steps: Steps<'a, 's>,
            parts: Seq<Part>,
            lines: Lines<'a, 's, 'p>,
            join: Joining<'a, 's, 'p>,
        | #[trigger]
            are_tied(of, made, ctx.query, steps, parts, lines, join) ==> exists|
                f: Given,
                g: Grouped,
            | #[trigger]
                is_grouped(g, f, ctx, w, at, of, made, steps, lines, join) && is_fed(
                    f,
                    ctx,
                    w,
                    asked,
                    window,
                    lines,
                    join,
                ) && within(at, f.s),
    ensures
        are_behind(j, of.mid, of.steps),
        are_steps(of.then, of.steps, false, of.tail, of.counted),
        of.tail.len() == 0,
        says_plan(of.from, r.0),
        within(r.1, at),
        in_turn(ctx.query.outcome@, r.2),
        table(w, r.0, r.1) is Ok ==> (table(w, p, at) matches Ok(out) && are_rows_of(
            made.last,
            ctx,
            r.2,
            w,
            at,
            out,
        )),
{
    hide(is_plan_of);
    hide(has_joins);
    hide(joins_plainly);
    hide(are_lines);
    hide(lines_covered);
    hide(ordinary_lines);
    hide(starts_right);
    hide(may_lack);
    hide(spans_of);
    hide(are_steps);
    hide(are_behind);
    hide(are_rows_of);
    hide(group_reads);
    hide(are_keys);
    hide(paned_else);
    hide(inputs_right);
    hide(zeros_right);
    hide(all_told);
    hide(placed);
    hide(super::ordinary::made_right);
    hide(super::ordinary::finds_inputs);
    hide(super::ordinary::joins_all);
    hide(super::conditions::are_conditions);
    hide(super::lines::steps_through);
    hide(super::group_row::comes_before);
    hide(super::joins::joined_as);
    hide(super::paired::spine);
    hide(super::whole::is_whole);
    hide(is_fed);
    hide(joins_right);
    hide(feds_made);
    hide(own_in);
    hide(plain_query);
    hide(read_by);
    hide(super::stood::is_joined);
    assert(super::stood::plain_lines(ctx.query)) by {
        reveal(plain_query);
    }
    let (steps, parts, lines, join) = lemma_query_made(before, of, made, j, ctx.query, read);
    let (f, g) = choose|f: Given, g: Grouped| #[trigger]
        is_grouped(g, f, ctx, w, at, of, made, steps, lines, join) && is_fed(
            f,
            ctx,
            w,
            asked,
            window,
            lines,
            join,
        ) && within(at, f.s);
    assert(super::joins::pivot_of(window.kind) is None) by {
        reveal(joins_plainly);
    }
    let feds = feds_made(lines, ctx, join, f.given);
    lemma_joins_fed(of, made, steps, parts, f, ctx, w, asked, window, lines, join);
    assert(super::whole::is_whole(
        of,
        j,
        Some(made.keys),
        Some(window),
        made.outcomes,
        made.filters,
    )) by {
        reveal(is_plan_of);
    }
    let r = lemma_query_windows(
        steps,
        ctx,
        made.by,
        g.m,
        w,
        made.last,
        of,
        j,
        made.keys,
        window,
        made.outcomes,
        g.aims,
        made.filters,
        parts,
        lines,
        join.l,
        join.chain,
        f.s,
        f.x,
        asked,
        f.lie,
        join.links,
        feds,
        f.zeros,
        f.panes,
        f.k,
        g.values,
        g.good,
        p,
        at,
    );
    (r.0, r.1, g.m)
}

// ---- Without `match`
/// Whether that is what the source gives for the joins of a query without `match`, and what stands
/// over them reads on each row what the pages read of its events.
pub(super) open spec fn is_fed_all(
    f: Given,
    ctx: Pages,
    w: World,
    at: Scope,
    of: Whole,
    steps: Steps,
    lines: Lines,
    join: Joining,
) -> bool {
    let vars = vars_of(join.links);
    let feds = feds_made(lines, ctx, join, f.given);
    let keep = keeps(ctx, None);
    &&& f.given.len() == join.chain.len()
    &&& forall|a: int| 0 <= a < feds.len() ==> placed(join.l, join.chain, a, #[trigger] feds[a])
    &&& zeros_right(lines, ctx, join.chain, vars, feds, f.zeros)
    &&& inputs_right(lines, ctx, keep, join.chain, vars, feds)
    &&& forall|q: Picks| #[trigger]
        all_picks(vars, options_of(ctx, keep)).contains(q) ==> all_given(ctx, q)
    &&& vars.to_set() == variables(ctx.query).to_set()
    &&& forall|i: int|
        0 <= i < join.links.len() ==> feeds(#[trigger] feds[i], join.links[i].plan)
            && feds[i].reads.world == w && feds[i].reads.at == f.s
    &&& f.x.held == held_of(join.l, feds)
    &&& all_told(join.l, lines.last, None, join.chain, vars, w, f.s, own_of_feds(feds), f.x)
    &&& lines_leave_room(steps, ctx.query.outcome@, of.l)
    &&& forall|once: Option<Seq<int>>| #[trigger]
        events_read(steps, of.l, ctx, w, at, once, row_of_member(ctx, vars, own_of_feds(feds)))
    &&& within(at, f.s)
}

/// So what `yaral::entire` asks of the joins holds of them.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_joins_fed_all(
    of: Whole,
    made: Made,
    steps: Steps,
    parts: Seq<Part>,
    f: Given,
    ctx: Pages,
    w: World,
    at: Scope,
    lines: Lines,
    join: Joining,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        made.window is None,
        is_fed_all(f, ctx, w, at, of, steps, lines, join),
    ensures
        joins_all_right(
            lines,
            join.l,
            join.chain,
            w,
            f.s,
            f.x,
            ctx,
            join.links,
            feds_made(lines, ctx, join, f.given),
            f.zeros,
        ),
{
    hide(super::ordinary::made_right);
    hide(super::ordinary::finds_inputs);
    hide(super::ordinary::joins_all);
    hide(super::conditions::are_conditions);
    hide(super::lines::steps_through);
    hide(super::group_row::comes_before);
    hide(super::joins::joined_as);
    hide(super::paired::spine);
    hide(inputs_right);
    hide(zeros_right);
    hide(all_told);
    hide(placed);
    hide(all_picks);
    hide(held_of);
    hide(options_of);
    hide(variables);
    hide(all_given);
    hide(lines_leave_room);
    hide(events_read);
    hide(feeds);
    hide(feds_made);
    assert(feds_made(lines, ctx, join, f.given).len() == f.given.len()) by {
        reveal(feds_made);
    }
    lemma_feds_made(ctx, lines, join, f.given);
}

/// The rows of an ordinary rule without `match` are those of its meaning.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub(super) proof fn lemma_rule_events<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    read: Read<'p>,
    w: World,
    at: Scope,
) -> (r: (formal::Json, Seq<(After, ByteSpan)>, Option<Seq<int>>))
    requires
// What `assemble` gives.

        is_plan_of(of, made, j, ctx.query),
        has_joins(before, of, made, ctx.query, read),
        // The query.
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        plain_query(ctx),
        ordinary_lines(ctx.query),
        window_of(ctx.query) is None,
        in_turn(ctx.query.outcome@, 0),
        are_lines(made.first, ctx.query.outcome@, false),
        lines_covered(ctx.query.condition@),
        // The lowering, where its code is not proved.
        joins_plainly(made.last, read.events, ctx.query, made.window),
        !made.grouped,
        made.window is None,
        made.last.counts@.len() == 0,
        forall|first: Lowering, then: Lowering| #[trigger]
            read_by(before, first, then, ctx.query, made.first, read) ==> starts_right(
                first,
                then,
                made.first,
                ctx.query,
            ),
        !of.beside,
        // The world.
        all_alone(ctx),
        forall|
            steps: Steps<'a, 's>,
            parts: Seq<Part>,
            lines: Lines<'a, 's, 'p>,
            join: Joining<'a, 's, 'p>,
        | #[trigger]
            are_tied(of, made, ctx.query, steps, parts, lines, join) ==> exists|f: Given|
             #[trigger]
                is_fed_all(f, ctx, w, at, of, steps, lines, join),
    ensures
        are_behind(j, r.0, r.1),
        are_steps(of.then, r.1, false, of.tail, of.counted),
        of.tail.len() == 0,
        r.2 is Some == (!of.l.search && has_copies(of.l)),
        r.2 matches Some(ids) ==> are_kept_ids(of.l, of.steps[0].0, ids),
        forall|p: means::Plan| #[trigger]
            says_plan(r.0, p) ==> exists|source: means::Plan, there: Scope|
                {
                    &&& #[trigger] says_plan(of.from, source)
                    &&& #[trigger] within(there, at)
                    &&& table(w, source, there) is Ok ==> (table(w, p, at) matches Ok(out)
                        && exists|groups: Seq<Group>| #[trigger]
                        are_groups_of(ctx, groups) && are_events_of(
                            of.l,
                            ctx,
                            r.2,
                            w,
                            at,
                            groups,
                            out,
                        ))
                },
{
    hide(is_plan_of);
    hide(has_joins);
    hide(joins_plainly);
    hide(are_lines);
    hide(lines_covered);
    hide(ordinary_lines);
    hide(starts_right);
    hide(may_lack);
    hide(are_steps);
    hide(are_behind);
    hide(are_events_of);
    hide(are_kept_ids);
    hide(are_groups_of);
    hide(all_alone);
    hide(events_read);
    hide(inputs_right);
    hide(zeros_right);
    hide(all_told);
    hide(placed);
    hide(lines_leave_room);
    hide(has_copies);
    hide(in_turn);
    hide(super::ordinary::made_right);
    hide(super::ordinary::finds_inputs);
    hide(super::ordinary::joins_all);
    hide(super::conditions::are_conditions);
    hide(super::lines::steps_through);
    hide(super::group_row::comes_before);
    hide(super::joins::joined_as);
    hide(super::paired::spine);
    hide(super::whole::is_whole);
    hide(joins_all_right);
    hide(feds_made);
    hide(plain_query);
    hide(read_by);
    hide(super::stood::is_joined);
    assert(super::stood::plain_lines(ctx.query)) by {
        reveal(plain_query);
    }
    let (steps, parts, lines, join) = lemma_query_made(before, of, made, j, ctx.query, read);
    let f = choose|f: Given| #[trigger] is_fed_all(f, ctx, w, at, of, steps, lines, join);
    let feds = feds_made(lines, ctx, join, f.given);
    lemma_joins_fed_all(of, made, steps, parts, f, ctx, w, at, lines, join);
    lemma_rows_read(of, made, ctx.query, steps, parts, lines, join);
    assert(super::whole::is_whole(of, j, None, None, made.outcomes, made.filters)) by {
        reveal(is_plan_of);
    }
    lemma_query_events(
        steps,
        ctx,
        made.by,
        w,
        of,
        j,
        made.outcomes,
        made.filters,
        parts,
        lines,
        join.l,
        join.chain,
        f.s,
        f.x,
        join.links,
        feds,
        f.zeros,
        at,
    )
}

} // verus!
