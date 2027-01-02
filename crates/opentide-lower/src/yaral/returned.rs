//! What the plan that `query::assemble` returns gives, with nothing asked of what it was made of.
//!
//! `assemble` says that there are a lowering and lines of which the plan is made. A premise about
//! those could be false of the ones that there are, and the theorem would say nothing of the plan.
//! So [`lemma_returned`] asks only of the query ([`is_ordinary_rule`]), of the lowering before, a new
//! one, and of the one that `assemble` leaves that no number was too large for it. What else it needs
//! of the one that is left is proved of each rule (`left_so::lemma_leaves_so`). Where the plan drops
//! its last column, the query counts nothing ([`takes_none`]). Of the events it asks that the fields
//! of the placeholders of `match` have values
//! of their types (`zeroed::zeros_typed`), for the filters of the zero values, and that no field of
//! a placeholder is a list and those of two lines of one have values of their types
//! (`zeroed::values_typed`, with `zeroed::values_plain` of the query), for the columns of the
//! placeholders in the joined rows.
//!
//! One premise is left that speaks of what the plan was made of, by name: [`source_feeds`]. It is
//! asked of whatever `assemble` may say that the plan was made of, so a state of the lowering that the
//! code never had, and that `assemble` still allows, would make it false, and the theorem empty. None
//! is known: each state that it is asked of reads the text of the lowering that is left, has nothing too large
//! where that one has nothing, and no column of an input that it lacks (`ruled::lemma_tied_bounded`),
//! and no variable of `outcome` has a value before the first line of `outcome` (`tied::are_tied`).
//! It is proved of each rule of one event that counts a field of it, and of each run that gives the
//! table of the events as the pages say (`lone_met::lemma_lone_met`), and of no other rule. That the plan of an input of events gives what the world has in the
//! table of the events is proved and not a part of it (`fed::lemma_source_stored`). What is missing
//! for the other rules is that this table holds the events of the variable, each under the columns that the lowering reads, with the types and the
//! zero values of the fields, and that the joined rows fit what the pages ask of them. The keys of the
//! `group` then read what `match` lists (`yaral::row_keys`).
//!
//! The rows are said of a plan that has a table: a join or a test may be too large or fail, and then
//! it has none. They are read by a lowering that reads the columns as the one that is left does
//! ([`reads_as`]).
//!
//! That lowering reads each variable of `outcome` and of `match` by its own name
//! (`started::names_read`), so what is said of the columns is said of each of those. The columns
//! `window_start` and `window_end` are the ends of the window of the row's group
//! (`found_groups::rows_ended`), where no line of `outcome` has one of those names. Of the column
//! of a field that `match` lists it is said only that there is one (`started::names_first`).
//!
//! [`lemma_returned_events`] is the same of a rule without `match`. One more premise is of what the
//! plan was made of ([`assembled_ungrouped`]): that the query did not group and that the lowering
//! behind `condition` counts nothing. `assemble` drops what is counted where it does not group, and
//! the plan does not show it, so neither can be said of the lowering that is left. Both are what the
//! code does for a rule without `match` whose `outcome` aggregates nothing, and neither is proved:
//! `Lowering::aggregates` has no contract, nor does what lowers a part of `condition` say that it
//! leaves the counts where it is not above a `group`. The premise asks for one thing that the plan
//! was made of, so no choice makes it false.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::env::{Scope, Table};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::Text;
use opentide_yaral::reading::{Kind, Query, Window as Matched};
use vstd::prelude::*;

use super::allowed::{
    aggregates_alone, events_allowed, first_is_free, ids_apart, plain_rule, rows_allowed,
};
use super::clauses::timed_unsplit;
use super::conditions::lines_covered;
use super::entire::{all_alone, are_groups_of};
use super::exists::denies_none;
use super::fits::{input_grows, result_column, widens};
use super::group_row::{comes_before, in_turn};
use super::headed::names_stand_apart;
use super::joins::events_at;
use super::kept_once::are_kept_ids;
use super::left_so::{counts_nothing, lemma_leaves_so, reads_events};
use super::lines::are_lines;
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::events::Ctx as Pages;
use super::meaning::stages::groups::{Group, spans_of, window_of};
use super::meaning::stages::reads::match_by;
use super::ordinary::ordinary_lines;
use super::plans::{are_behind, has_copies};
use super::query::{Read, assembled, assembled_by, is_read, read_by};
use super::read_vars::lists_plain;
use super::ruled::{
    is_asked, is_asked_all, is_fed_all_so, is_fed_so, lemma_asked_groups, lemma_rule_events,
    lemma_rule_gives, plan_asked, query_asked,
};
use super::started::{
    asks_each, is_new, joins_some, lemma_groups, lemma_names_read, lemma_starts, names_apart,
    names_plain, names_read, starts_plainly,
};
use super::steps::{is_over, is_step, map_members, texts_of};
use super::stood::{plain_lines, plain_query};
use super::tail::After;
use super::tied::{are_tied, lemma_query_made, lemma_tied_grown};
use super::totalled::totals_alone;
use super::whole::{Made, Whole, are_events_of, asks_a_value, is_whole, says_values, taken_by};
use super::zeroed::{values_plain, values_typed, zeros_plain, zeros_typed};
use super::{Ctx, Lowering};
use crate::made::says_plan;
use crate::told::rows::within;

verus! {

/// What is asked of the query and of the pages it is read by: a rule with a tumbling or hopping
/// window over some placeholder, whose lines are of the kinds that are proved and whose `condition`
/// asks for an event of each variable. Nothing here is of the lowering but what its profile has,
/// by `are_lines`.
pub(super) open spec fn is_ordinary_rule(ctx: Pages, asked: Matched) -> bool {
    &&& plain_rule(ctx)
    &&& first_is_free(ctx)
    &&& aggregates_alone(ctx.query)
    &&& query_asked(ctx, asked)
    &&& reads_events(ctx)
}

/// Whether one lowering reads the columns of a row as another, but for what its inputs and the
/// counts have read more: it has the same variables, outcomes, things of `match` and inputs.
pub(super) open spec fn reads_as(l: Lowering, end: Lowering) -> bool {
    widens(l, Lowering { session: l.session, counts: l.counts, ..end })
}

/// Whether the last that a plan does is to take columns away, as it does with those of the counts
/// (`#e`) that `condition` asks for.
pub(super) open spec fn drops_last(j: formal::Json) -> bool {
    exists|from: formal::Json, names: Seq<Text>|
        is_step(j, "map"@, #[trigger] map_members(from, Seq::empty(), "drop"@, names))
}

/// Whether a plan takes no count away in the end: its last step does not say so, or the query has no
/// part that may be counted (`left_so::counts_nothing`).
pub(super) open spec fn takes_none(j: formal::Json, query: Query) -> bool {
    !drops_last(j) || counts_nothing(query)
}

/// The one premise of the plan's own parts and of the source: whatever `assemble` may say that the
/// plan was made of, the events give its joins their rows and its `group` what the pages read
/// (`ruled::is_fed_so`). A plan that groups by another key than `match` says (`started::keys_told`),
/// that has lost a filter of a zero value (`plans::zeros_put`) or that reads another table than that
/// of the events (`joins::is_source_of`) is not one that `assembled` holds of.
///
/// Not all of it is of the source: it asks `ordinary::lines_ready` (in `ruled::inputs_stored`),
/// which is of what the lowering reads of the lines. That the lowering took the source that the
/// meaning gives each variable is proved (`sourced`), as is that no column of an input has a name
/// that the lowering gives one of its own (`columns::spares_names`), and no part of it. Of the aggregates it asks that their arguments can be asked of the events of each joined
/// row, and that what stands above the `group` can be asked of each group
/// (`ruled::groups_all_asked`): that the aggregates read what the pages read is proved, and no part
/// of it.
/// `ordinary::lemma_lines_ready` proves `lines_ready` for lines that compare a plain field with a
/// literal (no `nocase`, no key), and `or` and `not` of such; for the other kinds of line it is
/// assumed.
pub(super) open spec fn source_feeds<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    asked: Matched,
    w: World,
    at: Scope,
) -> bool {
    forall|of: Whole<'a, 's>, made: Made<'a, 's>, read: Read<'p>| #[trigger]
        assembled_by(before, end, of, made, j, ctx.query, read) ==> is_fed_so(
            of,
            made,
            ctx,
            asked,
            w,
            at,
        )
}

/// A lowering that has the same names reads the same ones.
proof fn lemma_names_stay(was: Lowering, is: Lowering, query: Query)
    requires
        names_read(was, query),
        is.outcomes == was.outcomes,
        is.keys == was.keys,
        is.placeholders == was.placeholders,
    ensures
        names_read(is, query),
{
    assert forall|v: Text| result_column(was, v, Ctx::Grouped) implies #[trigger] result_column(
        is,
        v,
        Ctx::Grouped,
    ) by {}
}

/// So does the one that `assemble` leaves, as the one that had read `match`.
#[verifier::spinoff_prover]
proof fn lemma_end_names<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    query: Query,
    read: Read<'p>,
)
    requires
        assembled_by(before, end, of, made, j, query, read),
        names_read(made.first, query),
        joins_some(query),
        asks_each(query),
        is_new(before),
        starts_plainly(query),
        made.grouped ==> !says_values(of.l, query),
        plain_lines(query),
        ordinary_lines(query),
        are_lines(made.first, query.outcome@, made.grouped),
        lines_covered(query.condition@),
    ensures
        names_read(end, query),
{
    hide(are_tied);
    let (steps, parts, lines, join) = lemma_query_made(before, of, made, j, query, read);
    lemma_tied_grown(of, made, query, steps, parts, lines, join);
    assert(end == (Lowering { session: end.session, ..of.l }));
    lemma_names_stay(made.first, end, query);
}

/// What is asked of the lowering that is left is so of those that the plan was made by.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_left<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    asked: Matched,
    read: Read<'p>,
)
    requires
        assembled_by(before, end, of, made, j, ctx.query, read),
        is_ordinary_rule(ctx, asked),
        is_new(before),
        are_lines(before, ctx.query.outcome@, true),
    ensures
        counts_nothing(ctx.query) ==> of.counted.len() == 0,
        are_lines(made.first, ctx.query.outcome@, true),
        timed_unsplit(made.first),
        !says_values(of.l, ctx.query),
        reads_as(made.last, end),
        names_read(end, ctx.query),
        made.grouped,
        of.tail.len() == 0,
{
    hide(are_tied);
    let query = ctx.query;
    lemma_leaves_so(before, end, of, made, j, ctx, asked, read);
    assert(end == (Lowering { session: end.session, ..of.l }));
    assert(!says_values(of.l, query)) by {
        if says_values(of.l, query) {
            let name = choose|name: Text| #[trigger] asks_a_value(of.l, query, name);
            assert(asks_a_value(end, query, name));
        }
    }
    let (first, then) = choose|first: Lowering, then: Lowering| #[trigger]
        read_by(before, first, then, query, made.first, read);
    lemma_starts(before, first, then, query, made.first, read);
    lemma_names_read(before, first, then, query, made.first, read);
    assert(is_read(before, query, made.first, read));
    lemma_groups(before, query, made.first, read);
    let (steps, parts, lines, join) = lemma_query_made(before, of, made, j, query, read);
    lemma_tied_grown(of, made, query, steps, parts, lines, join);
    assert(end.inputs == join.l.inputs && end.placeholders == join.l.placeholders);
    assert(reads_as(made.last, end)) by {
        let less = Lowering { session: made.last.session, counts: made.last.counts, ..end };
        assert forall|i: int| 0 <= i < made.last.inputs@.len() implies input_grows(
            made.last.inputs@[i],
            #[trigger] less.inputs@[i],
        ) by {
            assert(input_grows(made.last.inputs@[i], join.l.inputs@[i]));
        }
    }
    lemma_end_names(before, end, of, made, j, query, read);
    let i = choose|i: int| #[trigger] events_at(end, i);
    assert forall|i: int| 0 <= i < end.inputs@.len() implies (#[trigger] end.inputs@[i]).source
        == made.first.inputs@[i].source by {
        assert(input_grows(made.last.inputs@[i], join.l.inputs@[i]));
        let last = Lowering { defined: made.first.defined, ..made.last };
        assert(input_grows(made.first.inputs@[i], last.inputs@[i]));
    }
    assert(events_at(made.first, i));
    assert(timed_unsplit(made.first)) by {
        assert forall|i: int| 0 <= i < made.first.inputs@.len() implies !((
        #[trigger] made.first.inputs@[i]).source is Stage) by {
            assert(end.inputs@[i].source == made.first.inputs@[i].source);
        }
    }
}

/// A plan that takes no column away at its end is of a `condition` that counts nothing.
proof fn lemma_counts_none(of: Whole, made: Made, j: formal::Json)
    requires
        is_whole(
            of,
            j,
            taken_by(made.grouped, made.keys),
            made.window,
            made.outcomes,
            made.filters,
        ),
        of.tail.len() == 0,
        !drops_last(j),
    ensures
        of.counted.len() == 0,
{
    if of.counted.len() > 0 {
        let (kept, dropped) = choose|kept: Seq<(After, ByteSpan)>, dropped: Seq<(After, ByteSpan)>|
            of.steps == #[trigger] (kept + of.tail + dropped) && kept.len() == 0 && dropped.len()
                == 1 && (dropped[0].0 matches After::Unselect(names) && names@ == of.counted);
        assert(of.steps.last() == dropped[0]);
        let m = choose|m: formal::Json| #[trigger]
            is_over(j, of.steps.last().0, m) && are_behind(m, of.mid, of.steps.drop_last());
        if let After::Unselect(names) = of.steps.last().0 {
            let members = map_members(m, Seq::empty(), "drop"@, texts_of(names@));
            assert(is_step(j, "map"@, members));
        }
    }
}

/// Whether the joined rows that a plan is made of have no table.
pub(super) open spec fn below_fails(
    of: Whole,
    w: World,
    at: Scope,
    q: means::Plan,
    s: Scope,
) -> bool {
    &&& says_plan(of.from, q)
    &&& within(s, at)
    &&& table(w, q, s) is Err
}

/// Whether that is so of some that `assemble` may have made the plan of.
pub(super) open spec fn fails_below<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    j: formal::Json,
    query: Query,
    w: World,
    at: Scope,
) -> bool {
    exists|of: Whole<'a, 's>, made: Made<'a, 's>, read: Read<'p>, q: means::Plan, s: Scope|
        #![trigger assembled_by(before, end, of, made, j, query, read), below_fails(of, w, at, q, s)]
        assembled_by(before, end, of, made, j, query, read) && below_fails(of, w, at, q, s)
}

/// What `assembled_by` and `source_feeds` say of what the plan was made of.
#[verifier::spinoff_prover]
proof fn lemma_plan_made<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    asked: Matched,
    read: Read<'p>,
    w: World,
    at: Scope,
)
    requires
        assembled_by(before, end, of, made, j, ctx.query, read),
        source_feeds(before, end, j, ctx, asked, w, at),
        made.grouped,
        of.tail.len() == 0,
        takes_none(j, ctx.query),
        counts_nothing(ctx.query) ==> of.counted.len() == 0,
    ensures
        super::whole::is_plan_of(of, made, j, ctx.query),
        super::query::has_joins(before, of, made, ctx.query, read),
        of.counted.len() == 0,
        is_fed_so(of, made, ctx, asked, w, at),
{
    hide(is_fed_so);
    hide(super::query::has_joins);
    assert(of.counted.len() == 0) by {
        if !drops_last(j) {
            lemma_counts_none(of, made, j);
        }
    }
}

/// What is asked of a plan, of its parts.
#[verifier::spinoff_prover]
proof fn lemma_plan_asked<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    query: Query,
    read: Read<'p>,
)
    requires
        super::whole::is_plan_of(of, made, j, query),
        super::query::has_joins(before, of, made, query, read),
        of.counted.len() == 0,
        are_lines(made.first, query.outcome@, true),
        timed_unsplit(made.first),
        !says_values(of.l, query),
    ensures
        plan_asked(before, of, made, j, query, read),
{
    hide(super::whole::is_plan_of);
    hide(super::query::has_joins);
    hide(are_lines);
    hide(timed_unsplit);
    hide(says_values);
}

/// Such a rule is one that `ruled::is_asked` is of.
#[verifier::spinoff_prover]
proof fn lemma_asked<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    read: Read<'p>,
    asked: Matched,
    w: World,
    at: Scope,
)
    requires
        plan_asked(before, of, made, j, ctx.query, read),
        query_asked(ctx, asked),
        is_new(before),
        zeros_typed(ctx),
        values_typed(ctx),
        w.env == ctx.base.env,
        of.then.session.large().len() == 0,
        is_fed_so(of, made, ctx, asked, w, at),
    ensures
        is_asked(before, of, made, j, ctx, read, asked, w, at),
{
    hide(plan_asked);
    hide(query_asked);
    hide(is_new);
    hide(zeros_typed);
    hide(values_typed);
    hide(is_fed_so);
}

/// The plan that `assemble` returns for an ordinary rule with a window, where it is no box, gives
/// rows that the meaning allows (`allowed::rows_allowed`), if it has a table.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_returned<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    asked: Matched,
    w: World,
    at: Scope,
    p: means::Plan,
)
    requires
// What `assemble` ensures.

        assembled(before, end, j, ctx.query),
        // The query, and the lowering before.
        is_ordinary_rule(ctx, asked),
        is_new(before),
        are_lines(before, ctx.query.outcome@, true),
        // The lowering that is left: no number of the query was too large for the module.
        end.session.large().len() == 0,
        // The plan.
        takes_none(j, ctx.query),
        says_plan(j, p),
        // The world.
        w.env == ctx.base.env,
        source_feeds(before, end, j, ctx, asked, w, at),
        // The events.
        zeros_typed(ctx),
        values_typed(ctx),
    ensures
        names_read(end, ctx.query),
        table(w, p, at) matches Ok(out) ==> exists|l: Lowering<'a, 's>| #[trigger]
            reads_as(l, end) && rows_allowed(l, ctx, w, at, out),
        // The plan fails only where the rows that it reads do.
        table(w, p, at) is Err ==> fails_below(before, end, j, ctx.query, w, at),
{
    hide(is_asked);
    hide(names_stand_apart);
    hide(totals_alone);
    hide(source_feeds);
    hide(zeros_plain);
    hide(values_plain);
    let (of, made, read) = choose|of: Whole<'a, 's>, made: Made<'a, 's>, read: Read<'p>| #[trigger]
        assembled_by(before, end, of, made, j, ctx.query, read);
    lemma_left(before, end, of, made, j, ctx, asked, read);
    lemma_plan_made(before, end, of, made, j, ctx, asked, read, w, at);
    lemma_plan_asked(before, of, made, j, ctx.query, read);
    lemma_asked(before, of, made, j, ctx, read, asked, w, at);
    lemma_asked_groups(before, of, made, j, ctx, read, asked, w, at);
    let (q, s) = lemma_rule_gives(before, of, made, j, ctx, read, asked, w, at, p);
    if let Ok(out) = table(w, p, at) {
        assert(table(w, q, s) is Ok);
        assert(reads_as(made.last, end));
        assert(rows_allowed(made.last, ctx, w, at, out));
    } else {
        assert(below_fails(of, w, at, q, s));
    }
}

// ---- Without `match`
/// What is asked of the query and of the pages it is read by: a rule without `match`, whose lines
/// are of the kinds that are proved, whose `outcome` has no aggregate alone, whose `condition`
/// asks for an event of each variable, and of whose events no two detections are the same (as where
/// no field that it reads has several values).
pub(super) open spec fn is_ordinary_events_rule(ctx: Pages) -> bool {
    &&& plain_rule(ctx)
    &&& plain_query(ctx)
    &&& first_is_free(ctx)
    &&& aggregates_alone(ctx.query)
    &&& may_lack(ctx.query) == Set::<Text>::empty()
    &&& asks_each(ctx.query)
    &&& groups_read(ctx.query).len() == 0
    &&& ordinary_lines(ctx.query)
    &&& starts_plainly(ctx.query)
    &&& joins_some(ctx.query)
    &&& names_plain(ctx.query)
    &&& lists_plain(ctx.query)
    &&& lines_covered(ctx.query.condition@)
    &&& ctx.query.matched@.len() == 0
    &&& in_turn(ctx.query.outcome@, 0)
    &&& all_alone(ctx)
}

/// Whether the plan was made without a `group`, and with nothing counted behind `condition`: what
/// is not proved of the code for a rule without `match`.
pub(super) open spec fn is_made_ungrouped<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    query: Query,
    read: Read<'p>,
) -> bool {
    &&& assembled_by(before, end, of, made, j, query, read)
    &&& !made.grouped
    &&& made.last.counts@.len() == 0
}

/// `query::assembled`, of a plan that was made so.
pub(super) open spec fn assembled_ungrouped<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    j: formal::Json,
    query: Query,
) -> bool {
    exists|of: Whole<'a, 's>, made: Made<'a, 's>, read: Read<'p>| #[trigger]
        is_made_ungrouped(before, end, of, made, j, query, read)
}

/// The one premise of the source, as [`source_feeds`] (`ruled::is_fed_all_so`).
pub(super) open spec fn source_feeds_events<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    w: World,
    at: Scope,
) -> bool {
    forall|of: Whole<'a, 's>, made: Made<'a, 's>, read: Read<'p>| #[trigger]
        is_made_ungrouped(before, end, of, made, j, ctx.query, read) ==> is_fed_all_so(
            of,
            made,
            ctx,
            w,
            at,
        )
}

/// Whether some rows are those of the detections of a rule without `match`, read by a lowering
/// that reads the columns as the one that is left: one for each detection for which `condition` is
/// met, or, where an event may be copied (`once`), one for each choice of the events' ids. Unless
/// two detections have the same ids they are rows that the meaning allows.
pub(super) open spec fn detections_of(
    l: Lowering,
    end: Lowering,
    once: Option<Seq<int>>,
    ctx: Pages,
    w: World,
    at: Scope,
    out: Table,
) -> bool {
    &&& reads_as(l, end)
    &&& once is Some == (!l.search && has_copies(l))
    &&& once matches Some(ids) ==> exists|step: After| #[trigger] are_kept_ids(l, step, ids)
    &&& exists|groups: Seq<Group>| #[trigger]
        are_groups_of(ctx, groups) && are_events_of(l, ctx, once, w, at, groups, out)
    &&& (once matches Some(ids) ==> ids_apart(l, ctx, ids)) ==> events_allowed(l, ctx, w, at, out)
}

/// The plan that `assemble` returns for an ordinary rule without `match` gives the rows of its
/// detections ([`detections_of`]), if it has a table.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_returned_events<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    w: World,
    at: Scope,
    p: means::Plan,
)
    requires
// What `assemble` ensures, and what is not proved of it.

        assembled_ungrouped(before, end, j, ctx.query),
        // The query and the lowering before.
        is_ordinary_events_rule(ctx),
        is_new(before),
        are_lines(before, ctx.query.outcome@, false),
        // The lowering that is left: no number of the query was too large for the module.
        end.session.large().len() == 0,
        // The plan.
        says_plan(j, p),
        // The world.
        source_feeds_events(before, end, j, ctx, w, at),
    ensures
        names_read(end, ctx.query),
        table(w, p, at) matches Ok(out) ==> exists|l: Lowering<'a, 's>, once: Option<Seq<int>>|
         #[trigger]
            detections_of(l, end, once, ctx, w, at, out),
{
    let query = ctx.query;
    let (of, made, read) = choose|of: Whole<'a, 's>, made: Made<'a, 's>, read: Read<'p>| #[trigger]
        is_made_ungrouped(before, end, of, made, j, query, read);
    let (first, then) = choose|first: Lowering, then: Lowering| #[trigger]
        read_by(before, first, then, query, made.first, read);
    lemma_starts(before, first, then, query, made.first, read);
    lemma_names_read(before, first, then, query, made.first, read);
    assert(made.window is None);
    assert(is_fed_all_so(of, made, ctx, w, at));
    assert(is_asked_all(before, of, made, j, ctx, read, w, at));
    let (q, s, once) = lemma_rule_events(before, of, made, j, ctx, read, w, at, p);
    lemma_end_names(before, end, of, made, j, query, read);
    if let Ok(out) = table(w, p, at) {
        assert(table(w, q, s) is Ok);
        assert(end == (Lowering { session: end.session, ..of.l }));
        assert(reads_as(of.l, end));
        if once matches Some(ids) {
            assert(are_kept_ids(of.l, of.steps[0].0, once->0));
        }
        assert(detections_of(of.l, end, once, ctx, w, at, out));
    }
}

} // verus!
