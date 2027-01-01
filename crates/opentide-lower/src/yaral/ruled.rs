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
//! rows have the same events (`entire::all_alone`), and no count (`#e`) in `condition`. It is of the
//! plan that is returned, and where the ids of the events tell the detections apart its rows are ones
//! that the meaning allows (`allowed::events_allowed`).
//!
//! [`lemma_rule_gives`] says it of the plan that is returned, in the meaning's own word: its rows
//! are ones that `after::gives` allows (`yaral::allowed`), where no count (`#e`) stands in
//! `condition`. That is asked of what the lowering made (`of.counted`), not of the query.
//!
//! A rule with one event variable has no join: its rows are those of its one input, with no name
//! before their columns. All three theorems hold of it too, by `yaral::single`, where its events
//! have a time if it has a window ([`is_fed_lone`]).
//!
//! That the window of `match` is lowered and is no box is proved (`Lowering::keeps_windows`), for a
//! tumbling or hopping window of some seconds.
//!
//! The premises here are of the states of the lowering that `assemble` says there are
//! (`query::assembled`), and alone say nothing of the plan that it returns: `yaral::returned` has the
//! theorem that asks nothing of them.
//!
//! What stays a premise is of two kinds. Of the code: that the lowering's inputs have a time and
//! none is a stage's rows (`clauses::timed_unsplit`: a query of one stage that reads events), that
//! a query without `match` does not group (`!made.grouped`, by `Lowering::aggregates`), neither of
//! which is proved, that the lowering is a new one ([`is_new`]), that no thing of `match` is one
//! for which the joined rows are tested (`whole::says_values`), that the filters of the zero values are the right ones
//! (`ordinary::zeros_right`), and that the columns of the placeholders have a value on each row
//! (`handing::has_values`). Of the world ([`is_fed`], [`is_grouped`]): what the source gives,
//! how large it is, and the types of the fields.
//!
//! What was one and is proved: no event is taken for one that may be absent where `condition` asks
//! for one of each variable (`started::asks_each`, asked of the query), no box for windows without events stands beside the groups of a
//! rule that asks for an event (`exists::denies_none`, asked of tumbling windows alone), the columns of an input are of the
//! placeholders that its lines give it, and no line gives one to two inputs; the lowering finds the
//! inputs of the query and tells them apart by their names, its joins are plain, and it groups
//! (`yaral::started`, which says what it asks of the names of the query).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value};
use opentide_yaral::reading::{Part, Query, Window as Matched};
use vstd::prelude::*;

use super::Lowering;
use super::absently::lemma_whole_over;
use super::allowed::{
    aggregates_alone, events_allowed, first_is_free, ids_apart, lemma_events_allowed,
    lemma_rows_allowed, plain_rule, rows_allowed,
};
use super::by_window::all_panes;
use super::chosen::all_picks;
use super::clauses::{lowers_window, timed_unsplit};
use super::conditions::{are_conditions, ctx_above, lines_covered};
use super::entire::{
    all_alone, are_groups_of, are_rows_of, events_read, gives_detections, group_reads,
    joins_all_right, joins_right, lemma_query_events, lemma_query_windows, own_in,
};
use super::event_row::lines_leave_room;
use super::exists::denies_none;
use super::fed::{
    Fed, feeds, input_right, lemma_source_stored, names_right, own_of_feds, source_right,
    source_stored,
};
use super::fits::proved_in;
use super::group_row::{comes_before, in_turn};
use super::grouped::Aim;
use super::grouping::{are_keys, are_said};
use super::handing::{has_values, is_put, lemma_given_apart, lemma_put_placed};
use super::joint::named_apart;
use super::kept_once::are_kept_ids;
use super::lines::{Steps, are_lines, columns_of, steps_through};
use super::linked::{Chained, Said, all_told, given_apart, held_of, inputs_at, placed};
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{Ctx as Pages, Member, Picks};
use super::meaning::stages::groups::{Group, Span, keeps, spans_of, window_of};
use super::meaning::stages::reads::{match_by, variables};
use super::members::{options_of, row_of_member};
use super::ordinary::{
    Made as Lines, inputs_right, lines_ready, made_right, ordinary_lines, paned_else, rows_fit,
    zeros_right,
};
use super::paired::{spine, vars_of};
use super::plans::{are_behind, are_steps, has_copies};
use super::query::{Read, Window, has_joins};
use super::row_keys::{
    is_of_some, lemma_group_reads, lemma_keys_first, lemma_windows_alike, read_members,
    totals_read, values_of, windows_alike,
};
use super::single::{
    lemma_lone_events, lemma_lone_windows, lone_all_given, lone_all_own, lone_given, lone_in,
    lone_lines,
};
use super::spans::Lie;
use super::started::{
    asks_each, is_new, joins_some, lemma_groups, lemma_named_apart, names_apart, names_plain,
    starts_plainly,
};
use super::stood::{all_given, plain_lines, plain_query};
use super::tail::After;
use super::tied::{
    are_chained, are_named, are_tied, fed_with, feds_made, lemma_feds_made, lemma_query_made,
    lemma_rows_read,
};
use super::whole::{Joining, Made, Whole, are_events_of, is_plan_of, joins_plainly, says_values};
use super::windowed::any_row;
use super::zero::zeros_listed;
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

/// Whether that is what the source gives for the joins of a query, or for its one input.
pub(super) open spec fn is_fed(
    f: Given,
    ctx: Pages,
    w: World,
    asked: Matched,
    window: Window,
    lines: Lines,
    join: Joining,
) -> bool {
    if join.links.len() == 1 {
        is_fed_lone(f, ctx, w, asked, window, lines, join)
    } else {
        is_fed_joined(f, ctx, w, asked, window, lines, join)
    }
}

/// What is asked of each input beside its lines, as `ordinary::inputs_right`, with the source of an
/// input of events asked of the world's own table (`fed::source_stored`).
pub(super) open spec fn inputs_stored(
    m: Lines,
    l: Lowering,
    ctx: Pages,
    keep: spec_fn(Text, Source) -> bool,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
) -> bool {
    forall|a: int|
        0 <= a < feds.len() ==> {
            let (i, f) = (chain[a].0 as int, #[trigger] feds[a]);
            &&& source_stored(l, i, ctx, keep, vars[a], f)
            &&& input_right(ctx, vars[a], f.reads)
            &&& names_right(f)
            &&& rows_fit(m, ctx, i, f.reads)
            &&& lines_ready(m, ctx, i, f.reads)
        }
}

/// So what is asked of the inputs holds.
proof fn lemma_inputs_stored(
    m: Lines,
    l: Lowering,
    ctx: Pages,
    keep: spec_fn(Text, Source) -> bool,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
)
    requires
        inputs_stored(m, l, ctx, keep, chain, vars, feds),
    ensures
        inputs_right(m, ctx, keep, chain, vars, feds),
{
    hide(source_stored);
    hide(source_right);
    hide(input_right);
    hide(names_right);
    hide(rows_fit);
    hide(lines_ready);
    assert forall|a: int| 0 <= a < feds.len() implies {
        let (i, f) = (chain[a].0 as int, #[trigger] feds[a]);
        source_right(ctx, keep, vars[a], f.reads, f.base)
    } by {
        lemma_source_stored(l, chain[a].0 as int, ctx, keep, vars[a], feds[a]);
    }
}

/// What the lines of one input are given of the world.
pub(super) open spec fn lines_fed(
    f: Given,
    ctx: Pages,
    keep: spec_fn(Text, Source) -> bool,
    lines: Lines,
    join: Joining,
) -> bool {
    let vars = vars_of(join.links);
    let feds = feds_made(lines, ctx, join, f.given);
    &&& f.given.len() == join.chain.len()
    &&& forall|a: int| 0 <= a < feds.len() ==> has_values(#[trigger] feds[a])
    &&& zeros_right(lines, ctx, join.chain, vars, feds, f.zeros)
    &&& inputs_stored(lines, join.l, ctx, keep, join.chain, vars, feds)
    &&& vars.to_set() == variables(ctx.query).to_set()
}

/// Whether that is what the source gives for the one input of a query, whose events have a time.
pub(super) open spec fn is_fed_lone(
    f: Given,
    ctx: Pages,
    w: World,
    asked: Matched,
    window: Window,
    lines: Lines,
    join: Joining,
) -> bool {
    let feds = feds_made(lines, ctx, join, f.given);
    &&& lines_fed(f, ctx, any_row(), lines, join)
    &&& lone_given(window, vars_of(join.links), w, f.s, ctx, asked, f.lie, join.links[0].plan, feds)
}

/// Which joined rows are those of a member in a window: by the columns of each input under its
/// variable's name, or of the one input as they are.
pub(super) open spec fn own_of(f: Given, ctx: Pages, lines: Lines, join: Joining) -> spec_fn(
    Option<Span>,
) -> spec_fn(Tuple, Member) -> bool {
    let feds = feds_made(lines, ctx, join, f.given);
    if join.links.len() == 1 {
        lone_in(ctx, vars_of(join.links), feds[0], f.lie)
    } else {
        own_in(ctx, vars_of(join.links), feds, f.panes)
    }
}

/// Whether that is what the source gives for the joins of several inputs.
pub(super) open spec fn is_fed_joined(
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
    &&& forall|a: int| 0 <= a < feds.len() ==> has_values(#[trigger] feds[a])
    &&& zeros_right(lines, ctx, join.chain, vars, feds, f.zeros)
    &&& forall|sp: Span, q: Picks|
        #![trigger spans_of(ctx, asked).contains(sp), all_given(ctx, q)]
        spans_of(ctx, asked).contains(sp) && all_picks(
            vars,
            options_of(ctx, keeps(ctx, Some(sp))),
        ).contains(q) ==> all_given(ctx, q)
    &&& vars.to_set() == variables(ctx.query).to_set()
    &&& inputs_stored(lines, join.l, ctx, any_row(), join.chain, vars, feds)
    &&& paned_else(join.l, join.chain, window, w, f.s, ctx, asked, f.lie, join.links, feds, f.panes)
    &&& f.x.held == held_of(join.l, feds)
    &&& given_apart(join.l) && named_apart(inputs_at(join.l, join.chain)) ==> all_told(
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
}

/// Whether each joined row reads what the pages ask of its events (`row_keys::reads_member`), and the
/// aggregates read what the pages read of the events (`row_keys::totals_read`). That the keys do is
/// then proved (`entire::group_reads`, [`lemma_grouped_so`]).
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
    &&& read_members(
        Lowering { rows: false, ..made.first },
        of.l,
        of.bounds->0,
        ctx,
        w,
        at,
        own_of(f, ctx, lines, join),
    )
    &&& forall|by: Seq<(String, Term)>| #[trigger]
        are_keys(of.l, made.keys, of.bounds, by) && are_said(by) ==> totals_read(
            steps,
            made.last,
            ctx,
            g.m,
            w,
            at,
            by,
            made.outcomes.aggregates@ + of.counts,
            g.aims,
            own_of(f, ctx, lines, join),
        )
}

/// So the `group` reads what the pages read of the events.
#[verifier::spinoff_prover]
proof fn lemma_grouped_so<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    read: Read<'p>,
    asked: Matched,
    w: World,
    at: Scope,
    steps: Steps<'a, 's>,
    lines: Lines<'a, 's, 'p>,
    join: Joining<'a, 's, 'p>,
    f: Given,
    g: Grouped,
)
    requires
        is_asked(before, of, made, j, ctx, read, asked, w, at),
        is_grouped(g, f, ctx, w, at, of, made, steps, lines, join),
    ensures
        forall|by: Seq<(String, Term)>| #[trigger]
            are_keys(of.l, made.keys, of.bounds, by) && are_said(by) ==> group_reads(
                steps,
                made.last,
                ctx,
                g.m,
                w,
                at,
                by,
                made.outcomes.aggregates@ + of.counts,
                g.aims,
                own_of(f, ctx, lines, join),
                values_of(ctx, own_of(f, ctx, lines, join)),
                is_of_some(ctx, own_of(f, ctx, lines, join)),
            ),
{
    hide(are_keys);
    hide(are_said);
    hide(totals_read);
    hide(group_reads);
    hide(read_members);
    hide(windows_alike);
    hide(own_of);
    hide(is_fed_so);
    hide(super::row_keys::keys_first);
    lemma_asked_window(before, of, made, j, ctx, read, asked, w, at);
    lemma_groups(before, ctx.query, made.first, read);
    lemma_keys_first(before, ctx.query, made.first, read);
    lemma_windows_alike(ctx);
    let own = own_of(f, ctx, lines, join);
    let l = Lowering { rows: false, ..made.first };
    let all = made.outcomes.aggregates@ + of.counts;
    assert forall|by: Seq<(String, Term)>| #[trigger]
        are_keys(of.l, made.keys, of.bounds, by) && are_said(by) implies group_reads(
        steps,
        made.last,
        ctx,
        g.m,
        w,
        at,
        by,
        all,
        g.aims,
        own,
        values_of(ctx, own),
        is_of_some(ctx, own),
    ) by {
        lemma_group_reads(
            steps,
            l,
            of.l,
            made.last,
            of.bounds->0,
            ctx,
            g.m,
            w,
            at,
            made.keys,
            by,
            all,
            g.aims,
            own,
        );
    }
}

/// Each input has a placeholder by a line of its own, as the lines of the query are.
#[verifier::spinoff_prover]
proof fn lemma_apart(query: Query, lines: Lines, l: Lowering)
    requires
        made_right(lines, query),
        plain_lines(query),
        l.placeholders == lines.mid.placeholders,
    ensures
        given_apart(l),
{
    lemma_given_apart(
        lines.was,
        lines.mid,
        lines.is,
        l,
        query,
        lines.lines,
        lines.at,
        lines.used,
        lines.none,
        lines.had,
        lines.sides,
        lines.steps,
        lines.by,
    );
}

/// The inputs of the joins are told apart by their names.
#[verifier::spinoff_prover]
proof fn lemma_names(query: Query, lines: Lines, join: Joining)
    requires
        are_named(lines, join, query),
        are_chained(lines, join),
        1 < join.links.len(),
        names_plain(query),
    ensures
        named_apart(inputs_at(join.l, join.chain)),
{
    lemma_named_apart(query, lines.was.inputs@, join.l, join.chain);
}

/// The columns of the inputs are of the placeholders that their lines give.
#[verifier::spinoff_prover]
proof fn lemma_all_placed(ctx: Pages, lines: Lines, join: Joining, given: Seq<Fed>)
    requires
        made_right(lines, ctx.query),
        are_chained(lines, join),
        given.len() == join.chain.len(),
        forall|a: int|
            0 <= a < given.len() ==> has_values(#[trigger] feds_made(lines, ctx, join, given)[a]),
    ensures
        forall|a: int|
            0 <= a < given.len() ==> placed(
                join.l,
                join.chain,
                a,
                #[trigger] feds_made(lines, ctx, join, given)[a],
            ),
{
    let feds = feds_made(lines, ctx, join, given);
    assert forall|a: int| 0 <= a < given.len() implies placed(
        join.l,
        join.chain,
        a,
        #[trigger] feds[a],
    ) by {
        let i = join.chain[a].0 as int;
        assert(feds[a] == fed_with(lines, join.l, ctx, i, given[a]));
        assert(lines.none.bound@[i]@.len() == 0);
        assert(is_put(join.l, join.chain, a, feds[a]));
        assert(lines.now.bound == lines.had.bound);
        lemma_put_placed(
            lines.was,
            lines.mid,
            lines.is,
            join.l,
            lines.lines,
            lines.none,
            lines.had,
            lines.sides,
            lines.steps,
            lines.by,
            join.chain,
            a,
            feds[a],
        );
    }
}

/// What the joins were made of.
#[verifier::spinoff_prover]
proof fn lemma_tied_joins(
    of: Whole,
    made: Made,
    query: Query,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
)
    requires
        are_tied(of, made, query, steps, parts, lines, join),
    ensures
        super::ordinary::made_right(lines, query),
        super::ordinary::finds_inputs(lines.was, query),
        lines.last == join.last,
        super::whole::linked_as(join.l, lines.last, made.window, join.chain, join.links),
        are_chained(lines, join),
        are_named(lines, join, query),
        0 < join.links.len(),
        join.chain.len() == join.links.len(),
        of.tail.len() == 0,
{
}

/// The inputs of the joins are told apart, and each has the columns and filters of its lines.
#[verifier::spinoff_prover]
proof fn lemma_all_joined(ctx: Pages, lines: Lines, join: Joining, given: Seq<Fed>)
    requires
        super::ordinary::made_right(lines, ctx.query),
        plain_lines(ctx.query),
        names_plain(ctx.query),
        are_chained(lines, join),
        1 < join.links.len(),
        are_named(lines, join, ctx.query),
        given.len() == join.chain.len(),
        forall|a: int|
            0 <= a < feds_made(lines, ctx, join, given).len() ==> has_values(
                #[trigger] feds_made(lines, ctx, join, given)[a],
            ),
    ensures
        given_apart(join.l),
        named_apart(inputs_at(join.l, join.chain)),
        super::ordinary::joins_all(
            lines,
            ctx,
            join.l,
            join.chain,
            vars_of(join.links),
            feds_made(lines, ctx, join, given),
        ),
{
    assert(join.l.placeholders == lines.mid.placeholders);
    assert(feds_made(lines, ctx, join, given).len() == given.len());
    lemma_apart(ctx.query, lines, join.l);
    lemma_names(ctx.query, lines, join);
    lemma_all_placed(ctx, lines, join, given);
    lemma_feds_made(ctx, lines, join, given);
}

/// The one input has the columns and filters of its lines.
#[verifier::spinoff_prover]
proof fn lemma_lone_joined(
    of: Whole,
    made: Made,
    steps: Steps,
    parts: Seq<Part>,
    f: Given,
    ctx: Pages,
    keep: spec_fn(Text, Source) -> bool,
    lines: Lines,
    join: Joining,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        join.links.len() == 1,
        lines_fed(f, ctx, keep, lines, join),
    ensures
        lone_lines(
            lines,
            join.l,
            join.chain,
            vars_of(join.links),
            ctx,
            keep,
            feds_made(lines, ctx, join, f.given),
            f.zeros,
        ),
        of.from == join.links[0].plan,
{
    lemma_tied_joins(of, made, ctx.query, steps, parts, lines, join);
    assert(feds_made(lines, ctx, join, f.given).len() == f.given.len());
    lemma_inputs_stored(
        lines,
        join.l,
        ctx,
        keep,
        join.chain,
        vars_of(join.links),
        feds_made(lines, ctx, join, f.given),
    );
    lemma_all_placed(ctx, lines, join, f.given);
    lemma_feds_made(ctx, lines, join, f.given);
}

/// So what `yaral::entire` asks of the joins holds of them.
#[verifier::spinoff_prover]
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
        plain_lines(ctx.query),
        names_plain(ctx.query),
        made.window == Some(window),
        super::joins::pivot_of(window.kind) is None,
        is_fed_joined(f, ctx, w, asked, window, lines, join),
        1 < join.links.len(),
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
    lemma_tied_joins(of, made, ctx.query, steps, parts, lines, join);
    lemma_inputs_stored(
        lines,
        join.l,
        ctx,
        any_row(),
        join.chain,
        vars_of(join.links),
        feds_made(lines, ctx, join, f.given),
    );
    lemma_all_joined(ctx, lines, join, f.given);
}

/// Where nothing stands over the rows, they are those of the plan that is returned.
proof fn lemma_no_steps(
    of: Whole,
    j: formal::Json,
    mid: formal::Json,
    steps: Seq<(After, ByteSpan)>,
)
    requires
        are_steps(of.then, steps, false, of.tail, of.counted),
        are_behind(j, mid, steps),
        of.tail.len() == 0,
        of.counted.len() == 0,
    ensures
        j == mid,
{
    let (kept, dropped) = choose|kept: Seq<(After, ByteSpan)>, dropped: Seq<(After, ByteSpan)>|
        steps == #[trigger] (kept + of.tail + dropped) && kept.len() == 0 && dropped.len() == 0;
    assert(steps.len() == 0);
}

/// Whether however the code joined the events, the source gives the joins their rows, and the group
/// reads of them what the pages read of the events.
pub(super) open spec fn is_fed_so<'a, 's, 'p>(
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    ctx: Pages,
    asked: Matched,
    w: World,
    at: Scope,
) -> bool {
    forall|
        steps: Steps<'a, 's>,
        parts: Seq<Part>,
        lines: Lines<'a, 's, 'p>,
        join: Joining<'a, 's, 'p>,
    | #[trigger]
        are_tied(of, made, ctx.query, steps, parts, lines, join) ==> exists|f: Given, g: Grouped|
         #[trigger]
            is_grouped(g, f, ctx, w, at, of, made, steps, lines, join) && is_fed(
                f,
                ctx,
                w,
                asked,
                made.window->0,
                lines,
                join,
            ) && within(at, f.s)
}

/// Whether an ordinary rule with a window is one of which the rows are proved: what `assemble`
/// gives of it, what its lines are, what stays asked of the lowering where its code is not proved,
/// and what the source gives.
pub(super) open spec fn is_asked<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    read: Read<'p>,
    asked: Matched,
    w: World,
    at: Scope,
) -> bool {
    // What `assemble` gives.
    &&& is_plan_of(of, made, j, ctx.query)
    &&& has_joins(before, of, made, ctx.query, read)
    // The query.
    &&& may_lack(ctx.query) == Set::<Text>::empty()
    &&& groups_read(ctx.query).len() == 0
    &&& plain_query(ctx)
    &&& ordinary_lines(ctx.query)
    &&& window_of(ctx.query) == Some(asked)
    &&& starts_plainly(ctx.query)
    &&& joins_some(ctx.query)
    &&& names_plain(ctx.query)
    &&& names_apart(ctx.query)
    &&& match_by(ctx.query).len() > 0
    &&& match_by(ctx.query)[0].is is Variable
    &&& are_lines(made.first, ctx.query.outcome@, true)
    &&& lines_covered(
        ctx.query.condition@,
    )
    // No block without events is a group: only a tumbling window has those.
    &&& asked.kind is Tumbling ==> denies_none(ctx.query)
    &&& asks_each(
        ctx.query,
    )
    // A window of `match` that is tumbling or hopping, and inputs with a time and no stage.
    &&& asked.kind is Tumbling || asked.kind is Hop
    &&& asked.seconds matches Some(n) && n > 0
    &&& timed_unsplit(made.first)
    &&& is_new(before)
    &&& !says_values(
        of.l,
        ctx.query,
    )
    // Left out: an entity's type in `match` (opentide#6023).
    &&& zeros_listed(made.last, ctx.query)
    // The world.
    &&& spans_of(ctx, asked).len() > 0
    &&& w.env == ctx.base.env
    &&& is_fed_so(of, made, ctx, asked, w, at)
}

/// What [`is_asked`] says of the query and of the world's environment.
#[verifier::spinoff_prover]
proof fn lemma_asked_lines<'a, 's, 'p>(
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
        is_asked(before, of, made, j, ctx, read, asked, w, at),
    ensures
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        plain_query(ctx),
        ordinary_lines(ctx.query),
        names_plain(ctx.query),
        window_of(ctx.query) == Some(asked),
        match_by(ctx.query).len() > 0,
        spans_of(ctx, asked).len() > 0,
        w.env == ctx.base.env,
        !(asked.kind is After) && !(asked.kind is Before),
{
}

/// The code made the plan of the lines of the query.
#[verifier::spinoff_prover]
proof fn lemma_asked_made<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    read: Read<'p>,
    asked: Matched,
    w: World,
    at: Scope,
) -> (r: (Steps<'a, 's>, Seq<Part>, Lines<'a, 's, 'p>, Joining<'a, 's, 'p>))
    requires
        is_asked(before, of, made, j, ctx, read, asked, w, at),
        made.grouped,
    ensures
        are_tied(of, made, ctx.query, r.0, r.1, r.2, r.3),
        joins_plainly(made.last, read.events, ctx.query, made.window),
{
    lemma_query_made(before, of, made, j, ctx.query, read)
}

/// What the world gives for what the code made.
#[verifier::spinoff_prover]
proof fn lemma_asked_given<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    read: Read<'p>,
    asked: Matched,
    w: World,
    at: Scope,
    steps: Steps<'a, 's>,
    parts: Seq<Part>,
    lines: Lines<'a, 's, 'p>,
    join: Joining<'a, 's, 'p>,
) -> (r: (Given, Grouped))
    requires
        is_asked(before, of, made, j, ctx, read, asked, w, at),
        are_tied(of, made, ctx.query, steps, parts, lines, join),
    ensures
        is_grouped(r.1, r.0, ctx, w, at, of, made, steps, lines, join),
        is_fed(r.0, ctx, w, asked, made.window->0, lines, join),
        within(at, r.0.s),
{
    assert(is_fed_so(of, made, ctx, asked, w, at));
    lemma_given_so(of, made, ctx, asked, w, at, steps, parts, lines, join)
}

/// The same of the premise alone.
#[verifier::spinoff_prover]
proof fn lemma_given_so<'a, 's, 'p>(
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    ctx: Pages,
    asked: Matched,
    w: World,
    at: Scope,
    steps: Steps<'a, 's>,
    parts: Seq<Part>,
    lines: Lines<'a, 's, 'p>,
    join: Joining<'a, 's, 'p>,
) -> (r: (Given, Grouped))
    requires
        is_fed_so(of, made, ctx, asked, w, at),
        are_tied(of, made, ctx.query, steps, parts, lines, join),
    ensures
        is_grouped(r.1, r.0, ctx, w, at, of, made, steps, lines, join),
        is_fed(r.0, ctx, w, asked, made.window->0, lines, join),
        within(at, r.0.s),
{
    let (f, g) = choose|f: Given, g: Grouped| #[trigger]
        is_grouped(g, f, ctx, w, at, of, made, steps, lines, join) && is_fed(
            f,
            ctx,
            w,
            asked,
            made.window->0,
            lines,
            join,
        ) && within(at, f.s);
    (f, g)
}

/// No box for the windows without events stands beside the rows of such a rule.
#[verifier::spinoff_prover]
proof fn lemma_asked_alone<'a, 's, 'p>(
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
        is_asked(before, of, made, j, ctx, read, asked, w, at),
        made.grouped,
        made.window matches Some(w) && w.kind is Tumbling ==> asked.kind is Tumbling,
    ensures
        !of.beside,
        super::whole::is_whole(of, j, Some(made.keys), made.window, made.outcomes, made.filters),
{
}

/// What the lowering made of the lines, where the query groups or not.
#[verifier::spinoff_prover]
proof fn lemma_tied_read<'a, 's, 'p>(
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    query: Query,
    steps: Steps<'a, 's>,
    parts: Seq<Part>,
    lines: Lines<'a, 's, 'p>,
    join: Joining<'a, 's, 'p>,
)
    requires
        are_tied(of, made, query, steps, parts, lines, join),
    ensures
        steps_through(steps, query.outcome@, made.by, made.grouped),
        proved_in(steps.at[0]),
        columns_of(made.outcomes) == steps.made[query.outcome@.len() as int],
        comes_before(steps.at[query.outcome@.len() as int], made.last),
        are_conditions(
            steps.at[query.outcome@.len() as int],
            made.last,
            ctx_above(made.grouped),
            made.filters,
            parts,
            query.condition@,
        ),
        spine(of.from, join.links, join.links.len() as int),
        0 < join.links.len(),
{
}

/// The rows of an ordinary rule with a window are those of its meaning.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_rule_rows<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    read: Read<'p>,
    asked: Matched,
    w: World,
    at: Scope,
    p: means::Plan,
) -> (r: (means::Plan, Scope, int))
    requires
        is_asked(before, of, made, j, ctx, read, asked, w, at),
        says_plan(of.mid, p),
    ensures
        are_behind(j, of.mid, of.steps),
        are_steps(of.then, of.steps, false, of.tail, of.counted),
        of.tail.len() == 0,
        says_plan(of.from, r.0),
        within(r.1, at),
        table(w, r.0, r.1) is Err ==> table(w, p, at) is Err,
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
    lemma_asked_lines(before, of, made, j, ctx, read, asked, w, at);
    lemma_asked_groups(before, of, made, j, ctx, read, asked, w, at);
    lemma_asked_alone(before, of, made, j, ctx, read, asked, w, at);
    let window = made.window->0;
    let (steps, parts, lines, join) = lemma_asked_made(
        before,
        of,
        made,
        j,
        ctx,
        read,
        asked,
        w,
        at,
    );
    let (f, g) = lemma_asked_given(
        before,
        of,
        made,
        j,
        ctx,
        read,
        asked,
        w,
        at,
        steps,
        parts,
        lines,
        join,
    );
    lemma_grouped_so(before, of, made, j, ctx, read, asked, w, at, steps, lines, join, f, g);
    let own = own_of(f, ctx, lines, join);
    let (values, good) = (values_of(ctx, own), is_of_some(ctx, own));
    assert(super::joins::pivot_of(window.kind) is None);
    assert(plain_lines(ctx.query));
    let feds = feds_made(lines, ctx, join, f.given);
    lemma_tied_read(of, made, ctx.query, steps, parts, lines, join);
    if join.links.len() == 1 {
        lemma_lone_joined(of, made, steps, parts, f, ctx, any_row(), lines, join);
        let vars = vars_of(join.links);
        let r = lemma_lone_windows(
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
            vars,
            f.s,
            asked,
            f.lie,
            feds,
            f.zeros,
            values,
            good,
            p,
            at,
        );
        return (r.0, r.1, g.m);
    }
    lemma_joins_fed(of, made, steps, parts, f, ctx, w, asked, window, lines, join);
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
        values,
        good,
        p,
        at,
    );
    (r.0, r.1, g.m)
}

/// A query whose `match` lists a placeholder groups, by the window that it says.
#[verifier::spinoff_prover]
proof fn lemma_asked_window<'a, 's, 'p>(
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
        is_asked(before, of, made, j, ctx, read, asked, w, at),
    ensures
        made.grouped,
        made.window is Some,
        made.window matches Some(w) && w.kind is Tumbling ==> asked.kind is Tumbling,
{
    assert(lowers_window(ctx.query));
    lemma_groups(before, ctx.query, made.first, read);
}

/// A query whose `match` lists a placeholder groups, and no later stage stands on it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_asked_groups<'a, 's, 'p>(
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
        is_asked(before, of, made, j, ctx, read, asked, w, at),
    ensures
        made.grouped,
        made.window is Some,
        of.tail.len() == 0,
        made.window matches Some(w) && w.kind is Tumbling ==> asked.kind is Tumbling,
        super::whole::is_whole(of, j, Some(made.keys), made.window, made.outcomes, made.filters),
{
    lemma_asked_window(before, of, made, j, ctx, read, asked, w, at);
    lemma_asked_alone(before, of, made, j, ctx, read, asked, w, at);
    let (steps, parts, lines, join) = lemma_asked_made(
        before,
        of,
        made,
        j,
        ctx,
        read,
        asked,
        w,
        at,
    );
    lemma_tied_joins(of, made, ctx.query, steps, parts, lines, join);
}

/// The plan that is returned for an ordinary rule with a window has rows that the meaning allows
/// (`after::gives`, which is `after::rule_gives` of a rule), where its `condition` counts no events
/// (`#e`), so that no count is to be taken away from them.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_rule_gives<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    read: Read<'p>,
    asked: Matched,
    w: World,
    at: Scope,
    p: means::Plan,
) -> (r: (means::Plan, Scope))
    requires
        is_asked(before, of, made, j, ctx, read, asked, w, at),
        of.counted.len() == 0,
        plain_rule(ctx),
        aggregates_alone(ctx.query),
        first_is_free(ctx),
        says_plan(j, p),
    ensures
        says_plan(of.from, r.0),
        within(r.1, at),
        table(w, r.0, r.1) is Err ==> table(w, p, at) is Err,
        table(w, r.0, r.1) is Ok ==> (table(w, p, at) matches Ok(out) && rows_allowed(
            made.last,
            ctx,
            w,
            at,
            out,
        )),
{
    lemma_asked_groups(before, of, made, j, ctx, read, asked, w, at);
    lemma_whole_over(of, j, made.keys, made.window, made.outcomes, made.filters);
    lemma_no_steps(of, j, of.mid, of.steps);
    let r = lemma_rule_rows(before, of, made, j, ctx, read, asked, w, at, p);
    if table(w, r.0, r.1) is Ok {
        lemma_rows_allowed(made.last, ctx, r.2, w, at, table(w, p, at)->Ok_0);
    }
    (r.0, r.1)
}

// ---- Without `match`
/// Which joined rows are those of a member in a query without `match`, as [`own_of`].
pub(super) open spec fn own_all_of(f: Given, ctx: Pages, lines: Lines, join: Joining) -> spec_fn(
    Tuple,
    Member,
) -> bool {
    let feds = feds_made(lines, ctx, join, f.given);
    let vars = vars_of(join.links);
    if join.links.len() == 1 {
        row_of_member(ctx, vars, lone_all_own(feds[0]))
    } else {
        row_of_member(ctx, vars, own_of_feds(feds))
    }
}

/// Whether that is what the source gives for the joins of a query without `match`, or for its one
/// input, and what stands over them reads on each row what the pages read of its events.
#[verifier::opaque]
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
    let feds = feds_made(lines, ctx, join, f.given);
    &&& lines_fed(f, ctx, keeps(ctx, None), lines, join)
    &&& if join.links.len() == 1 {
        lone_all_given(vars_of(join.links), w, f.s, ctx, join.links[0].plan, feds)
    } else {
        is_fed_each(f, ctx, w, lines, join)
    }
    &&& lines_leave_room(steps, ctx.query.outcome@, of.l)
    &&& forall|once: Option<Seq<int>>| #[trigger]
        events_read(steps, of.l, ctx, w, at, once, own_all_of(f, ctx, lines, join))
    &&& within(at, f.s)
}

/// What is asked of several inputs and of their joins there.
pub(super) open spec fn is_fed_each(
    f: Given,
    ctx: Pages,
    w: World,
    lines: Lines,
    join: Joining,
) -> bool {
    let vars = vars_of(join.links);
    let feds = feds_made(lines, ctx, join, f.given);
    &&& forall|q: Picks| #[trigger]
        all_picks(vars, options_of(ctx, keeps(ctx, None))).contains(q) ==> all_given(ctx, q)
    &&& forall|i: int|
        0 <= i < join.links.len() ==> feeds(#[trigger] feds[i], join.links[i].plan)
            && feds[i].reads.world == w && feds[i].reads.at == f.s
    &&& f.x.held == held_of(join.l, feds)
    &&& given_apart(join.l) && named_apart(inputs_at(join.l, join.chain)) ==> all_told(
        join.l,
        lines.last,
        None,
        join.chain,
        vars,
        w,
        f.s,
        own_of_feds(feds),
        f.x,
    )
}

/// So what `yaral::entire` asks of the joins holds of them.
#[verifier::spinoff_prover]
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
        plain_lines(ctx.query),
        names_plain(ctx.query),
        made.window is None,
        is_fed_all(f, ctx, w, at, of, steps, lines, join),
        1 < join.links.len(),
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
    reveal(is_fed_all);
    lemma_tied_joins(of, made, ctx.query, steps, parts, lines, join);
    lemma_inputs_stored(
        lines,
        join.l,
        ctx,
        keeps(ctx, None),
        join.chain,
        vars_of(join.links),
        feds_made(lines, ctx, join, f.given),
    );
    lemma_all_joined(ctx, lines, join, f.given);
}

/// Whether however the code joined the events of a query without `match`, the source gives the joins
/// their rows, and what stands over them reads what the pages read.
pub(super) open spec fn is_fed_all_so<'a, 's, 'p>(
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    ctx: Pages,
    w: World,
    at: Scope,
) -> bool {
    forall|
        steps: Steps<'a, 's>,
        parts: Seq<Part>,
        lines: Lines<'a, 's, 'p>,
        join: Joining<'a, 's, 'p>,
    | #[trigger]
        are_tied(of, made, ctx.query, steps, parts, lines, join) ==> exists|f: Given| #[trigger]
            is_fed_all(f, ctx, w, at, of, steps, lines, join)
}

/// Whether an ordinary rule without `match` is one of which the rows are proved, as [`is_asked`].
pub(super) open spec fn is_asked_all<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    read: Read<'p>,
    w: World,
    at: Scope,
) -> bool {
    // What `assemble` gives.
    &&& is_plan_of(of, made, j, ctx.query)
    &&& has_joins(before, of, made, ctx.query, read)
    // The query.
    &&& may_lack(ctx.query) == Set::<Text>::empty()
    &&& groups_read(ctx.query).len() == 0
    &&& plain_query(ctx)
    &&& ordinary_lines(ctx.query)
    &&& window_of(ctx.query) is None
    &&& in_turn(ctx.query.outcome@, 0)
    &&& are_lines(made.first, ctx.query.outcome@, false)
    &&& lines_covered(ctx.query.condition@)
    &&& asks_each(
        ctx.query,
    )
    // The lowering, where its code is not proved.
    &&& joins_some(ctx.query)
    &&& names_plain(ctx.query)
    &&& !made.grouped
    &&& made.window is None
    &&& made.last.counts@.len() == 0
    &&& is_new(before)
    &&& starts_plainly(ctx.query)
    // The world.
    &&& all_alone(ctx)
    &&& is_fed_all_so(of, made, ctx, w, at)
}

/// What [`is_asked_all`] says of the query.
#[verifier::spinoff_prover]
proof fn lemma_all_lines<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    read: Read<'p>,
    w: World,
    at: Scope,
)
    requires
        is_asked_all(before, of, made, j, ctx, read, w, at),
    ensures
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        plain_query(ctx),
        ordinary_lines(ctx.query),
        names_plain(ctx.query),
        window_of(ctx.query) is None,
        in_turn(ctx.query.outcome@, 0),
        all_alone(ctx),
        !made.grouped,
        made.window is None,
        made.last.counts@.len() == 0,
        is_fed_all_so(of, made, ctx, w, at),
{
}

/// The code made the plan of the lines of the query.
#[verifier::spinoff_prover]
proof fn lemma_all_made<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    read: Read<'p>,
    w: World,
    at: Scope,
) -> (r: (Steps<'a, 's>, Seq<Part>, Lines<'a, 's, 'p>, Joining<'a, 's, 'p>))
    requires
        is_asked_all(before, of, made, j, ctx, read, w, at),
    ensures
        are_tied(of, made, ctx.query, r.0, r.1, r.2, r.3),
{
    lemma_query_made(before, of, made, j, ctx.query, read)
}

/// What the world gives for what the code made.
#[verifier::spinoff_prover]
proof fn lemma_all_given<'a, 's, 'p>(
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    ctx: Pages,
    w: World,
    at: Scope,
    steps: Steps<'a, 's>,
    parts: Seq<Part>,
    lines: Lines<'a, 's, 'p>,
    join: Joining<'a, 's, 'p>,
) -> (f: Given)
    requires
        is_fed_all_so(of, made, ctx, w, at),
        are_tied(of, made, ctx.query, steps, parts, lines, join),
    ensures
        is_fed_all(f, ctx, w, at, of, steps, lines, join),
{
    choose|f: Given| #[trigger] is_fed_all(f, ctx, w, at, of, steps, lines, join)
}

/// What stands over the joined rows, as the source gives it.
#[verifier::spinoff_prover]
proof fn lemma_joined_read(
    f: Given,
    ctx: Pages,
    w: World,
    at: Scope,
    of: Whole,
    steps: Steps,
    lines: Lines,
    join: Joining,
)
    requires
        is_fed_all(f, ctx, w, at, of, steps, lines, join),
        1 < join.links.len(),
    ensures
        lines_leave_room(steps, ctx.query.outcome@, of.l),
        forall|once: Option<Seq<int>>| #[trigger]
            events_read(
                steps,
                of.l,
                ctx,
                w,
                at,
                once,
                row_of_member(
                    ctx,
                    vars_of(join.links),
                    own_of_feds(feds_made(lines, ctx, join, f.given)),
                ),
            ),
        within(at, f.s),
{
    reveal(is_fed_all);
    let feds = feds_made(lines, ctx, join, f.given);
    let own = row_of_member(ctx, vars_of(join.links), own_of_feds(feds));
    let all = own_all_of(f, ctx, lines, join);
    assert(all == own);
    assert forall|once: Option<Seq<int>>| #[trigger]
        events_read(steps, of.l, ctx, w, at, once, own) by {
        assert(events_read(steps, of.l, ctx, w, at, once, all));
    }
}

/// What stands over the rows of one input, and what those are, as the source gives it.
#[verifier::spinoff_prover]
proof fn lemma_lone_read(
    f: Given,
    ctx: Pages,
    w: World,
    at: Scope,
    of: Whole,
    steps: Steps,
    lines: Lines,
    join: Joining,
)
    requires
        is_fed_all(f, ctx, w, at, of, steps, lines, join),
        join.links.len() == 1,
    ensures
        lines_leave_room(steps, ctx.query.outcome@, of.l),
        forall|once: Option<Seq<int>>| #[trigger]
            events_read(
                steps,
                of.l,
                ctx,
                w,
                at,
                once,
                row_of_member(
                    ctx,
                    vars_of(join.links),
                    lone_all_own(feds_made(lines, ctx, join, f.given)[0]),
                ),
            ),
        within(at, f.s),
        lines_fed(f, ctx, keeps(ctx, None), lines, join),
        lone_all_given(
            vars_of(join.links),
            w,
            f.s,
            ctx,
            join.links[0].plan,
            feds_made(lines, ctx, join, f.given),
        ),
{
    reveal(is_fed_all);
    let feds = feds_made(lines, ctx, join, f.given);
    let own = row_of_member(ctx, vars_of(join.links), lone_all_own(feds[0]));
    let all = own_all_of(f, ctx, lines, join);
    assert(all == own);
    assert forall|once: Option<Seq<int>>| #[trigger]
        events_read(steps, of.l, ctx, w, at, once, own) by {
        assert(events_read(steps, of.l, ctx, w, at, once, all));
    }
}

/// The plan without `match` is its joined rows with the steps over them, and no column of a count.
#[verifier::spinoff_prover]
proof fn lemma_all_whole<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    read: Read<'p>,
    w: World,
    at: Scope,
)
    requires
        is_asked_all(before, of, made, j, ctx, read, w, at),
    ensures
        !of.beside,
        of.counted.len() == 0,
        super::whole::is_whole(of, j, None, None, made.outcomes, made.filters),
{
    assert(!of.beside && of.counted.len() == 0);
}

/// The same of one event variable.
#[verifier::spinoff_prover]
proof fn lemma_lone_detections<'a, 's, 'p>(
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    w: World,
    at: Scope,
    steps: Steps<'a, 's>,
    parts: Seq<Part>,
    lines: Lines<'a, 's, 'p>,
    join: Joining<'a, 's, 'p>,
    f: Given,
) -> (r: (formal::Json, Seq<(After, ByteSpan)>, Option<Seq<int>>))
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        plain_query(ctx),
        ordinary_lines(ctx.query),
        names_plain(ctx.query),
        window_of(ctx.query) is None,
        in_turn(ctx.query.outcome@, 0),
        all_alone(ctx),
        !made.grouped,
        made.window is None,
        made.last.counts@.len() == 0,
        !of.beside,
        super::whole::is_whole(of, j, None, None, made.outcomes, made.filters),
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        is_fed_all(f, ctx, w, at, of, steps, lines, join),
        join.links.len() == 1,
    ensures
        are_behind(j, r.0, r.1),
        are_steps(of.then, r.1, false, of.tail, of.counted),
        r.2 is Some == (!of.l.search && has_copies(of.l)),
        r.2 matches Some(ids) ==> are_kept_ids(of.l, of.steps[0].0, ids),
        gives_detections(of, ctx, w, at, r.0, r.2),
{
    lemma_rows_read(of, made, ctx.query, steps, parts, lines, join);
    lemma_tied_read(of, made, ctx.query, steps, parts, lines, join);
    lemma_lone_read(f, ctx, w, at, of, steps, lines, join);
    assert(plain_lines(ctx.query));
    let feds = feds_made(lines, ctx, join, f.given);
    lemma_lone_joined(of, made, steps, parts, f, ctx, keeps(ctx, None), lines, join);
    lemma_lone_events(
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
        vars_of(join.links),
        f.s,
        feds,
        f.zeros,
        at,
    )
}

/// The same of several event variables.
#[verifier::spinoff_prover]
proof fn lemma_joined_detections<'a, 's, 'p>(
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    w: World,
    at: Scope,
    steps: Steps<'a, 's>,
    parts: Seq<Part>,
    lines: Lines<'a, 's, 'p>,
    join: Joining<'a, 's, 'p>,
    f: Given,
) -> (r: (formal::Json, Seq<(After, ByteSpan)>, Option<Seq<int>>))
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        plain_query(ctx),
        ordinary_lines(ctx.query),
        names_plain(ctx.query),
        window_of(ctx.query) is None,
        in_turn(ctx.query.outcome@, 0),
        all_alone(ctx),
        !made.grouped,
        made.window is None,
        made.last.counts@.len() == 0,
        !of.beside,
        super::whole::is_whole(of, j, None, None, made.outcomes, made.filters),
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        is_fed_all(f, ctx, w, at, of, steps, lines, join),
        1 < join.links.len(),
    ensures
        are_behind(j, r.0, r.1),
        are_steps(of.then, r.1, false, of.tail, of.counted),
        r.2 is Some == (!of.l.search && has_copies(of.l)),
        r.2 matches Some(ids) ==> are_kept_ids(of.l, of.steps[0].0, ids),
        gives_detections(of, ctx, w, at, r.0, r.2),
{
    lemma_rows_read(of, made, ctx.query, steps, parts, lines, join);
    lemma_tied_read(of, made, ctx.query, steps, parts, lines, join);
    lemma_joined_read(f, ctx, w, at, of, steps, lines, join);
    assert(plain_lines(ctx.query));
    let feds = feds_made(lines, ctx, join, f.given);
    lemma_joins_fed_all(of, made, steps, parts, f, ctx, w, at, lines, join);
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

/// The rows of an ordinary rule without `match` are those of its meaning, and these steps stand over
/// them.
#[verifier::spinoff_prover]
proof fn lemma_rule_detections<'a, 's, 'p>(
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
        is_asked_all(before, of, made, j, ctx, read, w, at),
    ensures
        are_behind(j, r.0, r.1),
        are_steps(of.then, r.1, false, of.tail, of.counted),
        of.tail.len() == 0,
        of.counted.len() == 0,
        r.2 is Some == (!of.l.search && has_copies(of.l)),
        r.2 matches Some(ids) ==> are_kept_ids(of.l, of.steps[0].0, ids),
        gives_detections(of, ctx, w, at, r.0, r.2),
{
    lemma_all_lines(before, of, made, j, ctx, read, w, at);
    lemma_all_whole(before, of, made, j, ctx, read, w, at);
    let (steps, parts, lines, join) = lemma_all_made(before, of, made, j, ctx, read, w, at);
    let f = lemma_all_given(of, made, ctx, w, at, steps, parts, lines, join);
    lemma_tied_joins(of, made, ctx.query, steps, parts, lines, join);
    if join.links.len() == 1 {
        lemma_lone_detections(of, made, j, ctx, w, at, steps, parts, lines, join, f)
    } else {
        lemma_joined_detections(of, made, j, ctx, w, at, steps, parts, lines, join, f)
    }
}

/// The plan that is returned for an ordinary rule without `match` has the rows of its meaning: one
/// for each detection for which `condition` is met, or, where a choice of events may have several
/// joined rows, one for each choice of the events' ids (`r.2`). Where the ids tell the detections
/// apart (`allowed::ids_apart`), they are ones that `after::gives` allows
/// (`allowed::events_allowed`).
#[verifier::spinoff_prover]
pub(super) proof fn lemma_rule_events<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    read: Read<'p>,
    w: World,
    at: Scope,
    p: means::Plan,
) -> (r: (means::Plan, Scope, Option<Seq<int>>))
    requires
        is_asked_all(before, of, made, j, ctx, read, w, at),
        plain_rule(ctx),
        aggregates_alone(ctx.query),
        first_is_free(ctx),
        says_plan(j, p),
    ensures
        says_plan(of.from, r.0),
        within(r.1, at),
        r.2 is Some == (!of.l.search && has_copies(of.l)),
        r.2 matches Some(ids) ==> are_kept_ids(of.l, of.steps[0].0, ids),
        table(w, r.0, r.1) is Err ==> table(w, p, at) is Err,
        table(w, r.0, r.1) is Ok ==> (table(w, p, at) matches Ok(out) && (exists|groups: Seq<Group>|
         #[trigger]
            are_groups_of(ctx, groups) && are_events_of(of.l, ctx, r.2, w, at, groups, out)) && ((
        r.2 matches Some(ids) ==> ids_apart(of.l, ctx, ids)) ==> events_allowed(
            of.l,
            ctx,
            w,
            at,
            out,
        ))),
{
    lemma_all_lines(before, of, made, j, ctx, read, w, at);
    let (mid, left, once) = lemma_rule_detections(before, of, made, j, ctx, read, w, at);
    lemma_no_steps(of, j, mid, left);
    reveal(gives_detections);
    let (source, there) = choose|source: means::Plan, there: Scope|
        {
            &&& #[trigger] says_plan(of.from, source)
            &&& #[trigger] within(there, at)
            &&& table(w, source, there) is Err ==> table(w, p, at) is Err
            &&& table(w, source, there) is Ok ==> (table(w, p, at) matches Ok(out) && exists|
                groups: Seq<Group>,
            | #[trigger]
                are_groups_of(ctx, groups) && are_events_of(of.l, ctx, once, w, at, groups, out))
        };
    if table(w, source, there) is Ok && (once matches Some(ids) ==> ids_apart(of.l, ctx, ids)) {
        let out = table(w, p, at)->Ok_0;
        let groups = choose|groups: Seq<Group>| #[trigger]
            are_groups_of(ctx, groups) && are_events_of(of.l, ctx, once, w, at, groups, out);
        lemma_events_allowed(of.l, ctx, once, w, at, groups, out);
    }
    (source, there, once)
}

} // verus!
