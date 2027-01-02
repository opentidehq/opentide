//! The rows of the plan of an ordinary rule with a window, from what the lowering is given.
//!
//! What is proved ([`lemma_rule_rows`]): for a rule whose event variables are required, whose lines of
//! `events` are ordinary (`ordinary::ordinary_lines`) and whose `condition` counts
//! nothing (`#e`), with `match .. over` a tumbling or hopping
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
//! `condition`. That is asked of what the lowering made (`of.counted`), not of the query; of the plan
//! that is returned it follows (`returned::lemma_counts_none`).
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
//! for which the joined rows are tested (`whole::says_values`), that of the query and of its events
//! `zeroed::zeros_plain` and `zeros_typed` hold, by which the filters of the zero values are the
//! right ones (`zeroed::lemma_zeros_right`), that no column of an input has a name that the lowering
//! gives one of its own (`aboved::own_columns`), that the fields of the lines of a placeholder are
//! of one type that is no double (`zeroed::values_plain`, `values_typed`), by which its column in a
//! joined row has what the events hold, and that the columns of the placeholders have a
//! value on each row (`handing::has_values`). Of the names of the query, that they stand apart
//! (`headed::names_stand_apart`), and of `outcome`, that an aggregate is the whole of a line
//! (`totalled::totals_alone`): each aggregate then reads on the joined rows what the pages read of
//! their events, where its argument can be asked of them (`totalled::arguments_ready`,
//! [`groups_all_asked`]). Of the world ([`is_fed`], [`is_grouped`]): what the source gives,
//! how large it is, the types of the fields, and that the end of each window is a time that fits
//! ([`ends_fit`]).
//!
//! That the inputs of the joins are the variables of the query is proved (`yaral::read_vars`), where
//! no `in` looks in a list that reads something (`read_vars::lists_plain`), and that each joined row
//! has the ends of its window too (`yaral::own_ends`).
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
use opentide_semantics::text::fits;
use opentide_semantics::value::{Record, Text, Value};
use opentide_yaral::reading::{Part, Query, Window as Matched};
use vstd::prelude::*;

use super::Lowering;
use super::aboved::{lemma_joined_matches, none_too_large, read_below, rows_read};
use super::absently::lemma_whole_over;
use super::aggs_read::leaves_none;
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
use super::fits::{grows, has_counted, input_grows, proved_in, widens};
use super::group_row::{comes_before, in_turn, lemma_before_on, lemma_steps_before};
use super::grouped::Aim;
use super::grouping::{adds_bounds, are_keys, are_said, has_bounds};
use super::handing::{has_values, is_put, lemma_all_assigned, lemma_given_apart, lemma_put_placed};
use super::headed::{
    groups_asked, keys_headed, lemma_headed, lemma_totals_read, names_stand_apart,
};
use super::joins::{events_at, may_time};
use super::joint::{named_apart, rows_apart};
use super::kept_once::are_kept_ids;
use super::lines::{Steps, are_lines, columns_of, steps_through};
use super::linked::{Chained, Said, all_told, given_apart, held_of, input_at, inputs_at, placed};
use super::match_held::{is_valued, lemma_joined_from, lemma_valued, lists_names};
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{Bound, Ctx as Pages, Member, Picks, joined, source_of};
use super::meaning::stages::groups::{Group, Span, keeps, spans, spans_of, window_of};
use super::meaning::stages::reads::{match_by, variables};
use super::members::{options_of, row_of_member};
use super::ordinary::{
    Made as Lines, inputs_right, joins_all, lines_ready, made_right, ordinary_lines, paned_else,
    rows_fit, var_of, zeros_right,
};
use super::own_ends::{lemma_joined_ends, lemma_lone_ends};
use super::paired::{spine, vars_of};
use super::plans::{are_behind, are_steps, has_copies};
use super::query::{Read, Window, has_joins};
use super::read_vars::{lemma_all_vars, lists_plain};
use super::row_keys::{
    is_of, is_of_some, lemma_group_reads, lemma_keys_first, lemma_windows_alike, read_matches,
    read_members, reads_match, reads_member, totals_read, values_of, windows_alike,
};
use super::single::{
    lemma_lone_events, lemma_lone_windows, lone_all_given, lone_all_own, lone_given, lone_in,
    lone_lines,
};
use super::sourced::{inputs_sourced, sources_plain};
use super::spans::Lie;
use super::started::{
    asks_each, is_new, joins_some, keys_said, lemma_groups, lemma_named_apart, names_apart,
    names_plain, outcomes_said, starts_plainly,
};
use super::stood::{all_given, assigns, keeps_case, plain_lines, plain_query};
use super::tail::After;
use super::tied::{
    are_chained, are_named, are_tied, fed_with, feds_made, lemma_feds_made, lemma_query_made,
    lemma_rows_read,
};
use super::totalled::{aims_of, arguments_ready, rows_fitted, totals_alone};
use super::whole::{
    Joining, Made, Whole, are_events_of, is_plan_of, joins_plainly, reads_time, says_values,
};
use super::windowed::any_row;
use super::zero::zero_name;
use super::zeroed::{
    lemma_zeros_right, values_plain, values_typed, zero_hold, zeros_plain, zeros_typed,
};
use crate::form::{Aggregate, Term};
use crate::made::says_plan;
use crate::told::rows::within;
use opentide_core::ByteSpan;

verus! {

/// What the joins are given of the world: `given` says the source, the rows and the place of each
/// input, and `panes` the window of each. The columns and the filters of an input are those that the lowering wrote
/// (`tied::fed_with`).
pub(super) ghost struct Given {
    pub s: Scope,
    pub x: Said,
    pub lie: Lie,
    pub given: Seq<Fed>,
    pub panes: Seq<Option<Lie>>,
    /// An input whose window is that of the group.
    pub k: int,
}

/// The placeholder of each filter of a zero value: that whose column its test reads.
pub(super) open spec fn zeros_of(lines: Lines, chain: Chained) -> spec_fn(int, int) -> Text {
    |a: int, g: int| zero_name(lines.last.filters@[chain[a].0 as int]@[g])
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

/// What is asked of one input holds.
#[verifier::spinoff_prover]
proof fn lemma_input_stored(
    m: Lines,
    l: Lowering,
    ctx: Pages,
    keep: spec_fn(Text, Source) -> bool,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    a: int,
)
    requires
        inputs_stored(m, l, ctx, keep, chain, vars, feds),
        0 <= a < feds.len(),
    ensures
        source_right(ctx, keep, vars[a], feds[a].reads, feds[a].base),
        input_right(ctx, vars[a], feds[a].reads),
        names_right(feds[a]),
        rows_fit(m, ctx, chain[a].0 as int, feds[a].reads),
        lines_ready(m, ctx, chain[a].0 as int, feds[a].reads),
{
    hide(source_stored);
    hide(source_right);
    hide(input_right);
    hide(names_right);
    hide(rows_fit);
    hide(lines_ready);
    lemma_source_stored(l, chain[a].0 as int, ctx, keep, vars[a], feds[a]);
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
    hide(inputs_stored);
    hide(source_right);
    hide(input_right);
    hide(names_right);
    hide(rows_fit);
    hide(lines_ready);
    assert forall|a: int| 0 <= a < feds.len() implies {
        let (i, f) = (chain[a].0 as int, #[trigger] feds[a]);
        &&& source_right(ctx, keep, vars[a], f.reads, f.base)
        &&& input_right(ctx, vars[a], f.reads)
        &&& names_right(f)
        &&& rows_fit(m, ctx, i, f.reads)
        &&& lines_ready(m, ctx, i, f.reads)
    } by {
        lemma_input_stored(m, l, ctx, keep, chain, vars, feds, a);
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
    &&& inputs_stored(lines, join.l, ctx, keep, join.chain, vars, feds)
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
    &&& forall|sp: Span, q: Picks|
        #![trigger spans_of(ctx, asked).contains(sp), all_given(ctx, q)]
        spans_of(ctx, asked).contains(sp) && all_picks(
            vars,
            options_of(ctx, keeps(ctx, Some(sp))),
        ).contains(q) ==> all_given(ctx, q)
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
}

/// Whether the end of each window is a time that fits, as the code asks of it where it adds the
/// length of a block to its start.
pub(super) open spec fn ends_fit(ctx: Pages) -> bool {
    forall|span: Option<Span>| #[trigger]
        spans(ctx).contains(span) ==> (span matches Some(sp) ==> fits(sp.end))
}

/// Whether the aggregates read what they do (`row_keys::totals_read`) whichever keys the code made.
pub(super) open spec fn totals_all(
    steps: Steps,
    of: Lowering,
    last: Lowering,
    bounds: Option<(int, super::query::WindowKind, int)>,
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    keys: Seq<(String, Term)>,
    made: Seq<Aggregate>,
    aims: Seq<Aim>,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
) -> bool {
    forall|by: Seq<(String, Term)>| #[trigger]
        are_keys(of, keys, bounds, by) && are_said(by) ==> totals_read(
            steps,
            last,
            ctx,
            m,
            w,
            at,
            by,
            made,
            aims,
            own,
        )
}

/// Whether the whole `group` does (`entire::group_reads`).
spec fn groups_all(
    steps: Steps,
    of: Lowering,
    last: Lowering,
    bounds: Option<(int, super::query::WindowKind, int)>,
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    keys: Seq<(String, Term)>,
    made: Seq<Aggregate>,
    aims: Seq<Aim>,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
) -> bool {
    forall|by: Seq<(String, Term)>| #[trigger]
        are_keys(of, keys, bounds, by) && are_said(by) ==> group_reads(
            steps,
            last,
            ctx,
            m,
            w,
            at,
            by,
            made,
            aims,
            own,
            values_of(ctx, own),
            is_of_some(ctx, own),
        )
}

/// Whether what stands above the `group` can be asked of its groups (`headed::groups_asked`),
/// whichever keys the code made of `match`.
pub(super) open spec fn groups_all_asked(
    steps: Steps,
    of: Lowering,
    last: Lowering,
    bounds: Option<(int, super::query::WindowKind, int)>,
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    keys: Seq<(String, Term)>,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
) -> bool {
    forall|by: Seq<(String, Term)>| #[trigger]
        are_keys(of, keys, bounds, by) && are_said(by) ==> groups_asked(
            steps,
            last,
            ctx,
            m,
            w,
            at,
            by,
            own,
        )
}

/// Whether the rows of a rule of one event have what `match` lists, and fit what is asked of the
/// event with every column that its input has in the end (`aboved::read_below`).
pub(super) open spec fn one_fits(
    f: Given,
    ctx: Pages,
    w: World,
    at: Scope,
    made: Made,
    lines: Lines,
    join: Joining,
) -> bool {
    &&& read_matches(
        Lowering { rows: false, ..made.first },
        ctx,
        w,
        at,
        own_of(f, ctx, lines, join),
    )
    &&& rows_fitted(read_below(made, join), ctx, w, at, own_of(f, ctx, lines, join))
}

/// Whether each joined row reads what `match` asks of its events (`row_keys::reads_match`): of
/// several inputs from what `aboved::rows_read` asks (`aboved::lemma_joined_matches`), of one it is
/// asked as it is. And whether the
/// argument of each aggregate can be asked of the events of a row, and what stands above the
/// `group` of each group. That the aggregates and the keys then read what the pages read of the
/// events is proved ([`lemma_grouped_totals`], [`lemma_by_keys`]).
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
    &&& join.links.len() == 1 ==> one_fits(f, ctx, w, at, made, lines, join)
    &&& 1 < join.links.len() ==> rows_read(f, ctx, w, at, made, lines, join)
    &&& ends_fit(ctx)
    &&& arguments_ready(steps, ctx, g.m, own_of(f, ctx, lines, join))
    &&& groups_all_asked(
        steps,
        of.l,
        made.last,
        of.bounds,
        ctx,
        g.m,
        w,
        at,
        made.keys,
        own_of(f, ctx, lines, join),
    )
}

/// The keys of such a rule are those of its `match`.
#[verifier::spinoff_prover]
proof fn lemma_asked_keys<'a, 's, 'p>(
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
        super::row_keys::keys_first(Lowering { rows: false, ..made.first }, ctx.query, made.keys),
        0 < match_by(ctx.query).len() == made.keys.len(),
        !made.first.search,
        of.bounds matches Some((_, kind, _)) && (kind is Tumbling || kind is Hop),
        window_of(ctx.query) matches Some(asked) && (asked.kind is Tumbling || asked.kind is Hop)
            && asked.seconds is Some,
        names_apart(ctx.query),
        w.env == ctx.base.env,
{
    hide(is_fed_so);
    hide(lists_plain);
    hide(starts_plainly);
    hide(ordinary_lines);
    hide(reads_time);
    hide(super::row_keys::keys_first);
    lemma_asked_window(before, of, made, j, ctx, read, asked, w, at);
    lemma_groups(before, ctx.query, made.first, read);
    lemma_keys_first(before, ctx.query, made.first, read);
}

/// The keys and the aggregates of a `group` read what they do whichever keys the code made.
#[verifier::spinoff_prover]
proof fn lemma_by_keys(
    steps: Steps,
    l: Lowering,
    of: Lowering,
    last: Lowering,
    bounds: Option<(int, super::query::WindowKind, int)>,
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    keys: Seq<(String, Term)>,
    made: Seq<Aggregate>,
    aims: Seq<Aim>,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
)
    requires
        super::row_keys::keys_first(l, ctx.query, keys),
        !l.search,
        0 < match_by(ctx.query).len() == keys.len(),
        bounds matches Some((_, kind, _)) && (kind is Tumbling || kind is Hop),
        window_of(ctx.query) is Some,
        names_apart(ctx.query),
        w.env == ctx.base.env,
        read_members(l, of, bounds->0, ctx, w, at, own),
        windows_alike(ctx),
        totals_all(steps, of, last, bounds, ctx, m, w, at, keys, made, aims, own),
    ensures
        groups_all(steps, of, last, bounds, ctx, m, w, at, keys, made, aims, own),
{
    hide(are_keys);
    hide(are_said);
    hide(totals_read);
    hide(group_reads);
    hide(read_members);
    hide(windows_alike);
    hide(names_apart);
    hide(values_of);
    hide(is_of_some);
    hide(super::row_keys::keys_first);
    assert forall|by: Seq<(String, Term)>| #[trigger]
        are_keys(of, keys, bounds, by) && are_said(by) implies group_reads(
        steps,
        last,
        ctx,
        m,
        w,
        at,
        by,
        made,
        aims,
        own,
        values_of(ctx, own),
        is_of_some(ctx, own),
    ) by {
        assert(bounds == Some(bounds->0));
        lemma_group_reads(steps, l, of, last, bounds->0, ctx, m, w, at, keys, by, made, aims, own);
    }
}

/// Of what [`is_grouped`] says, the order of the lines.
#[verifier::spinoff_prover]
proof fn lemma_grouped_turn(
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
)
    requires
        is_grouped(g, f, ctx, w, at, of, made, steps, lines, join),
    ensures
        in_turn(ctx.query.outcome@, g.m),
{
    hide(own_of);
    hide(rows_read);
    hide(ends_fit);
    hide(groups_all_asked);
    hide(arguments_ready);
    hide(one_fits);
    hide(in_turn);
}

/// Of what [`is_grouped`] says, what the arguments of the aggregates read.
#[verifier::spinoff_prover]
proof fn lemma_grouped_ready(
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
)
    requires
        is_grouped(g, f, ctx, w, at, of, made, steps, lines, join),
    ensures
        arguments_ready(steps, ctx, g.m, own_of(f, ctx, lines, join)),
{
    hide(own_of);
    hide(rows_read);
    hide(ends_fit);
    hide(groups_all_asked);
    hide(arguments_ready);
    hide(one_fits);
    hide(in_turn);
}

/// Of what [`is_grouped`] says, that what stands above the `group` can be asked of each group.
#[verifier::spinoff_prover]
proof fn lemma_grouped_asked(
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
)
    requires
        is_grouped(g, f, ctx, w, at, of, made, steps, lines, join),
    ensures
        groups_all_asked(
            steps,
            of.l,
            made.last,
            of.bounds,
            ctx,
            g.m,
            w,
            at,
            made.keys,
            own_of(f, ctx, lines, join),
        ),
{
    hide(own_of);
    hide(rows_read);
    hide(ends_fit);
    hide(groups_all_asked);
    hide(arguments_ready);
    hide(one_fits);
    hide(in_turn);
}

/// What is asked of a group by itself, as `is_grouped` says it.
proof fn lemma_grouped_rest(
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
)
    requires
        is_grouped(g, f, ctx, w, at, of, made, steps, lines, join),
    ensures
        in_turn(ctx.query.outcome@, g.m),
        arguments_ready(steps, ctx, g.m, own_of(f, ctx, lines, join)),
        groups_all_asked(
            steps,
            of.l,
            made.last,
            of.bounds,
            ctx,
            g.m,
            w,
            at,
            made.keys,
            own_of(f, ctx, lines, join),
        ),
{
    hide(is_grouped);
    hide(arguments_ready);
    hide(groups_all_asked);
    hide(in_turn);
    hide(own_of);
    lemma_grouped_turn(g, f, ctx, w, at, of, made, steps, lines, join);
    lemma_grouped_ready(g, f, ctx, w, at, of, made, steps, lines, join);
    lemma_grouped_asked(g, f, ctx, w, at, of, made, steps, lines, join);
}

/// Whether the aggregates of a `group` are those of the lines of `outcome` alone, in a lowering that
/// counts nothing, by which (`below`) the joined rows are read after all else.
spec fn totals_made(
    steps: Steps,
    last: Lowering,
    below: Lowering,
    made: Seq<Aggregate>,
    query: Query,
) -> bool {
    let n = query.outcome@.len() as int;
    &&& steps_through(steps, query.outcome@, true, true)
    &&& made == steps.made[n].aggregates
    &&& proved_in(steps.at[0])
    &&& are_lines(steps.at[0], query.outcome@, true)
    &&& leaves_none(steps.at[0])
    &&& comes_before(steps.at[n], last)
    &&& comes_before(last, below)
    &&& !below.rows && !below.search
    &&& outcomes_said(last, query)
    &&& keys_said(last, query)
    &&& forall|name: Text| #[trigger] last.placeholders.at(name) is Some ==> assigns(query, name)
    &&& forall|name: Text| !#[trigger] has_counted(last, name)
}

/// What the lowering of such a query says of its aggregates: they are those of the lines of
/// `outcome` alone, and the lowering by which the joined rows are read comes after all others.
#[verifier::spinoff_prover]
proof fn lemma_tied_totals(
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
        made.grouped,
        0 < made.keys.len(),
        of.counted.len() == 0,
        plain_lines(query),
        are_lines(made.first, query.outcome@, true),
    ensures
        totals_made(
            steps,
            made.last,
            read_below(made, join),
            made.outcomes.aggregates@ + of.counts,
            query,
        ),
{
    hide(are_conditions);
    hide(made_right);
    hide(steps_through);
    let n = query.outcome@.len() as int;
    assert(made.outcomes.aggregates@ + of.counts =~= made.outcomes.aggregates@);
    assert(steps_through(steps, query.outcome@, true, true));
    lemma_steps_before(steps, query.outcome@, true, true, 0, n);
    lemma_before_on(made.first, steps.at[n], made.last);
    assert forall|name: Text| !#[trigger] has_counted(made.last, name) by {
        if has_counted(made.last, name) {
            assert(has_counted(join.l, name));
        }
    }
    assert forall|name: Text| #[trigger] made.last.placeholders.at(name) is Some implies assigns(
        query,
        name,
    ) by {
        reveal(made_right);
        lemma_all_assigned(
            lines.was,
            lines.mid,
            lines.is,
            query,
            lines.lines,
            lines.at,
            lines.used,
            lines.none,
            lines.had,
            lines.sides,
            lines.steps,
            lines.by,
            name,
        );
    }
}

/// `headed::lemma_totals_read`, whichever keys the code made.
#[verifier::spinoff_prover]
proof fn lemma_totals_by(
    steps: Steps,
    last: Lowering,
    below: Lowering,
    of: Lowering,
    bounds: (int, super::query::WindowKind, int),
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    keys: Seq<(String, Term)>,
    made: Seq<Aggregate>,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
)
    requires
        0 < match_by(ctx.query).len(),
        !ctx.base.search,
        in_turn(ctx.query.outcome@, m),
        totals_alone(ctx.query),
        names_stand_apart(ctx.query),
        totals_made(steps, last, below, made, ctx.query),
        keys_headed(keys, ctx.query),
        rows_fitted(below, ctx, w, at, own),
        arguments_ready(steps, ctx, m, own),
        groups_all_asked(steps, of, last, Some(bounds), ctx, m, w, at, keys, own),
    ensures
        totals_all(
            steps,
            of,
            last,
            Some(bounds),
            ctx,
            m,
            w,
            at,
            keys,
            made,
            aims_of(ctx.query.outcome@, m),
            own,
        ),
{
    hide(rows_fitted);
    hide(arguments_ready);
    hide(groups_asked);
    hide(steps_through);
    hide(comes_before);
    hide(totals_read);
    hide(adds_bounds);
    hide(are_said);
    hide(keys_headed);
    hide(names_stand_apart);
    hide(totals_alone);
    hide(in_turn);
    hide(are_lines);
    hide(leaves_none);
    hide(proved_in);
    hide(outcomes_said);
    hide(keys_said);
    hide(has_counted);
    assert forall|by: Seq<(String, Term)>| #[trigger]
        are_keys(of, keys, Some(bounds), by) && are_said(by) implies totals_read(
        steps,
        last,
        ctx,
        m,
        w,
        at,
        by,
        made,
        aims_of(ctx.query.outcome@, m),
        own,
    ) by {
        assert(adds_bounds(of, bounds.0, bounds.1, bounds.2, keys, by));
        assert(groups_asked(steps, last, ctx, m, w, at, by, own));
        lemma_totals_read(steps, last, below, of, bounds, ctx, m, w, at, keys, by, made, own);
    }
}

/// The aggregates read what the pages read of the events of each row, from what the rows fit.
#[verifier::spinoff_prover]
proof fn lemma_grouped_totals<'a, 's, 'p>(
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
    f: Given,
    g: Grouped,
)
    requires
        is_asked(before, of, made, j, ctx, read, asked, w, at),
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        is_grouped(g, f, ctx, w, at, of, made, steps, lines, join),
        rows_fitted(read_below(made, join), ctx, w, at, own_of(f, ctx, lines, join)),
    ensures
        totals_all(
            steps,
            of.l,
            made.last,
            of.bounds,
            ctx,
            g.m,
            w,
            at,
            made.keys,
            made.outcomes.aggregates@ + of.counts,
            aims_of(ctx.query.outcome@, g.m),
            own_of(f, ctx, lines, join),
        ),
{
    hide(is_asked);
    hide(is_grouped);
    hide(are_tied);
    hide(own_of);
    hide(rows_fitted);
    hide(arguments_ready);
    hide(groups_all_asked);
    hide(totals_made);
    hide(totals_all);
    hide(read_below);
    hide(aims_of);
    hide(keys_headed);
    hide(names_stand_apart);
    hide(totals_alone);
    hide(in_turn);
    let all = made.outcomes.aggregates@ + of.counts;
    let own = own_of(f, ctx, lines, join);
    let below = read_below(made, join);
    lemma_totals_ready(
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
        f,
        g,
    );
    let b = of.bounds->0;
    lemma_totals_by(steps, made.last, below, of.l, b, ctx, g.m, w, at, made.keys, all, own);
}

/// What `lemma_totals_by` asks is so where the rule is such a one.
#[verifier::spinoff_prover]
proof fn lemma_totals_ready<'a, 's, 'p>(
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
    f: Given,
    g: Grouped,
)
    requires
        is_asked(before, of, made, j, ctx, read, asked, w, at),
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        is_grouped(g, f, ctx, w, at, of, made, steps, lines, join),
        rows_fitted(read_below(made, join), ctx, w, at, own_of(f, ctx, lines, join)),
    ensures
        of.bounds == Some(of.bounds->0),
        0 < match_by(ctx.query).len(),
        !ctx.base.search,
        in_turn(ctx.query.outcome@, g.m),
        totals_alone(ctx.query),
        names_stand_apart(ctx.query),
        keys_headed(made.keys, ctx.query),
        arguments_ready(steps, ctx, g.m, own_of(f, ctx, lines, join)),
        totals_made(
            steps,
            made.last,
            read_below(made, join),
            made.outcomes.aggregates@ + of.counts,
            ctx.query,
        ),
        groups_all_asked(
            steps,
            of.l,
            made.last,
            Some(of.bounds->0),
            ctx,
            g.m,
            w,
            at,
            made.keys,
            own_of(f, ctx, lines, join),
        ),
{
    hide(is_asked);
    hide(is_grouped);
    hide(are_tied);
    hide(own_of);
    hide(rows_fitted);
    hide(arguments_ready);
    hide(groups_all_asked);
    hide(totals_made);
    hide(read_below);
    hide(super::row_keys::keys_first);
    hide(zeros_plain);
    hide(zeros_typed);
    hide(values_plain);
    hide(values_typed);
    hide(names_plain);
    hide(names_apart);
    hide(plain_lines);
    hide(may_lack);
    hide(groups_read);
    hide(spans_of);
    hide(is_of);
    hide(keys_headed);
    hide(names_stand_apart);
    hide(totals_alone);
    hide(in_turn);
    hide(are_lines);
    hide(starts_plainly);
    hide(plain_query);
    hide(ordinary_lines);
    lemma_asked_window(before, of, made, j, ctx, read, asked, w, at);
    lemma_asked_lines(before, of, made, j, ctx, read, asked, w, at);
    lemma_asked_keys(before, of, made, j, ctx, read, asked, w, at);
    lemma_asked_names(before, of, made, j, ctx, read, asked, w, at);
    lemma_grouped_rest(g, f, ctx, w, at, of, made, steps, lines, join);
    assert(plain_lines(ctx.query)) by {
        reveal(plain_query);
        reveal(plain_lines);
    }
    lemma_tied_totals(of, made, ctx.query, steps, parts, lines, join);
}

/// What [`is_asked`] says of the names and the aggregates of `outcome`, and how the keys are named.
#[verifier::spinoff_prover]
proof fn lemma_asked_names<'a, 's, 'p>(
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
        names_stand_apart(ctx.query),
        totals_alone(ctx.query),
        keys_headed(made.keys, ctx.query),
        are_lines(made.first, ctx.query.outcome@, true),
        of.counted.len() == 0,
        !ctx.base.search,
{
    hide(is_fed_so);
    hide(lists_plain);
    hide(starts_plainly);
    hide(ordinary_lines);
    hide(names_stand_apart);
    hide(totals_alone);
    hide(are_lines);
    lemma_asked_window(before, of, made, j, ctx, read, asked, w, at);
    lemma_headed(before, ctx.query, made.first, read);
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

/// The filters of the zero values of `match` say what they should.
#[verifier::spinoff_prover]
proof fn lemma_zeros_told(
    of: Whole,
    made: Made,
    steps: Steps,
    parts: Seq<Part>,
    ctx: Pages,
    keep: spec_fn(Text, Source) -> bool,
    lines: Lines,
    join: Joining,
    given: Seq<Fed>,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        plain_query(ctx),
        given.len() == join.chain.len(),
        vars_of(join.links).to_set() == variables(ctx.query).to_set(),
        joins_all(
            lines,
            ctx,
            join.l,
            join.chain,
            vars_of(join.links),
            feds_made(lines, ctx, join, given),
        ),
        inputs_stored(
            lines,
            join.l,
            ctx,
            keep,
            join.chain,
            vars_of(join.links),
            feds_made(lines, ctx, join, given),
        ),
        inputs_right(
            lines,
            ctx,
            keep,
            join.chain,
            vars_of(join.links),
            feds_made(lines, ctx, join, given),
        ),
        match_by(ctx.query).len() > 0 ==> zeros_plain(ctx) && zeros_typed(ctx),
    ensures
        zeros_right(
            lines,
            ctx,
            join.chain,
            vars_of(join.links),
            feds_made(lines, ctx, join, given),
            zeros_of(lines, join.chain),
        ),
{
    let vars = vars_of(join.links);
    let feds = feds_made(lines, ctx, join, given);
    let zeros = zeros_of(lines, join.chain);
    assert(plain_lines(ctx.query) && keeps_case(ctx)) by {
        reveal(plain_query);
    }
    assert(sources_plain(ctx.query) && ctx.data.stages.dom() == Set::<Text>::empty()) by {
        reveal(plain_query);
    }
    assert(inputs_sourced(ctx.query, join.l.inputs@));
    assert forall|a: int| 0 <= a < join.chain.len() implies super::fits::comes_from(
        lines.was.inputs@[join.chain[a].0 as int].source,
        source_of(ctx, #[trigger] vars[a]),
    ) by {
        let i = join.chain[a].0 as int;
        assert(source_stored(join.l, i, ctx, keep, vars[a], feds[a]));
        assert(join.l.inputs@[i].source == lines.was.inputs@[i].source);
        assert(join.l.inputs@[i].var@ == vars[a]);
    }
    assert forall|a: int, g: int, b: Bound|
        0 <= a < join.chain.len() && lines.now.filters@[join.chain[a].0 as int]@.len()
            <= g implies #[trigger] (feds[a].hold)(g, b) == zero_hold(
        lines,
        ctx,
        join.chain[a].0 as int,
        vars[a],
        g,
        b,
    ) by {
        assert(feds[a] == fed_with(lines, join.l, ctx, join.chain[a].0 as int, given[a]));
        assert(vars[a] == var_of(lines, join.chain[a].0 as int));
    }
    assert(join.l.placeholders == lines.mid.placeholders);
    assert(made.last.placeholders == join.l.placeholders);
    lemma_zeros_right(lines, ctx, made.last, join.l, keep, join.chain, vars, feds, zeros);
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
        starts_plainly(ctx.query),
        joins_some(ctx.query),
        lists_plain(ctx.query),
        join.links.len() == 1,
        lines_fed(f, ctx, keep, lines, join),
        plain_query(ctx),
        match_by(ctx.query).len() > 0 ==> zeros_plain(ctx) && zeros_typed(ctx),
    ensures
        lone_lines(
            lines,
            join.l,
            join.chain,
            vars_of(join.links),
            ctx,
            keep,
            feds_made(lines, ctx, join, f.given),
            zeros_of(lines, join.chain),
        ),
        of.from == join.links[0].plan,
{
    lemma_tied_joins(of, made, ctx.query, steps, parts, lines, join);
    lemma_all_vars(ctx.query, lines, join);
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
    lemma_zeros_told(of, made, steps, parts, ctx, keep, lines, join, f.given);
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
        starts_plainly(ctx.query),
        joins_some(ctx.query),
        lists_plain(ctx.query),
        plain_lines(ctx.query),
        names_plain(ctx.query),
        made.window == Some(window),
        super::joins::pivot_of(window.kind) is None,
        is_fed_joined(f, ctx, w, asked, window, lines, join),
        1 < join.links.len(),
        plain_query(ctx),
        match_by(ctx.query).len() > 0 ==> zeros_plain(ctx) && zeros_typed(ctx),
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
            zeros_of(lines, join.chain),
            f.panes,
        ),
        0 <= f.k < join.links.len() && f.panes[f.k] is Some,
{
    lemma_tied_joins(of, made, ctx.query, steps, parts, lines, join);
    lemma_all_vars(ctx.query, lines, join);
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
    lemma_zeros_told(of, made, steps, parts, ctx, any_row(), lines, join, f.given);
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

/// What is asked of the query and of the pages it is read by, for the rows of a rule with a window.
pub(super) open spec fn query_asked(ctx: Pages, asked: Matched) -> bool {
    &&& !ctx.base.search
    &&& may_lack(ctx.query) == Set::<Text>::empty()
    &&& groups_read(ctx.query).len() == 0
    &&& plain_query(ctx)
    &&& ordinary_lines(ctx.query)
    &&& window_of(ctx.query) == Some(asked)
    &&& starts_plainly(ctx.query)
    &&& joins_some(ctx.query)
    &&& names_plain(ctx.query)
    &&& lists_plain(ctx.query)
    &&& names_apart(ctx.query)
    &&& names_stand_apart(ctx.query)
    &&& totals_alone(ctx.query)
    &&& zeros_plain(ctx)
    &&& values_plain(ctx)
    &&& match_by(ctx.query).len() > 0
    &&& match_by(ctx.query)[0].is is Variable
    &&& lines_covered(
        ctx.query.condition@,
    )
    // No block without events is a group: only a tumbling window has those.
    &&& asked.kind is Tumbling ==> denies_none(ctx.query)
    &&& asks_each(
        ctx.query,
    )
    // A window of `match` that is tumbling or hopping.
    &&& asked.kind is Tumbling || asked.kind is Hop
    &&& asked.seconds matches Some(n) && n > 0
    &&& spans_of(ctx, asked).len() > 0
}

/// What the plan of such a rule is made of: what `assemble` gives, in a lowering that reads the lines
/// of `outcome`, and whose inputs have a time and no stage.
pub(super) open spec fn plan_asked<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    query: Query,
    read: Read<'p>,
) -> bool {
    &&& is_plan_of(of, made, j, query)
    &&& has_joins(
        before,
        of,
        made,
        query,
        read,
    )
    // `condition` counts nothing (`#e`).
    &&& of.counted.len() == 0
    &&& are_lines(made.first, query.outcome@, true)
    &&& timed_unsplit(made.first)
    &&& !says_values(of.l, query)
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
    &&& plan_asked(before, of, made, j, ctx.query, read)
    &&& query_asked(ctx, asked)
    &&& is_new(before)
    // The events and the world.
    &&& zeros_typed(ctx)
    &&& values_typed(ctx)
    &&& w.env == ctx.base.env
    // The lowering that is left.
    &&& none_too_large(of.then)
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
        zeros_plain(ctx),
        zeros_typed(ctx),
        values_plain(ctx),
        values_typed(ctx),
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

/// The inputs of the joins read what they did before `outcome`.
#[verifier::spinoff_prover]
proof fn lemma_sources_stay(first: Lowering, last: Lowering, then: Lowering)
    requires
        comes_before(first, last),
        grows(last, then),
    ensures
        then.inputs@.len() == first.inputs@.len(),
        forall|i: int|
            0 <= i < first.inputs@.len() ==> (#[trigger] then.inputs@[i]).source
                == first.inputs@[i].source,
{
    let mid = Lowering { defined: first.defined, ..last };
    assert forall|i: int| 0 <= i < first.inputs@.len() implies (#[trigger] then.inputs@[i]).source
        == first.inputs@[i].source by {
        assert(input_grows(first.inputs@[i], mid.inputs@[i]));
        assert(input_grows(last.inputs@[i], then.inputs@[i]));
    }
}

/// So the input that the ends of a window are read of is one of events or detections, as some
/// input is and none is of a stage.
#[verifier::spinoff_prover]
proof fn lemma_first_timed(first: Lowering, last: Lowering, then: Lowering, of: int)
    requires
        timed_unsplit(first),
        comes_before(first, last),
        grows(last, then),
        reads_time(then, of),
    ensures
        events_at(then, of),
{
    hide(comes_before);
    hide(grows);
    lemma_sources_stay(first, last, then);
    let any = choose|i: int| #[trigger] events_at(first, i);
    assert(then.inputs@[any].source == first.inputs@[any].source);
    assert(events_at(then, any));
    assert(may_time(then, of));
    assert(then.inputs@[of].source == first.inputs@[of].source);
}

/// What an ordinary rule with a window says of the input that its ends are read of.
#[verifier::spinoff_prover]
proof fn lemma_asked_first<'a, 's, 'p>(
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
        of.bounds matches Some((first, kind, seconds)) && reads_time(of.l, first) && kind == (
        made.window->0).kind && seconds == (made.window->0).seconds,
        (made.window->0).kind is Hop ==> asked.kind is Hop,
        timed_unsplit(made.first),
        starts_plainly(ctx.query),
        joins_some(ctx.query),
        lists_plain(ctx.query),
{
    hide(is_fed_so);
    hide(lists_plain);
    hide(starts_plainly);
    hide(timed_unsplit);
    hide(ordinary_lines);
    hide(plain_query);
    hide(reads_time);
    lemma_asked_window(before, of, made, j, ctx, read, asked, w, at);
    lemma_groups(before, ctx.query, made.first, read);
}

/// What the lowering made of the lines says of it.
#[verifier::spinoff_prover]
proof fn lemma_tied_first(
    of: Whole,
    made: Made,
    query: Query,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
    first: int,
) -> (k: int)
    requires
        are_tied(of, made, query, steps, parts, lines, join),
        timed_unsplit(made.first),
        reads_time(of.l, first),
        joins_each(join),
    ensures
        of.l.inputs == join.l.inputs,
        0 <= k < join.chain.len(),
        join.chain[k].0 == first,
        events_at(join.l, first),
{
    let n = query.outcome@.len() as int;
    lemma_steps_before(steps, query.outcome@, made.by, made.grouped, 0, n);
    lemma_before_on(made.first, steps.at[n], made.last);
    assert(reads_time(join.l, first)) by {
        assert forall|i: int|
            0 <= i < join.l.inputs@.len() && #[trigger] events_at(join.l, i) implies may_time(
            join.l,
            first,
        ) by {
            assert(events_at(of.l, i));
        }
    }
    lemma_first_timed(made.first, made.last, join.l, first);
    assert(super::stood::is_joined(join.chain, first as usize));
    choose|k: int| 0 <= k < join.chain.len() && (#[trigger] join.chain[k]).0 == first
}

/// Each joined row of a window has its ends in the columns that the group reads.
#[verifier::spinoff_prover]
proof fn lemma_joined_row_ends(
    last: Lowering,
    f: Given,
    ctx: Pages,
    w: World,
    asked: Matched,
    window: Window,
    lines: Lines,
    join: Joining,
    k: int,
    here: Scope,
    t: Tuple,
    sp: Span,
    m: Member,
)
    requires
        window.kind is Hop ==> asked.kind is Hop,
        last.inputs == join.l.inputs,
        1 < join.links.len() == join.chain.len(),
        join.l.inputs@.len() > 1,
        0 <= k < join.chain.len(),
        events_at(join.l, join.chain[k].0 as int),
        is_fed_joined(f, ctx, w, asked, window, lines, join),
        vars_of(join.links).no_duplicates(),
        named_apart(inputs_at(join.l, join.chain)),
        rows_apart(
            inputs_at(join.l, join.chain),
            all_panes(feds_made(lines, ctx, join, f.given), f.panes),
        ),
        spans_of(ctx, asked).contains(sp),
        fits(sp.end),
        own_of(f, ctx, lines, join)(Some(sp))(t, m),
        t.row == here.row,
    ensures
        has_bounds(last, join.chain[k].0 as int, window.kind, window.seconds as int, w, here, sp),
{
    hide(inputs_stored);
    hide(all_told);
    hide(has_values);
    hide(all_given);
    hide(has_bounds);
    hide(rows_apart);
    hide(named_apart);
    hide(given_apart);
    hide(own_in);
    let feds = feds_made(lines, ctx, join, f.given);
    assert(feds[k].reads.input == input_at(join.l, join.chain, k));
    lemma_joined_ends(
        last,
        join.l,
        join.chain,
        vars_of(join.links),
        feds,
        f.panes,
        f.lie,
        join.chain[k].0 as int,
        window,
        ctx,
        asked,
        w,
        here,
        t,
        sp,
        m,
        k,
    );
}

/// The same of a rule with one input.
#[verifier::spinoff_prover]
proof fn lemma_lone_row_ends(
    last: Lowering,
    f: Given,
    ctx: Pages,
    w: World,
    asked: Matched,
    window: Window,
    lines: Lines,
    join: Joining,
    first: int,
    here: Scope,
    t: Tuple,
    sp: Span,
    m: Member,
)
    requires
        window.kind is Hop ==> asked.kind is Hop,
        last.inputs@.len() == 1,
        join.links.len() == 1,
        is_fed_lone(f, ctx, w, asked, window, lines, join),
        spans_of(ctx, asked).contains(sp),
        fits(sp.end),
        own_of(f, ctx, lines, join)(Some(sp))(t, m),
        t.row == here.row,
    ensures
        has_bounds(last, first, window.kind, window.seconds as int, w, here, sp),
{
    hide(lines_fed);
    hide(all_given);
    hide(has_bounds);
    hide(lone_in);
    let feds = feds_made(lines, ctx, join, f.given);
    lemma_lone_ends(
        last,
        vars_of(join.links),
        feds[0],
        f.lie,
        first,
        window,
        ctx,
        asked,
        w,
        here,
        t,
        sp,
        m,
    );
}

/// The events of each window are given what the lines read of them.
#[verifier::spinoff_prover]
proof fn lemma_window_given(
    f: Given,
    ctx: Pages,
    w: World,
    asked: Matched,
    window: Window,
    lines: Lines,
    join: Joining,
    sp: Span,
    q: Picks,
)
    requires
        is_fed(f, ctx, w, asked, window, lines, join),
        spans_of(ctx, asked).contains(sp),
        all_picks(vars_of(join.links), options_of(ctx, keeps(ctx, Some(sp)))).contains(q),
    ensures
        all_given(ctx, q),
{
    hide(inputs_stored);
    hide(lines_fed);
    hide(all_told);
    hide(has_values);
    hide(all_given);
    hide(paned_else);
}

/// So the events of a joined row have a value of each thing of `match`.
#[verifier::spinoff_prover]
proof fn lemma_row_valued(
    f: Given,
    ctx: Pages,
    w: World,
    asked: Matched,
    window: Window,
    lines: Lines,
    join: Joining,
    sp: Span,
    m: Member,
)
    requires
        is_fed(f, ctx, w, asked, window, lines, join),
        spans_of(ctx, asked).contains(sp),
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        plain_lines(ctx.query),
        starts_plainly(ctx.query),
        vars_of(join.links).no_duplicates(),
        vars_of(join.links).to_set() == variables(ctx.query).to_set(),
        joined(ctx, keeps(ctx, Some(sp))).contains(m),
        lists_names(ctx.query) || is_valued(ctx, Some(sp), m),
    ensures
        is_valued(ctx, Some(sp), m),
{
    hide(is_fed);
    hide(is_valued);
    hide(all_given);
    hide(plain_lines);
    hide(starts_plainly);
    lemma_joined_from(ctx, keeps(ctx, Some(sp)), vars_of(join.links), m);
    lemma_window_given(f, ctx, w, asked, window, lines, join, sp, m.picks);
    if lists_names(ctx.query) {
        lemma_valued(ctx, Some(sp), m);
    }
}

/// What tells the inputs of the joins and their rows apart.
#[verifier::spinoff_prover]
proof fn lemma_told_apart(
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
        is_fed_joined(f, ctx, w, asked, window, lines, join),
        1 < join.links.len(),
    ensures
        vars_of(join.links).no_duplicates(),
        named_apart(inputs_at(join.l, join.chain)),
        rows_apart(
            inputs_at(join.l, join.chain),
            all_panes(feds_made(lines, ctx, join, f.given), f.panes),
        ),
        join.l.inputs@.len() > 1,
{
    hide(inputs_stored);
    hide(paned_else);
    hide(all_given);
    lemma_tied_joins(of, made, ctx.query, steps, parts, lines, join);
    lemma_all_joined(ctx, lines, join, f.given);
    super::by_window::lemma_told_shape(
        join.l,
        lines.last,
        window,
        join.chain,
        w,
        f.s,
        f.x,
        join.links,
        all_panes(feds_made(lines, ctx, join, f.given), f.panes),
    );
}

/// Nothing was too large for the lowering that the joins of such a rule are of.
#[verifier::spinoff_prover]
proof fn lemma_asked_small<'a, 's, 'p>(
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
)
    requires
        is_asked(before, of, made, j, ctx, read, asked, w, at),
        are_tied(of, made, ctx.query, steps, parts, lines, join),
    ensures
        none_too_large(join.l),
{
    hide(plan_asked);
    hide(query_asked);
    hide(is_new);
    hide(zeros_typed);
    hide(values_typed);
    hide(is_fed_so);
    lemma_tied_small(of, made, ctx.query, steps, parts, lines, join);
}

/// The joined rows of such a rule read what `match` asks of their events.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_asked_grouped<'a, 's, 'p>(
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
    f: Given,
    g: Grouped,
)
    requires
        is_asked(before, of, made, j, ctx, read, asked, w, at),
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        is_grouped(g, f, ctx, w, at, of, made, steps, lines, join),
        1 < join.links.len() ==> {
            &&& is_fed_joined(f, ctx, w, asked, made.window->0, lines, join)
            &&& vars_of(join.links).no_duplicates()
            &&& named_apart(inputs_at(join.l, join.chain))
            &&& rows_apart(
                inputs_at(join.l, join.chain),
                all_panes(feds_made(lines, ctx, join, f.given), f.panes),
            )
        },
    ensures
        read_matches(
            Lowering { rows: false, ..made.first },
            ctx,
            w,
            at,
            own_of(f, ctx, lines, join),
        ),
        rows_fitted(read_below(made, join), ctx, w, at, own_of(f, ctx, lines, join)),
        ends_fit(ctx),
{
    hide(is_grouped);
    hide(read_matches);
    hide(ends_fit);
    hide(is_asked);
    hide(are_tied);
    hide(is_fed_joined);
    hide(rows_apart);
    hide(named_apart);
    hide(plain_query);
    hide(ordinary_lines);
    hide(own_of);
    hide(rows_fitted);
    hide(rows_fitted);
    hide(joins_right);
    hide(feds_made);
    hide(all_panes);
    hide(zeros_plain);
    hide(zeros_typed);
    hide(values_plain);
    hide(values_typed);
    let window = made.window->0;
    if join.links.len() > 1 {
        lemma_asked_window(before, of, made, j, ctx, read, asked, w, at);
        lemma_asked_lines(before, of, made, j, ctx, read, asked, w, at);
        assert(starts_plainly(ctx.query) && joins_some(ctx.query) && lists_plain(ctx.query)
            && names_plain(ctx.query)) by {
            reveal(is_asked);
        }
        assert(plain_lines(ctx.query)) by {
            reveal(plain_query);
        }
        lemma_joins_fed(of, made, steps, parts, f, ctx, w, asked, window, lines, join);
    }
    lemma_asked_small(before, of, made, j, ctx, read, asked, w, at, steps, parts, lines, join);
    lemma_grouped_rows(asked, window, parts, g, f, ctx, w, at, of, made, steps, lines, join);
}

/// Each joined row of a window has its ends in the columns that the group reads, and its events a
/// value of each thing of `match`.
#[verifier::spinoff_prover]
proof fn lemma_ends_read<'a, 's, 'p>(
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
    f: Given,
    g: Grouped,
)
    requires
        is_asked(before, of, made, j, ctx, read, asked, w, at),
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        is_grouped(g, f, ctx, w, at, of, made, steps, lines, join),
        is_fed(f, ctx, w, asked, made.window->0, lines, join),
    ensures
        read_members(
            Lowering { rows: false, ..made.first },
            of.l,
            of.bounds->0,
            ctx,
            w,
            at,
            own_of(f, ctx, lines, join),
        ),
        rows_fitted(read_below(made, join), ctx, w, at, own_of(f, ctx, lines, join)),
{
    hide(rows_fitted);
    hide(reads_match);
    hide(has_bounds);
    hide(is_grouped);
    hide(read_matches);
    hide(read_members);
    hide(is_fed);
    hide(ends_fit);
    hide(reads_member);
    hide(is_of);
    hide(reads_time);
    hide(timed_unsplit);
    hide(rows_apart);
    hide(named_apart);
    hide(is_valued);
    hide(is_asked);
    hide(are_tied);
    hide(is_fed_joined);
    hide(is_fed_lone);
    hide(starts_plainly);
    hide(plain_query);
    hide(ordinary_lines);
    hide(lists_plain);
    hide(own_of);
    let window = made.window->0;
    let own = own_of(f, ctx, lines, join);
    lemma_asked_window(before, of, made, j, ctx, read, asked, w, at);
    lemma_asked_first(before, of, made, j, ctx, read, asked, w, at);
    lemma_asked_lines(before, of, made, j, ctx, read, asked, w, at);
    assert(plain_lines(ctx.query)) by {
        reveal(plain_query);
    }
    lemma_row_shape(of, made, steps, parts, ctx, lines, join);
    let first = (of.bounds->0).0;
    let k = lemma_tied_first(of, made, ctx.query, steps, parts, lines, join, first);
    if join.links.len() > 1 {
        assert(is_fed_joined(f, ctx, w, asked, window, lines, join)) by {
            reveal(is_fed);
        }
        lemma_told_apart(of, made, steps, parts, f, ctx, w, asked, window, lines, join);
    }
    lemma_asked_grouped(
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
        f,
        g,
    );
    assert(of.bounds->0 == (first, window.kind, window.seconds as int));
    lemma_rows_read_all(
        Lowering { rows: false, ..made.first },
        of.l,
        f,
        ctx,
        w,
        at,
        asked,
        window,
        lines,
        join,
        first,
        k,
    );
}

/// Each joined row reads what [`lemma_row_reads`] says of one.
#[verifier::spinoff_prover]
proof fn lemma_rows_read_all(
    l: Lowering,
    last: Lowering,
    f: Given,
    ctx: Pages,
    w: World,
    at: Scope,
    asked: Matched,
    window: Window,
    lines: Lines,
    join: Joining,
    first: int,
    k: int,
)
    requires
        read_matches(l, ctx, w, at, own_of(f, ctx, lines, join)),
        ends_fit(ctx),
        window_of(ctx.query) == Some(asked),
        window.kind is Hop ==> asked.kind is Hop,
        last.inputs == join.l.inputs,
        0 < join.links.len() == join.chain.len(),
        join.links.len() == 1 ==> last.inputs@.len() == 1,
        0 <= k < join.chain.len(),
        join.chain[k].0 == first,
        events_at(join.l, first),
        is_fed(f, ctx, w, asked, window, lines, join),
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        plain_lines(ctx.query),
        starts_plainly(ctx.query),
        vars_of(join.links).no_duplicates(),
        vars_of(join.links).to_set() == variables(ctx.query).to_set(),
        1 < join.links.len() ==> join.l.inputs@.len() > 1 && named_apart(
            inputs_at(join.l, join.chain),
        ) && rows_apart(
            inputs_at(join.l, join.chain),
            all_panes(feds_made(lines, ctx, join, f.given), f.panes),
        ),
    ensures
        read_members(
            l,
            last,
            (first, window.kind, window.seconds as int),
            ctx,
            w,
            at,
            own_of(f, ctx, lines, join),
        ),
{
    hide(reads_match);
    hide(reads_member);
    hide(is_of);
    hide(is_fed);
    hide(ends_fit);
    hide(own_of);
    hide(rows_apart);
    hide(named_apart);
    hide(starts_plainly);
    hide(plain_lines);
    let own = own_of(f, ctx, lines, join);
    assert forall|here: Scope, span: Option<Span>, m: Member|
        within(here, at) && #[trigger] is_of(ctx, own, here.row, span, m) implies reads_member(
        l,
        last,
        (first, window.kind, window.seconds as int),
        ctx,
        w,
        here,
        span,
        m,
    ) by {
        assert(reads_match(l, ctx, w, here, span, m));
        lemma_row_reads(l, last, f, ctx, w, asked, window, lines, join, first, k, here, span, m);
    }
}

/// What is asked of the rows that the `group` reads, as `is_grouped` says it.
#[verifier::spinoff_prover]
proof fn lemma_grouped_asks(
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
)
    requires
        is_grouped(g, f, ctx, w, at, of, made, steps, lines, join),
        none_too_large(join.l),
    ensures
        join.links.len() == 1 ==> read_matches(
            Lowering { rows: false, ..made.first },
            ctx,
            w,
            at,
            own_of(f, ctx, lines, join),
        ),
        1 < join.links.len() ==> rows_read(f, ctx, w, at, made, lines, join),
        ends_fit(ctx),
        join.links.len() == 1 ==> rows_fitted(
            read_below(made, join),
            ctx,
            w,
            at,
            own_of(f, ctx, lines, join),
        ),
{
    hide(rows_fitted);
    hide(arguments_ready);
    hide(groups_all_asked);
    hide(in_turn);
    hide(own_of);
    hide(read_matches);
    hide(rows_read);
    hide(ends_fit);
}

/// So each joined row reads what `match` asks of its events, of one input or several.
#[verifier::spinoff_prover]
proof fn lemma_grouped_rows(
    asked: Matched,
    window: Window,
    parts: Seq<Part>,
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
)
    requires
        is_grouped(g, f, ctx, w, at, of, made, steps, lines, join),
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        none_too_large(join.l),
        1 < join.links.len() ==> {
            &&& is_fed_joined(f, ctx, w, asked, window, lines, join)
            &&& vars_of(join.links).no_duplicates()
            &&& named_apart(inputs_at(join.l, join.chain))
            &&& rows_apart(
                inputs_at(join.l, join.chain),
                all_panes(feds_made(lines, ctx, join, f.given), f.panes),
            )
            &&& joins_right(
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
                zeros_of(lines, join.chain),
                f.panes,
            )
            &&& plain_query(ctx)
            &&& ordinary_lines(ctx.query)
            &&& may_lack(ctx.query) == Set::<Text>::empty()
            &&& groups_read(ctx.query).len() == 0
            &&& window_of(ctx.query) == Some(asked)
            &&& values_plain(ctx)
            &&& values_typed(ctx)
        },
    ensures
        read_matches(
            Lowering { rows: false, ..made.first },
            ctx,
            w,
            at,
            own_of(f, ctx, lines, join),
        ),
        rows_fitted(read_below(made, join), ctx, w, at, own_of(f, ctx, lines, join)),
        ends_fit(ctx),
{
    hide(is_grouped);
    hide(own_of);
    hide(read_matches);
    hide(ends_fit);
    hide(rows_read);
    hide(are_tied);
    hide(is_fed_joined);
    hide(rows_apart);
    hide(named_apart);
    hide(feds_made);
    hide(all_panes);
    hide(rows_fitted);
    hide(joins_right);
    hide(plain_query);
    hide(ordinary_lines);
    hide(values_plain);
    hide(values_typed);
    lemma_grouped_asks(g, f, ctx, w, at, of, made, steps, lines, join);
    lemma_tied_some(of, made, ctx.query, steps, parts, lines, join);
    if join.links.len() > 1 {
        lemma_joined_matches(of, made, steps, parts, f, ctx, w, at, asked, window, lines, join);
    }
}

/// Nothing was too large for the lowering that the joins are of, as nothing was for the one that
/// is left: what is too large only grows.
proof fn lemma_tied_small(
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
        none_too_large(of.then),
    ensures
        none_too_large(join.l),
{
}

/// No state that a premise of the source is asked of is one that somebody could choose: each reads
/// the text of the lowering that is left, has no number too large where that one has none, and has no
/// column of an input that it does not have. So nobody can make [`is_fed_so`] false by a lowering
/// that the code never had.
pub(super) proof fn lemma_tied_bounded(
    of: Whole,
    made: Made,
    query: Query,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
    k: int,
)
    requires
        are_tied(of, made, query, steps, parts, lines, join),
        // What `whole::is_whole` says of the lowering that is left.
        of.then == (Lowering { session: of.then.session, ..of.l }),
        none_too_large(of.then),
        0 <= k < query.outcome@.len(),
    ensures
        lower_than(lines.l, of.then),
        lower_than(made.first, of.then),
        lower_than(steps.at[k], of.then),
        lower_than(steps.mid[k], of.then),
        lower_than(made.last, of.then),
        lower_than(join.l, of.then),
{
    let n = query.outcome@.len() as int;
    lemma_steps_before(steps, query.outcome@, made.by, made.grouped, 0, n);
    lemma_steps_before(steps, query.outcome@, made.by, made.grouped, k, n);
    lemma_lower(join.l, of.then);
    lemma_lower_by(made.last, join.l, of.then);
    lemma_lower_by(steps.at[n], Lowering { defined: steps.at[n].defined, ..made.last }, of.then);
    lemma_lower_by(steps.at[k], Lowering { defined: steps.at[k].defined, ..steps.at[n] }, of.then);
    lemma_lower_by(
        steps.mid[k],
        Lowering { defined: steps.mid[k].defined, ..steps.at[n] },
        of.then,
    );
    lemma_lower_by(made.first, Lowering { defined: made.first.defined, ..steps.at[n] }, of.then);
    lemma_lower_by(lines.l, Lowering { rows: false, ..made.first }, of.then);
}

/// Whether a lowering is of the same text as another that is left, with nothing too large and no
/// column of an input that the other does not have.
pub(super) open spec fn lower_than(l: Lowering, end: Lowering) -> bool {
    &&& l.session.source() == end.session.source()
    &&& none_too_large(l)
    &&& l.inputs@.len() == end.inputs@.len()
    &&& forall|i: int|
        0 <= i < l.inputs@.len() ==> input_grows(l.inputs@[i], #[trigger] end.inputs@[i])
}

/// The one that is left is one, with other counts and other values.
proof fn lemma_lower(l: Lowering, end: Lowering)
    requires
        l.session.source() == end.session.source(),
        none_too_large(l),
        l.inputs == end.inputs,
    ensures
        lower_than(l, end),
{
}

/// So is one that has grown to one.
proof fn lemma_lower_by(l: Lowering, is: Lowering, end: Lowering)
    requires
        widens(l, is),
        lower_than(is, end),
    ensures
        lower_than(l, end),
{
    assert forall|i: int| 0 <= i < l.inputs@.len() implies input_grows(
        l.inputs@[i],
        #[trigger] end.inputs@[i],
    ) by {
        assert(input_grows(l.inputs@[i], is.inputs@[i]));
        assert(input_grows(is.inputs@[i], end.inputs@[i]));
    }
}

/// Such a query has an input.
proof fn lemma_tied_some(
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
        0 < join.links.len(),
{
}

/// One joined row of a window has its ends, and its events a value of each thing of `match`.
#[verifier::spinoff_prover]
proof fn lemma_row_reads(
    l: Lowering,
    last: Lowering,
    f: Given,
    ctx: Pages,
    w: World,
    asked: Matched,
    window: Window,
    lines: Lines,
    join: Joining,
    first: int,
    k: int,
    here: Scope,
    span: Option<Span>,
    m: Member,
)
    requires
        reads_match(l, ctx, w, here, span, m),
        is_of(ctx, own_of(f, ctx, lines, join), here.row, span, m),
        ends_fit(ctx),
        window_of(ctx.query) == Some(asked),
        window.kind is Hop ==> asked.kind is Hop,
        last.inputs == join.l.inputs,
        0 < join.links.len() == join.chain.len(),
        join.links.len() == 1 ==> last.inputs@.len() == 1,
        0 <= k < join.chain.len(),
        join.chain[k].0 == first,
        events_at(join.l, first),
        is_fed(f, ctx, w, asked, window, lines, join),
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        plain_lines(ctx.query),
        starts_plainly(ctx.query),
        vars_of(join.links).no_duplicates(),
        vars_of(join.links).to_set() == variables(ctx.query).to_set(),
        1 < join.links.len() ==> join.l.inputs@.len() > 1 && named_apart(
            inputs_at(join.l, join.chain),
        ) && rows_apart(
            inputs_at(join.l, join.chain),
            all_panes(feds_made(lines, ctx, join, f.given), f.panes),
        ),
    ensures
        reads_member(l, last, (first, window.kind, window.seconds as int), ctx, w, here, span, m),
{
    hide(reads_match);
    hide(has_bounds);
    hide(is_valued);
    hide(is_fed_joined);
    hide(is_fed_lone);
    hide(starts_plainly);
    hide(plain_lines);
    hide(own_of);
    hide(rows_apart);
    hide(named_apart);
    hide(joined);
    hide(spans_of);
    let own = own_of(f, ctx, lines, join);
    let i = choose|i: int| 0 <= i < spans(ctx).len() && spans(ctx)[i] == span;
    let sp = spans_of(ctx, asked)[i];
    assert(span == Some(sp) && spans_of(ctx, asked).contains(sp));
    let t = choose|t: Tuple| t.row == here.row && #[trigger] own(span)(t, m);
    assert(lists_names(ctx.query) || is_valued(ctx, span, m)) by {
        reveal(reads_match);
    }
    lemma_row_valued(f, ctx, w, asked, window, lines, join, sp, m);
    if join.links.len() == 1 {
        lemma_lone_row_ends(last, f, ctx, w, asked, window, lines, join, first, here, t, sp, m);
    } else {
        lemma_joined_row_ends(last, f, ctx, w, asked, window, lines, join, k, here, t, sp, m);
    }
}

/// How many inputs the joins have, each once, and that they are of the variables of the query.
#[verifier::spinoff_prover]
proof fn lemma_row_shape(
    of: Whole,
    made: Made,
    steps: Steps,
    parts: Seq<Part>,
    ctx: Pages,
    lines: Lines,
    join: Joining,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        starts_plainly(ctx.query),
        joins_some(ctx.query),
        lists_plain(ctx.query),
    ensures
        joins_each(join),
        0 < join.links.len() == join.chain.len(),
        join.links.len() == 1 ==> join.l.inputs@.len() == 1 && vars_of(join.links).no_duplicates(),
        vars_of(join.links).to_set() == variables(ctx.query).to_set(),
{
    hide(lists_plain);
    lemma_tied_joins(of, made, ctx.query, steps, parts, lines, join);
    lemma_all_vars(ctx.query, lines, join);
}

/// Whether each input is one of the joins.
spec fn joins_each(join: Joining) -> bool {
    forall|k: usize| k < join.l.inputs@.len() ==> #[trigger] super::stood::is_joined(join.chain, k)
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
    lemma_ends_read(before, of, made, j, ctx, read, asked, w, at, steps, parts, lines, join, f, g);
    lemma_asked_keys(before, of, made, j, ctx, read, asked, w, at);
    lemma_windows_alike(ctx);
    lemma_grouped_totals(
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
        f,
        g,
    );
    lemma_by_keys(
        steps,
        Lowering { rows: false, ..made.first },
        of.l,
        made.last,
        of.bounds,
        ctx,
        g.m,
        w,
        at,
        made.keys,
        made.outcomes.aggregates@ + of.counts,
        aims_of(ctx.query.outcome@, g.m),
        own_of(f, ctx, lines, join),
    );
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
            aims_of(ctx.query.outcome@, g.m),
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
            zeros_of(lines, join.chain),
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
        aims_of(ctx.query.outcome@, g.m),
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
        zeros_of(lines, join.chain),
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
        super::joins::pivot_of(made.window->0.kind) is None,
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
        starts_plainly(ctx.query),
        joins_some(ctx.query),
        lists_plain(ctx.query),
        plain_lines(ctx.query),
        names_plain(ctx.query),
        made.window is None,
        is_fed_all(f, ctx, w, at, of, steps, lines, join),
        1 < join.links.len(),
        plain_query(ctx),
        match_by(ctx.query).len() == 0,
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
            zeros_of(lines, join.chain),
        ),
{
    reveal(is_fed_all);
    lemma_tied_joins(of, made, ctx.query, steps, parts, lines, join);
    lemma_all_vars(ctx.query, lines, join);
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
    lemma_zeros_told(of, made, steps, parts, ctx, keeps(ctx, None), lines, join, f.given);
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
    &&& match_by(ctx.query).len() == 0
    &&& in_turn(ctx.query.outcome@, 0)
    &&& are_lines(made.first, ctx.query.outcome@, false)
    &&& lines_covered(ctx.query.condition@)
    &&& asks_each(
        ctx.query,
    )
    // The lowering, where its code is not proved.
    &&& joins_some(ctx.query)
    &&& names_plain(ctx.query)
    &&& lists_plain(ctx.query)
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
        match_by(ctx.query).len() == 0,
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
        starts_plainly(ctx.query),
        joins_some(ctx.query),
        lists_plain(ctx.query),
        window_of(ctx.query) is None,
        match_by(ctx.query).len() == 0,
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
        zeros_of(lines, join.chain),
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
        starts_plainly(ctx.query),
        joins_some(ctx.query),
        lists_plain(ctx.query),
        window_of(ctx.query) is None,
        match_by(ctx.query).len() == 0,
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
        zeros_of(lines, join.chain),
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
