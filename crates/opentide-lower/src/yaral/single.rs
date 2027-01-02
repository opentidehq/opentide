//! The rows of an ordinary query with one event variable, which nothing joins.
//!
//! Its plan has the rows of the one input as they are (`whole::lone_as`): their columns have no
//! variable's name before them, and the placeholders that the lines give are columns beside them.
//! So the theorems of the joins say nothing of it, and this module says the same of it.
//!
//! What is proved ([`lemma_lone_windows`]): with `match .. over` a tumbling or hopping window, the
//! rows of the plan are those of the groups that the meaning makes of the events, for which
//! `condition` is met, as `entire::lemma_query_windows` has it of several variables. And
//! ([`lemma_lone_events`]) the same without `match`, as `entire::lemma_query_events`. The premises
//! ([`lone_right`], [`lone_all_right`]) are those of the joins without what is asked of the joins
//! themselves (`linked::all_told`): one input has no keys and no tests.
//!
//! Left out: a single variable that is a data table's or the graph's with a window, as its rows
//! have no time.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Table, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, value_at};
use opentide_yaral::reading::{Part, Window as Matched};
use vstd::prelude::*;

use super::chosen::{
    all_picks, lemma_filter_same, lemma_picks_named, lemma_spread_from, passes_upto, spread,
};
use super::conditions::are_conditions;
use super::entire::{
    all_alone, are_groups_of, are_rows_of, at_window, each_alone, events_read, gives_detections,
    group_reads, in_window, lemma_all_windows, lemma_alone_groups, lemma_found_rows_of, orders,
    rows_of_members,
};
use super::event_row::lines_leave_room;
use super::fed::{Fed, fed_right, held_by, own_hold};
use super::fits::proved_in;
use super::found_events::{events_ask, events_found};
use super::found_groups::{are_found_of, are_joined, groups_ask};
use super::group_row::{comes_before, in_turn};
use super::grouped::{Aim, members_at};
use super::grouping::{are_keys, are_said, names_of};
use super::joins::in_blocks;
use super::kept_once::{are_kept_ids, events_stand};
use super::lines::{Steps, columns_of, steps_through};
use super::linked::{Chained, Said, agreed, held_of, input_at};
use super::matched::{along, lemma_along_filter, matched};
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::{groups_read, unnested};
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{
    Bound, Ctx as Pages, Member, Picks, joined, options, rows_of, source_of,
};
use super::meaning::stages::groups::{
    Group, Span, all_intervals, keeps, meets, nanos, spans_of, step_name, window_of,
};
use super::meaning::stages::reads::{match_by, variables};
use super::members::{
    each_holds, lemma_members_rows, member_of, options_of, row_of_member, sifted_of, stands,
};
use super::ordinary::{
    Made as Lines, finds_inputs, inputs_right, joins_all, lemma_all_fed, lemma_all_handed,
    lines_from, made_right, ordinary_lines, zeros_right,
};
use super::paired::{joint, lemma_first_rows};
use super::plans::{are_behind, are_steps, has_copies};
use super::query::{Outcomes, Window};
use super::read_rows::{lemma_options, lemma_read_rows, reads_over, row_is};
use super::sifted::lemma_kept_twice;
use super::spans::{
    Lie, lemma_event_time, lemma_kept_rows, lemma_one_window, lemma_own_spans, lemma_stamped, lies,
    own_starts, span_at, stamped, starts_at, window_rows,
};
use super::stood::{all_given, lemma_all_stood, plain_query};
use super::tail::After;
use super::whole::{
    Whole, are_events_of, below, gives_events_of, is_whole, lemma_whole_events, lemma_whole_groups,
};
use super::windowed::{
    any_row, clocked, lemma_options_kept, lemma_paned_below, starts_some, time_of,
};
use super::windows::{hops_over, timed, tumbles};
use super::{Ctx, Lowering};
use crate::form::{Predicate, Term};
use crate::made::says_plan;
use crate::told::rows::within;
use opentide_core::ByteSpan;

verus! {

// ---- The rows of the one input
/// Whether a plan is that of the rows of an input with the windows of `match` on them, and nothing
/// above.
pub(super) open spec fn feeds_lone(f: Fed, l: Lie, seconds: int, j: formal::Json) -> bool {
    exists|k: formal::Json| #[trigger]
        reads_over(f.reads.input, k, f.base, f.reads.bound, f.tests) && windows_on(l, seconds, j, k)
}

/// Whether a plan has the blocks or hops of a window on the rows of another.
pub(super) open spec fn windows_on(l: Lie, seconds: int, j: formal::Json, k: formal::Json) -> bool {
    if l.hop {
        hops_over(j, k, "$time"@, seconds, (step_name(seconds), "yaral:hop_origin"@))
    } else {
        tumbles(j, k, "$time"@, seconds, "yaral:tumbling_origin"@)
    }
}

/// Whether a row is that of an event and copy in the window that starts at a time.
pub(super) open spec fn lone_row(f: Fed, l: Lie, start: int, u: Tuple, b: Bound) -> bool {
    exists|low: Tuple| #[trigger]
        row_is(f.reads, low, b) && own_starts(l, time_of()(low.row)).contains(start) && u
            == stamped(l, low, start)
}

/// The same as `members::row_of_member` asks it of the inputs.
pub(super) open spec fn lone_own(f: Fed, l: Lie, start: int) -> spec_fn(int, Tuple, Bound) -> bool {
    |i: int, u: Tuple, b: Bound| lone_row(f, l, start, u, b)
}

/// Whether a row is that of a member in a window.
pub(super) open spec fn lone_in(ctx: Pages, vars: Seq<Text>, f: Fed, l: Lie) -> spec_fn(
    Option<Span>,
) -> spec_fn(Tuple, Member) -> bool {
    |span: Option<Span>|
        row_of_member(
            ctx,
            vars,
            lone_own(
                f,
                l,
                match span {
                    Some(sp) => sp.start,
                    None => 0,
                },
            ),
        )
}

/// The rows below the windows are of events that have the time that `$time` says.
#[verifier::spinoff_prover]
proof fn lemma_low_times(
    ctx: Pages,
    sp: Span,
    var: Text,
    f: Fed,
    l: Lie,
    low: Table,
    bs: Seq<Bound>,
)
    requires
        clocked(ctx, var, f, Some(l)),
        variables(ctx.query).contains(var),
        rows_of(ctx, var).len() == f.reads.events.len(),
        along(low, bs, |t: Tuple, b: Bound| row_is(f.reads, t, b)),
    ensures
        forall|i: int|
            0 <= i < low.len() ==> {
                let t = time_of()((#[trigger] low[i]).row);
                &&& all_intervals(ctx).contains((t, t))
                &&& meets(sp, t, t) == keeps(ctx, Some(sp))(
                    var,
                    rows_of(ctx, var)[bs[i].row as int],
                )
                &&& row_is(f.reads, low[i], bs[i])
            },
{
    let is = |t: Tuple, b: Bound| row_is(f.reads, t, b);
    assert forall|i: int| 0 <= i < low.len() implies {
        let t = time_of()((#[trigger] low[i]).row);
        &&& all_intervals(ctx).contains((t, t))
        &&& meets(sp, t, t) == keeps(ctx, Some(sp))(var, rows_of(ctx, var)[bs[i].row as int])
        &&& row_is(f.reads, low[i], bs[i])
    } by {
        assert(is(low[i], bs[i]));
        assert(row_is(f.reads, low[i], bs[i]));
        assert(bs[i].row < f.reads.events.len());
        let t = rows_of(ctx, var)[bs[i].row as int].time->0;
        assert(timed(low[i].row, "$time"@, t));
        assert(time_of()(low[i].row) == t);
        lemma_event_time(ctx, var, bs[i].row as int, t);
    }
}

/// Each row with a window is in one that the meaning has.
#[verifier::spinoff_prover]
proof fn lemma_lone_known(ctx: Pages, window: Matched, l: Lie, low: Table, rows: Table)
    requires
        lies(ctx.base.env, window, l),
        rows == spread(low, window_rows(l, time_of())),
        forall|i: int|
            0 <= i < low.len() ==> all_intervals(ctx).contains(
                (time_of()((#[trigger] low[i]).row), time_of()(low[i].row)),
            ),
    ensures
        forall|i: int|
            0 <= i < rows.len() ==> starts_some(
                ctx,
                window,
                value_at((#[trigger] rows[i]).row, "$ws"@),
            ),
{
    let each = window_rows(l, time_of());
    assert forall|i: int| 0 <= i < rows.len() implies starts_some(
        ctx,
        window,
        value_at((#[trigger] rows[i]).row, "$ws"@),
    ) by {
        let (n, k) = lemma_spread_from(low, each, i);
        let t = time_of()(low[n].row);
        let start = own_starts(l, t)[k];
        assert(rows[i] == stamped(l, low[n], start));
        assert(own_starts(l, t).contains(start));
        lemma_stamped(l, low[n], start);
        lemma_own_spans(ctx, window, l, t, span_at(l, start));
        assert(spans_of(ctx, window).contains(span_at(l, start)));
    }
}

/// The rows of one window are those of the events that it keeps.
#[verifier::spinoff_prover]
proof fn lemma_lone_window(
    ctx: Pages,
    window: Matched,
    sp: Span,
    var: Text,
    f: Fed,
    l: Lie,
    rows: Table,
    low: Table,
    bs: Seq<Bound>,
)
    requires
        clocked(ctx, var, f, Some(l)),
        variables(ctx.query).contains(var),
        lies(ctx.base.env, window, l),
        spans_of(ctx, window).contains(sp),
        rows_of(ctx, var).len() == f.reads.events.len(),
        rows == spread(low, window_rows(l, time_of())),
        along(low, bs, |t: Tuple, b: Bound| row_is(f.reads, t, b)),
    ensures
        forall|i: int|
            0 <= i < rows.len() ==> starts_some(
                ctx,
                window,
                value_at((#[trigger] rows[i]).row, "$ws"@),
            ),
        along(
            rows.filter(starts_at(sp.start)),
            bs.filter(|b: Bound| keeps(ctx, Some(sp))(var, rows_of(ctx, var)[b.row as int])),
            |u: Tuple, b: Bound| lone_row(f, l, sp.start, u, b),
        ),
{
    let times = time_of();
    let is = |t: Tuple, b: Bound| row_is(f.reads, t, b);
    let kept = |b: Bound| keeps(ctx, Some(sp))(var, rows_of(ctx, var)[b.row as int]);
    let near = |t: Tuple| meets(sp, times(t.row), times(t.row));
    lemma_low_times(ctx, sp, var, f, l, low, bs);
    lemma_lone_known(ctx, window, l, low, rows);
    lemma_kept_rows(ctx, window, l, sp, low, times);
    lemma_along_filter(low, bs, is, near, kept);
    lemma_filter_same(low, near, |t: Tuple| meets(sp, times(t.row), times(t.row)));
    let own = |u: Tuple, b: Bound| lone_row(f, l, sp.start, u, b);
    let (some, few) = (rows.filter(starts_at(sp.start)), low.filter(near));
    assert forall|i: int| 0 <= i < some.len() implies own(
        #[trigger] some[i],
        bs.filter(kept)[i],
    ) by {
        assert(some[i] == stamped(l, few[i], sp.start));
        assert(is(few[i], bs.filter(kept)[i]));
        assert(row_is(f.reads, few[i], bs.filter(kept)[i]));
        assert(low.filter(near).contains(few[i]));
        low.lemma_filter_contains_rev(near, few[i]);
        let m = choose|m: int| 0 <= m < low.len() && low[m] == few[i];
        assert(all_intervals(ctx).contains((times(low[m].row), times(low[m].row))));
        lemma_own_spans(ctx, window, l, times(low[m].row), sp);
    }
}

/// The rows of the plan that are in one window: the events and copies of the variable that the
/// window keeps and of which the lines hold.
#[verifier::spinoff_prover]
proof fn lemma_lone_rows(
    ctx: Pages,
    window: Matched,
    sp: Span,
    var: Text,
    f: Fed,
    l: Lie,
    seconds: int,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
)
    requires
        feeds_lone(f, l, seconds, j),
        fed_right(ctx, any_row(), var, f),
        clocked(ctx, var, f, Some(l)),
        variables(ctx.query).contains(var),
        f.reads.world.env == ctx.base.env,
        lies(ctx.base.env, window, l),
        spans_of(ctx, window).contains(sp),
        window.seconds == Some(seconds as i64),
        0 < seconds <= i64::MAX,
        nanos(seconds) <= i64::MAX,
        says_plan(j, p),
        within(at, f.reads.at),
    ensures
        table(f.reads.world, p, at) matches Ok(rows) ==> (forall|i: int|
            0 <= i < rows.len() ==> starts_some(
                ctx,
                window,
                value_at((#[trigger] rows[i]).row, "$ws"@),
            )) && matched(
            rows.filter(starts_at(sp.start)),
            options(ctx, var, keeps(ctx, Some(sp))).filter(own_hold(f)),
            |u: Tuple, b: Bound| lone_row(f, l, sp.start, u, b),
        ),
{
    let k = choose|k: formal::Json| #[trigger]
        reads_over(f.reads.input, k, f.base, f.reads.bound, f.tests) && windows_on(
            l,
            seconds,
            j,
            k,
        );
    let keep = keeps(ctx, Some(sp));
    let kept = |b: Bound| keep(var, rows_of(ctx, var)[b.row as int]);
    let every = options(ctx, var, any_row());
    let hold = own_hold(f);
    let own = |u: Tuple, b: Bound| lone_row(f, l, sp.start, u, b);
    lemma_options_kept(ctx, var, keep);
    let both = |b: Bound| hold(b) && kept(b);
    lemma_kept_twice(every, hold, kept, both);
    lemma_kept_twice(every, kept, hold, both);
    assert(options(ctx, var, keep).filter(hold) == every.filter(hold).filter(kept));
    if let Ok(rows) = table(f.reads.world, p, at) {
        let (low, bs) = lemma_paned_below(ctx, window, var, f, l, seconds, j, k, p, at);
        lemma_lone_window(ctx, window, sp, var, f, l, rows, low, bs);
        opentide_semantics::algebra::seqs::lemma_filter_permuted(bs, every.filter(hold), kept);
        assert(along(rows.filter(starts_at(sp.start)), bs.filter(kept), own));
    }
}

// ---- The members of one variable
/// What is asked of the lines of a query with one variable: what the lowering made of them, and
/// what the source gives for them.
pub(super) open spec fn lone_lines(
    m: Lines,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    ctx: Pages,
    keep: spec_fn(Text, Source) -> bool,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
) -> bool {
    &&& vars.len() == 1 && chain.len() == 1 && feds.len() == 1
    &&& zeros_right(m, ctx, chain, vars, feds, zeros)
    &&& made_right(m, ctx.query)
    &&& finds_inputs(m.was, ctx.query)
    &&& joins_all(m, ctx, l, chain, vars, feds)
    &&& inputs_right(m, ctx, keep, chain, vars, feds)
    &&& vars.to_set() == variables(ctx.query).to_set()
}

/// One variable shares nothing with another: what the joins would test holds of any choice.
proof fn lemma_lone_agreed(
    l: Lowering,
    events: super::query::Events,
    window: Option<Window>,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    x: Said,
    p: Picks,
)
    requires
        chain.len() == 1,
    ensures
        agreed(l, events, window, chain, vars, w, x, p),
{
}

/// The lines of the query hold of a choice of its one event where the tests of its input do.
#[verifier::spinoff_prover]
proof fn lemma_lone_stood(
    m: Lines,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    ctx: Pages,
    any: spec_fn(Text, Source) -> bool,
    keep: spec_fn(Text, Source) -> bool,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
)
    requires
        plain_query(ctx),
        ordinary_lines(ctx.query),
        lone_lines(m, l, chain, vars, ctx, any, feds, zeros),
        forall|q: Picks| #[trigger]
            all_picks(vars, options_of(ctx, keep)).contains(q) ==> all_given(ctx, q),
    ensures
        forall|q: Picks| #[trigger]
            all_picks(vars, options_of(ctx, keep)).contains(q) ==> each_holds(
                vars,
                held_by(vars, feds),
            )(q) == stands(ctx, member_of(ctx, q)),
{
    let x = Said { held: held_of(l, feds), ..arbitrary() };
    lemma_all_handed(m, ctx, keep, l, chain, vars, feds, zeros, x);
    let of = lines_from(m, l, chain, zeros);
    lemma_all_stood(l, m.last, None, ctx, keep, chain, vars, feds, w, x, of);
    assert forall|q: Picks| #[trigger]
        all_picks(vars, options_of(ctx, keep)).contains(q) implies each_holds(
        vars,
        held_by(vars, feds),
    )(q) == stands(ctx, member_of(ctx, q)) by {
        lemma_lone_agreed(l, m.last, None, chain, vars, w, x, q);
    }
}

/// Rows that are those of the events of one variable are those of the members.
#[verifier::spinoff_prover]
proof fn lemma_lone_members(
    ctx: Pages,
    keep: spec_fn(Text, Source) -> bool,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    own: spec_fn(int, Tuple, Bound) -> bool,
    rows: Table,
)
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        vars.len() == 1,
        feds.len() == 1,
        vars.to_set() == variables(ctx.query).to_set(),
        matched(
            rows,
            options(ctx, vars[0], keep).filter(own_hold(feds[0])),
            |u: Tuple, b: Bound| own(0, u, b),
        ),
        forall|q: Picks| #[trigger]
            all_picks(vars, options_of(ctx, keep)).contains(q) ==> each_holds(
                vars,
                held_by(vars, feds),
            )(q) == stands(ctx, member_of(ctx, q)),
    ensures
        matched(rows, joined(ctx, keep), row_of_member(ctx, vars, own)),
{
    let hold = held_by(vars, feds);
    let of = sifted_of(options_of(ctx, keep), hold);
    let any = |k: int, q: Picks| true;
    let all = options(ctx, vars[0], keep);
    let by = |b: Bound| hold(vars[0], b);
    assert forall|k: int| 0 <= k < all.len() implies own_hold(feds[0])(#[trigger] all[k]) == by(
        all[k],
    ) by {
        assert(vars[0] == vars[0]);
    }
    lemma_filter_same(all, own_hold(feds[0]), by);
    assert(of(vars[0]) == all.filter(own_hold(feds[0])));
    lemma_first_rows(vars, of, own, any, rows);
    lemma_members_rows(ctx, keep, vars, rows, own, hold, any);
}

// ---- With a window
/// What the plan of a query with one variable and a tumbling or hopping window is made of and
/// reads: `entire::joins_right` of one input.
pub(super) open spec fn lone_right(
    m: Lines,
    l: Lowering,
    window: Window,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    ctx: Pages,
    asked: Matched,
    lie: Lie,
    j: formal::Json,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
) -> bool {
    &&& lone_lines(m, l, chain, vars, ctx, any_row(), feds, zeros)
    &&& lone_given(window, vars, w, s, ctx, asked, lie, j, feds)
}

/// What of that is of the source and of the window.
pub(super) open spec fn lone_given(
    window: Window,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    ctx: Pages,
    asked: Matched,
    lie: Lie,
    j: formal::Json,
    feds: Seq<Fed>,
) -> bool {
    &&& forall|sp: Span, q: Picks|
        #![trigger spans_of(ctx, asked).contains(sp), all_given(ctx, q)]
        spans_of(ctx, asked).contains(sp) && all_picks(
            vars,
            options_of(ctx, keeps(ctx, Some(sp))),
        ).contains(q) ==> all_given(ctx, q)
    &&& in_blocks(window)
    &&& 0 < window.seconds
    &&& nanos(window.seconds as int) <= i64::MAX
    &&& asked.seconds == Some(window.seconds)
    &&& lies(ctx.base.env, asked, lie)
    &&& w.env == ctx.base.env
    &&& feeds_lone(feds[0], lie, window.seconds as int, j)
    &&& clocked(ctx, vars[0], feds[0], Some(lie))
    &&& feds[0].reads.world == w
    &&& feds[0].reads.at == s
}

/// Which window a row is in: the one whose start stands in its column.
spec fn lone_by(ctx: Pages, asked: Matched) -> spec_fn(Tuple) -> Option<Span> {
    |t: Tuple|
        Some(
            choose|sp: Span| #[trigger]
                spans_of(ctx, asked).contains(sp) && value_at(t.row, "$ws"@) == Value::Time(
                    sp.start,
                ),
        )
}

/// The rows of a window by their start are those by [`lone_by`].
#[verifier::spinoff_prover]
proof fn lemma_lone_by(ctx: Pages, asked: Matched, lie: Lie, sp: Span, rows: Table)
    requires
        lies(ctx.base.env, asked, lie),
        spans_of(ctx, asked).contains(sp),
        forall|i: int|
            0 <= i < rows.len() ==> starts_some(
                ctx,
                asked,
                value_at((#[trigger] rows[i]).row, "$ws"@),
            ),
    ensures
        at_window(rows, lone_by(ctx, asked), Some(sp)) == rows.filter(starts_at(sp.start)),
        forall|i: int|
            0 <= i < rows.len() ==> lone_by(ctx, asked)(#[trigger] rows[i]) is Some && spans_of(
                ctx,
                asked,
            ).contains(lone_by(ctx, asked)(rows[i])->0),
{
    let by = lone_by(ctx, asked);
    let here = in_window(by, Some(sp));
    let inside = starts_at(sp.start);
    assert forall|i: int| 0 <= i < rows.len() implies inside(#[trigger] rows[i]) == here(rows[i])
        && spans_of(ctx, asked).contains(by(rows[i])->0) by {
        assert(starts_some(ctx, asked, value_at(rows[i].row, "$ws"@)));
        let found = by(rows[i])->0;
        assert(spans_of(ctx, asked).contains(found) && value_at(rows[i].row, "$ws"@) == Value::Time(
            found.start,
        ));
        lemma_one_window(ctx, asked, lie, found, sp);
    }
    lemma_filter_same(rows, inside, here);
}

/// The rows of the plan that are in one window are those of its members.
#[verifier::spinoff_prover]
proof fn lemma_lone_at(
    m: Lines,
    l: Lowering,
    window: Window,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    ctx: Pages,
    asked: Matched,
    lie: Lie,
    sp: Span,
    j: formal::Json,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
    p: means::Plan,
    at: Scope,
)
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        plain_query(ctx),
        ordinary_lines(ctx.query),
        lone_right(m, l, window, chain, vars, w, s, ctx, asked, lie, j, feds, zeros),
        spans_of(ctx, asked).contains(sp),
        says_plan(j, p),
        within(at, s),
    ensures
        table(w, p, at) matches Ok(rows) ==> {
            let by = lone_by(ctx, asked);
            &&& matched(
                at_window(rows, by, Some(sp)),
                joined(ctx, keeps(ctx, Some(sp))),
                lone_in(ctx, vars, feds[0], lie)(Some(sp)),
            )
            &&& forall|i: int|
                0 <= i < rows.len() ==> by(#[trigger] rows[i]) is Some && spans_of(
                    ctx,
                    asked,
                ).contains(by(rows[i])->0)
        },
{
    let (keep, f) = (keeps(ctx, Some(sp)), feds[0]);
    lemma_all_fed(m, ctx, any_row(), l, chain, vars, feds, zeros);
    assert(fed_right(ctx, any_row(), vars[0], f));
    assert(variables(ctx.query).contains(vars[0])) by {
        assert(vars.to_set().contains(vars[0]));
    }
    lemma_lone_rows(ctx, asked, sp, vars[0], f, lie, window.seconds as int, j, p, at);
    lemma_lone_stood(m, l, chain, vars, w, ctx, any_row(), keep, feds, zeros);
    if let Ok(rows) = table(w, p, at) {
        lemma_lone_by(ctx, asked, lie, sp, rows);
        let own = lone_own(f, lie, sp.start);
        let some = rows.filter(starts_at(sp.start));
        let want = options(ctx, vars[0], keep).filter(own_hold(f));
        assert(matched(some, want, |u: Tuple, b: Bound| own(0, u, b))) by {
            let one = |u: Tuple, b: Bound| lone_row(f, lie, sp.start, u, b);
            let two = |u: Tuple, b: Bound| own(0, u, b);
            assert(one =~= two);
        }
        lemma_lone_members(ctx, keep, vars, feds, own, some);
    }
}

/// The rows of the plan: each is of a member in one window of the query, and the members of each
/// window are those that the meaning has, in some order.
#[verifier::spinoff_prover]
proof fn lemma_lone_all(
    m: Lines,
    l: Lowering,
    window: Window,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    ctx: Pages,
    asked: Matched,
    lie: Lie,
    j: formal::Json,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
    p: means::Plan,
    at: Scope,
) -> (r: (Seq<Option<Span>>, Seq<Member>, spec_fn(Option<Span>) -> Seq<Member>))
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        plain_query(ctx),
        ordinary_lines(ctx.query),
        lone_right(m, l, window, chain, vars, w, s, ctx, asked, lie, j, feds, zeros),
        window_of(ctx.query) == Some(asked),
        spans_of(ctx, asked).len() > 0,
        says_plan(j, p),
        within(at, s),
    ensures
        table(w, p, at) matches Ok(rows) ==> {
            &&& rows_of_members(ctx, lone_in(ctx, vars, feds[0], lie), r.0, r.1, rows)
            &&& forall|span: Option<Span>| #[trigger]
                members_at(r.0, r.1, r.1.len(), span) == (r.2)(span)
            &&& orders(ctx, r.2)
        },
{
    let by = lone_by(ctx, asked);
    let own = lone_in(ctx, vars, feds[0], lie);
    let all = spans_of(ctx, asked);
    if let Ok(rows) = table(w, p, at) {
        assert forall|sp: Span| #[trigger] all.contains(sp) implies matched(
            at_window(rows, by, Some(sp)),
            joined(ctx, keeps(ctx, Some(sp))),
            own(Some(sp)),
        ) by {
            lemma_lone_at(
                m,
                l,
                window,
                chain,
                vars,
                w,
                s,
                ctx,
                asked,
                lie,
                sp,
                j,
                feds,
                zeros,
                p,
                at,
            );
        }
        assert(all.contains(all[0]));
        lemma_lone_at(
            m,
            l,
            window,
            chain,
            vars,
            w,
            s,
            ctx,
            asked,
            lie,
            all[0],
            j,
            feds,
            zeros,
            p,
            at,
        );
        lemma_all_windows(ctx, asked, rows, by, own)
    } else {
        (Seq::empty(), Seq::empty(), |span: Option<Span>| Seq::empty())
    }
}

/// The rows of an ordinary query with one variable and `match .. over` a tumbling or hopping
/// window, before what it says after its `condition`: those of `entire::lemma_query_windows`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_lone_windows(
    steps: Steps,
    ctx: Pages,
    listed: bool,
    m: int,
    w: World,
    read: Lowering,
    whole: Whole,
    j: formal::Json,
    keys: Seq<(String, Term)>,
    window: Window,
    outcomes: Outcomes,
    aims: Seq<Aim>,
    filters: Seq<(Predicate, ByteSpan)>,
    parts: Seq<Part>,
    lines: Lines,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    s: Scope,
    asked: Matched,
    lie: Lie,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
    p: means::Plan,
    at: Scope,
) -> (r: (means::Plan, Scope))
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        plain_query(ctx),
        ordinary_lines(ctx.query),
        window_of(ctx.query) == Some(asked),
        !(asked.kind is After) && !(asked.kind is Before),
        match_by(ctx.query).len() > 0,
        spans_of(ctx, asked).len() > 0,
        steps_through(steps, ctx.query.outcome@, listed, true),
        listed || m == ctx.query.outcome@.len(),
        proved_in(steps.at[0]),
        columns_of(outcomes) == steps.made[ctx.query.outcome@.len() as int],
        comes_before(steps.at[ctx.query.outcome@.len() as int], read),
        are_conditions(
            steps.at[ctx.query.outcome@.len() as int],
            read,
            Ctx::Grouped,
            filters,
            parts,
            ctx.query.condition@,
        ),
        is_whole(whole, j, Some(keys), Some(window), outcomes, filters),
        !whole.beside,
        lone_right(lines, l, window, chain, vars, w, s, ctx, asked, lie, whole.from, feds, zeros),
        forall|by: Seq<(String, Term)>| #[trigger]
            are_keys(whole.l, keys, whole.bounds, by) && are_said(by) ==> group_reads(
                steps,
                read,
                ctx,
                m,
                w,
                at,
                by,
                outcomes.aggregates@ + whole.counts,
                aims,
                lone_in(ctx, vars, feds[0], lie),
                values,
                good,
            ),
        w.env == ctx.base.env,
        within(at, s),
        says_plan(whole.mid, p),
    ensures
        says_plan(whole.from, r.0),
        within(r.1, at),
        table(w, r.0, r.1) is Err ==> table(w, p, at) is Err,
        are_behind(j, whole.mid, whole.steps),
        are_steps(whole.then, whole.steps, false, whole.tail, whole.counted),
        table(w, r.0, r.1) is Ok ==> (table(w, p, at) matches Ok(out) && are_rows_of(
            read,
            ctx,
            m,
            w,
            at,
            out,
        )),
{
    let (by, source, there) = lemma_whole_groups(
        steps,
        read,
        ctx,
        listed,
        m,
        w,
        whole,
        j,
        keys,
        Some(window),
        outcomes,
        aims,
        filters,
        parts,
        p,
        at,
    );
    if let Ok(rows) = table(w, source, there) {
        let (windows, members, of) = lemma_lone_all(
            lines,
            l,
            window,
            chain,
            vars,
            w,
            s,
            ctx,
            asked,
            lie,
            whole.from,
            feds,
            zeros,
            source,
            there,
        );
        let own = lone_in(ctx, vars, feds[0], lie);
        assert(rows_of_members(ctx, own, windows, members, rows));
        let made = outcomes.aggregates@ + whole.counts;
        assert(group_reads(steps, read, ctx, m, w, at, by, made, aims, own, values, good));
        assert(are_joined(
            read,
            ctx,
            m,
            w,
            at,
            by,
            made,
            aims,
            windows,
            members,
            values,
            good,
            rows,
        ));
        let out = table(w, p, at)->Ok_0;
        assert(are_found_of(read, ctx, m, w, at, windows, members, out));
        lemma_found_rows_of(read, ctx, m, w, at, own, windows, members, of, rows, out);
    }
    (source, there)
}

// ---- Without a window
/// Whether a row is that of an event and copy, as `members::row_of_member` asks it of the inputs.
pub(super) open spec fn lone_all_own(f: Fed) -> spec_fn(int, Tuple, Bound) -> bool {
    |i: int, u: Tuple, b: Bound| row_is(f.reads, u, b)
}

/// What is of the source in a query with one variable and no window.
pub(super) open spec fn lone_all_given(
    vars: Seq<Text>,
    w: World,
    s: Scope,
    ctx: Pages,
    j: formal::Json,
    feds: Seq<Fed>,
) -> bool {
    let f = feds[0];
    &&& forall|q: Picks| #[trigger]
        all_picks(vars, options_of(ctx, keeps(ctx, None))).contains(q) ==> all_given(ctx, q)
    &&& reads_over(f.reads.input, j, f.base, f.reads.bound, f.tests)
    &&& f.reads.world == w
    &&& f.reads.at == s
}

/// The rows of the plan are those of the members.
#[verifier::spinoff_prover]
proof fn lemma_lone_every(
    m: Lines,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    ctx: Pages,
    j: formal::Json,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
    p: means::Plan,
    at: Scope,
)
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        plain_query(ctx),
        ordinary_lines(ctx.query),
        lone_lines(m, l, chain, vars, ctx, keeps(ctx, None), feds, zeros),
        lone_all_given(vars, w, s, ctx, j, feds),
        says_plan(j, p),
        within(at, s),
    ensures
        table(w, p, at) matches Ok(rows) ==> matched(
            rows,
            joined(ctx, keeps(ctx, None)),
            row_of_member(ctx, vars, lone_all_own(feds[0])),
        ),
{
    let (keep, f, var) = (keeps(ctx, None), feds[0], vars[0]);
    lemma_all_fed(m, ctx, keep, l, chain, vars, feds, zeros);
    assert(fed_right(ctx, keep, var, f));
    let low = lemma_read_rows(f.reads, unnested(ctx.query, var), f.tests, f.hold, f.base, j, p, at);
    lemma_options(ctx, var, f.reads.events, keep);
    lemma_lone_stood(m, l, chain, vars, w, ctx, keep, keep, feds, zeros);
    if let Ok(rows) = table(w, p, at) {
        assert(table(w, low.0, low.1) == Ok::<_, opentide_semantics::env::Stop>(f.reads.events));
        let own = lone_all_own(f);
        let one = |t: Tuple, b: Bound| row_is(f.reads, t, b);
        let two = |u: Tuple, b: Bound| own(0, u, b);
        assert(one =~= two);
        lemma_lone_members(ctx, keep, vars, feds, own, rows);
    }
}

/// The rows of an ordinary query with one variable and no `match`, before what it says after its
/// `condition`: those of `entire::lemma_query_events`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_lone_events(
    steps: Steps,
    ctx: Pages,
    listed: bool,
    w: World,
    whole: Whole,
    j: formal::Json,
    outcomes: Outcomes,
    filters: Seq<(Predicate, ByteSpan)>,
    parts: Seq<Part>,
    lines: Lines,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    s: Scope,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
    at: Scope,
) -> (r: (formal::Json, Seq<(After, ByteSpan)>, Option<Seq<int>>))
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        plain_query(ctx),
        ordinary_lines(ctx.query),
        window_of(ctx.query) is None,
        in_turn(ctx.query.outcome@, 0),
        all_alone(ctx),
        steps_through(steps, ctx.query.outcome@, listed, false),
        proved_in(steps.at[0]),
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
        is_whole(whole, j, None, None, outcomes, filters),
        !whole.beside,
        lone_lines(lines, l, chain, vars, ctx, keeps(ctx, None), feds, zeros),
        lone_all_given(vars, w, s, ctx, whole.from, feds),
        forall|once: Option<Seq<int>>| #[trigger]
            events_read(
                steps,
                whole.l,
                ctx,
                w,
                at,
                once,
                row_of_member(ctx, vars, lone_all_own(feds[0])),
            ),
        within(at, s),
    ensures
        are_behind(j, r.0, r.1),
        are_steps(whole.then, r.1, false, whole.tail, whole.counted),
        r.2 is Some == (!whole.l.search && has_copies(whole.l)),
        r.2 matches Some(ids) ==> are_kept_ids(whole.l, whole.steps[0].0, ids),
        gives_detections(whole, ctx, w, at, r.0, r.2),
{
    let r = lemma_whole_events(steps, ctx, listed, w, whole, j, None, outcomes, filters, parts, at);
    reveal(gives_detections);
    let own = row_of_member(ctx, vars, lone_all_own(feds[0]));
    assert forall|p: means::Plan| #[trigger] says_plan(r.0, p) implies exists|
        source: means::Plan,
        there: Scope,
    |
        {
            &&& #[trigger] says_plan(whole.from, source)
            &&& #[trigger] within(there, at)
            &&& table(w, source, there) is Err ==> table(w, p, at) is Err
            &&& table(w, source, there) is Ok ==> (table(w, p, at) matches Ok(out) && exists|
                groups: Seq<Group>,
            | #[trigger]
                are_groups_of(ctx, groups) && are_events_of(whole.l, ctx, r.2, w, at, groups, out))
        } by {
        let (source, there) = choose|source: means::Plan, there: Scope| #[trigger]
            gives_events_of(steps, ctx, w, whole, at, r.2, p, source, there);
        if let Ok(rows) = table(w, source, there) {
            lemma_lone_every(
                lines,
                l,
                chain,
                vars,
                w,
                s,
                ctx,
                whole.from,
                feds,
                zeros,
                source,
                there,
            );
            let members = choose|members: Seq<Member>| #[trigger]
                along(rows, members, own) && members.to_multiset() == joined(
                    ctx,
                    keeps(ctx, None),
                ).to_multiset();
            lemma_alone_groups(ctx, members);
            let groups = each_alone(ctx, members);
            assert(events_read(steps, whole.l, ctx, w, at, r.2, own));
            assert(events_found(ctx, groups).len() == members.len());
            assert(events_ask(steps, whole.l, ctx, w, below(r.2, at), rows, groups));
            assert(are_groups_of(ctx, groups));
        }
        assert(says_plan(whole.from, source) && within(there, at));
    }
    r
}

} // verus!
