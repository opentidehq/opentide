//! The rows of a whole ordinary query, from what the lowering made of its sections to the steps
//! that say what comes after its `condition`.
//!
//! What is proved ([`lemma_query_windows`]): for an ordinary query (`ordinary::ordinary_lines`)
//! with `match .. over` a tumbling or hopping window, the rows of the plan, before what the query
//! says after its `condition`, are those of the groups that the meaning makes of the events
//! ([`are_groups_of`]), for which `condition` is met, each with what `outcome` gives the
//! variables. The meaning has the events of a group in an order that no page says, and the joins
//! have them in one of their own, so the groups are those of `groups_of` but for the order of the
//! events in each and of the groups among them.
//!
//! The joined rows stand in one table for all windows (`ordinary::lemma_ordinary_windows`); each
//! is in the window whose start it has ([`lemma_by_window`]), and over them stands the `group`
//! (`whole::lemma_whole_groups`).
//!
//! [`lemma_query_events`] is the same without `match`: a row for each choice of events for which
//! `condition` is met, or one of them for each combination of the events' ids, where no two
//! joined rows have the same events ([`all_alone`]).
//!
//! What both take as premises of the lowering is what `yaral::tied` has of it, and
//! `yaral::ruled` puts the two together.
//!
//! Only ghost code: a normal build has none of it.

use opentide_semantics::env::{Scope, Table, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Value, value_at};
use opentide_yaral::reading::{Kind, Part, Window as Matched};
use vstd::prelude::*;

use super::by_window::{all_panes, all_start, one_pane};
use super::carried::above;
use super::chosen::all_picks;
use super::conditions::are_conditions;
use super::event_row::lines_leave_room;
use super::fed::{Fed, feeds, own_of_feds};
use super::fits::proved_in;
use super::found_events::{alone, events_ask, events_found, lemma_alone};
use super::found_groups::{
    are_found_of, are_joined, are_kept, are_the_groups, groups_ask, lemma_same_kept,
};
use super::group_row::{comes_before, in_turn};
use super::grouped::{Aim, members_at, pages};
use super::grouping::{are_keys, are_said, names_of};
use super::joins::{joined_as, pivot_of};
use super::kept_once::{are_kept_ids, events_stand};
use super::lines::{Steps, columns_of, steps_through};
use super::linked::{Chained, Said, all_told, held_of, input_at};
use super::matched::{along, matched};
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::events::{Ctx as Pages, Member, Picks, joined};
use super::meaning::stages::groups::{
    Group, Span, grouped, has_pivot, keeps, key_of, spans, spans_of, window_of,
};
use super::meaning::stages::reads::{match_by, variables};
use super::members::{options_of, row_of_member};
use super::ordinary::{
    Made as Lines, finds_inputs, inputs_right, joins_all, lemma_ordinary_rows,
    lemma_ordinary_windows, made_right, ordinary_lines, paned_else, zeros_right,
};
use super::paired::{Link, spine, vars_of};
use super::plans::{are_behind, are_steps, has_copies};
use super::query::{Outcomes, Window};
use super::spans::{Lie, lemma_one_window, lies};
use super::stood::{all_given, plain_query};
use super::tail::After;
use super::whole::{
    Whole, are_events_of, below, gives_events_of, is_whole, lemma_whole_events, lemma_whole_groups,
};
use super::windowed::{any_row, starts_some};
use super::{Ctx, Lowering};
use crate::form::{Aggregate, Predicate, Term};
use crate::made::says_plan;
use crate::told::rows::within;
use opentide_core::ByteSpan;
use opentide_semantics::value::Text;

verus! {

// ---- The rows by window
/// Whether a row is in a window.
pub(super) open spec fn in_window(
    window: spec_fn(Tuple) -> Option<Span>,
    span: Option<Span>,
) -> spec_fn(Tuple) -> bool {
    |t: Tuple| window(t) == span
}

/// The rows of a window.
pub(super) open spec fn at_window(
    rows: Table,
    window: spec_fn(Tuple) -> Option<Span>,
    span: Option<Span>,
) -> Table {
    rows.filter(in_window(window, span))
}

/// The members of a window are the same with one row more behind them.
proof fn lemma_members_before(
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    w: Option<Span>,
    m: Member,
    n: nat,
    span: Option<Span>,
)
    requires
        n <= windows.len(),
        n <= members.len(),
    ensures
        members_at(windows.push(w), members.push(m), n, span) == members_at(
            windows,
            members,
            n,
            span,
        ),
    decreases n,
{
    if n > 0 {
        lemma_members_before(windows, members, w, m, (n - 1) as nat, span);
    }
}

/// Where the rows of each window are those of its members, in their order, each row has a member
/// of its window, and the members of a window are those.
pub(super) proof fn lemma_by_window(
    rows: Table,
    window: spec_fn(Tuple) -> Option<Span>,
    of: spec_fn(Option<Span>) -> Seq<Member>,
    is: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
) -> (members: Seq<Member>)
    requires
        forall|span: Option<Span>|
            along(#[trigger] at_window(rows, window, span), of(span), is(span)),
    ensures
        members.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> is(window(rows[i]))(rows[i], #[trigger] members[i]),
        forall|i: int| 0 <= i < rows.len() ==> of(window(rows[i])).contains(#[trigger] members[i]),
        forall|span: Option<Span>| #[trigger]
            members_at(rows.map_values(window), members, rows.len(), span) == of(span),
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() == 0 {
        assert forall|span: Option<Span>| #[trigger]
            members_at(rows.map_values(window), Seq::empty(), rows.len(), span) == of(span) by {
            assert(at_window(rows, window, span).len() == 0);
            assert(of(span) =~= Seq::empty());
        }
        Seq::empty()
    } else {
        let (less, t) = (rows.drop_last(), rows.last());
        let here = window(t);
        let fewer = |span: Option<Span>|
            if span == here {
                of(span).drop_last()
            } else {
                of(span)
            };
        assert(at_window(rows, window, here) == at_window(less, window, here).push(t));
        let whole = at_window(rows, window, here);
        assert(along(whole, of(here), is(here)));
        let m = of(here).last();
        assert(is(here)(t, m)) by {
            assert(whole[whole.len() - 1] == t);
        }
        assert forall|span: Option<Span>|
            along(#[trigger] at_window(less, window, span), fewer(span), is(span)) by {
            let (now, then) = (at_window(less, window, span), at_window(rows, window, span));
            assert(along(then, of(span), is(span)));
            if span == here {
                assert forall|i: int| 0 <= i < now.len() implies is(span)(
                    #[trigger] now[i],
                    fewer(span)[i],
                ) by {
                    assert(then[i] == now[i]);
                }
            } else {
                assert(then == now);
            }
        }
        let before = lemma_by_window(less, window, fewer, is);
        let members = before.push(m);
        let (windows, all) = (less.map_values(window), rows.map_values(window));
        assert(all =~= windows.push(here));
        assert forall|i: int| 0 <= i < rows.len() implies is(window(rows[i]))(
            rows[i],
            #[trigger] members[i],
        ) && of(window(rows[i])).contains(members[i]) by {
            if i < less.len() {
                assert(less[i] == rows[i] && members[i] == before[i]);
                let span = window(rows[i]);
                let k = choose|k: int|
                    0 <= k < fewer(span).len() && #[trigger] fewer(span)[k] == before[i];
                assert(of(span)[k] == before[i]);
            } else {
                assert(of(here)[of(here).len() - 1] == m);
            }
        }
        assert forall|span: Option<Span>| #[trigger]
            members_at(all, members, rows.len(), span) == of(span) by {
            lemma_members_before(windows, before, here, m, less.len(), span);
            assert(members_at(windows, before, less.len(), span) == fewer(span));
            if span == here {
                assert(fewer(span).push(m) =~= of(span));
            }
        }
        members
    }
}

// ---- The groups of the meaning
/// Whether these are the events that each window of the query has, in some order.
pub(super) open spec fn orders(ctx: Pages, of: spec_fn(Option<Span>) -> Seq<Member>) -> bool {
    forall|span: Option<Span>| #[trigger]
        spans(ctx).contains(span) ==> of(span).to_multiset() == joined(
            ctx,
            keeps(ctx, span),
        ).to_multiset()
}

/// Whether some groups are those that the meaning makes of the events of each window in these
/// orders, and each of them once: `groups_of` takes them in the order that `joined` has.
pub(super) open spec fn are_groups_in(
    ctx: Pages,
    of: spec_fn(Option<Span>) -> Seq<Member>,
    groups: Seq<Group>,
) -> bool {
    &&& forall|n: int|
        0 <= n < groups.len() ==> has_pivot(ctx, #[trigger] groups[n]) && exists|span: Option<Span>|
         #[trigger]
            spans(ctx).contains(span) && grouped(ctx, span, of(span)).contains(groups[n])
    &&& forall|span: Option<Span>, h: int|
        spans(ctx).contains(span) && 0 <= h < grouped(ctx, span, of(span)).len()
            ==> groups.contains(#[trigger] grouped(ctx, span, of(span))[h])
    &&& forall|n: int, k: int|
        0 <= n < k < groups.len() ==> (#[trigger] groups[n]).key != (#[trigger] groups[k]).key
}

/// Whether some groups are those of a query, but for the order in which no page has them.
pub(super) open spec fn are_groups_of(ctx: Pages, groups: Seq<Group>) -> bool {
    exists|of: spec_fn(Option<Span>) -> Seq<Member>| #[trigger]
        orders(ctx, of) && are_groups_in(ctx, of, groups)
}

/// Whether some rows are what the meaning gives for the groups of a query, before what it says
/// after its `condition`.
pub(super) open spec fn are_rows_of(
    l: Lowering,
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    out: Table,
) -> bool {
    exists|groups: Seq<Group>| #[trigger]
        are_groups_of(ctx, groups) && are_kept(l, ctx, m, w, at, groups, out)
}

/// Whether the members of each window of the query are all that the meaning has there, in some
/// order, and no other.
pub(super) open spec fn has_all_members(
    ctx: Pages,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
) -> bool {
    forall|span: Option<Span>| #[trigger]
        spans(ctx).contains(span) ==> members_at(
            windows,
            members,
            members.len(),
            span,
        ).to_multiset() == joined(ctx, keeps(ctx, span)).to_multiset()
}

/// Whether these are the rows of all members of the windows of the query, one for each: `own` says
/// of a window whether a row is that of a member there.
pub(super) open spec fn rows_of_members(
    ctx: Pages,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    rows: Table,
) -> bool {
    &&& windows.len() == rows.len()
    &&& members.len() == rows.len()
    &&& forall|i: int|
        0 <= i < rows.len() ==> spans(ctx).contains(#[trigger] windows[i]) && own(windows[i])(
            rows[i],
            members[i],
        ) && joined(ctx, keeps(ctx, windows[i])).contains(members[i])
    &&& has_all_members(ctx, windows, members)
}

/// Whether the keys and the aggregates of the `group` read on the joined rows what the pages read
/// of their members, and what stands above it can be asked of each group.
pub(super) open spec fn group_reads(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    by: Seq<(String, Term)>,
    made: Seq<Aggregate>,
    aims: Seq<Aim>,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
) -> bool {
    forall|windows: Seq<Option<Span>>, members: Seq<Member>, rows: Table| #[trigger]
        rows_of_members(ctx, own, windows, members, rows) ==> are_joined(
            l,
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
        ) && groups_ask(steps, l, ctx, m, w, at, windows, members, names_of(by), aims)
}

/// The groups of joined rows that are those of the members of each window are the groups of the
/// meaning.
pub(super) proof fn lemma_groups_of(
    ctx: Pages,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    of: spec_fn(Option<Span>) -> Seq<Member>,
    groups: Seq<Group>,
    first: Seq<int>,
)
    requires
        are_the_groups(ctx, windows, members, groups, first),
        windows.len() == members.len(),
        window_of(ctx.query) matches Some(window) && !(window.kind is After) && !(
        window.kind is Before),
        forall|i: int| 0 <= i < windows.len() ==> spans(ctx).contains(#[trigger] windows[i]),
        forall|span: Option<Span>| #[trigger]
            pages(ctx, windows, members, span) == grouped(ctx, span, of(span)),
        orders(ctx, of),
    ensures
        are_groups_of(ctx, groups),
{
    use super::grouped::key_at;

    assert forall|n: int| 0 <= n < groups.len() implies has_pivot(ctx, #[trigger] groups[n])
        && exists|span: Option<Span>| #[trigger]
        spans(ctx).contains(span) && grouped(ctx, span, of(span)).contains(groups[n]) by {
        let span = windows[first[n]];
        assert(pages(ctx, windows, members, span).contains(groups[n]));
        assert(spans(ctx).contains(span) && grouped(ctx, span, of(span)).contains(groups[n]));
    }
    assert forall|span: Option<Span>, h: int|
        spans(ctx).contains(span) && 0 <= h < grouped(
            ctx,
            span,
            of(span),
        ).len() implies groups.contains(#[trigger] grouped(ctx, span, of(span))[h]) by {
        assert(groups.contains(pages(ctx, windows, members, span)[h]));
    }
    assert forall|n: int, k: int| 0 <= n < k < groups.len() implies (#[trigger] groups[n]).key != (
    #[trigger] groups[k]).key by {
        let (a, b) = (windows[first[n]], windows[first[k]]);
        assert(pages(ctx, windows, members, a).contains(groups[n]));
        assert(pages(ctx, windows, members, b).contains(groups[k]));
        lemma_key_spans(ctx, a, of(a));
        lemma_key_spans(ctx, b, of(b));
    }
    assert(are_groups_in(ctx, of, groups));
}

/// The key of each group of a window has the window.
proof fn lemma_key_spans(ctx: Pages, span: Option<Span>, members: Seq<Member>)
    ensures
        forall|g: Group| #[trigger] grouped(ctx, span, members).contains(g) ==> g.key.span == span,
    decreases members.len(),
{
    if members.len() > 0 {
        let before = grouped(ctx, span, members.drop_last());
        lemma_key_spans(ctx, span, members.drop_last());
        if let Some((key, values)) = key_of(ctx, span, members.last()) {
            assert(key.span == span);
            lemma_with_span(before, key, values, members.last());
        }
    }
}

/// A group more, or one member more in one, is of the same window.
proof fn lemma_with_span(
    groups: Seq<Group>,
    key: super::meaning::stages::groups::GroupKey,
    values: Seq<Value>,
    m: Member,
)
    requires
        forall|g: Group| #[trigger] groups.contains(g) ==> g.key.span == key.span,
    ensures
        forall|g: Group| #[trigger]
            super::meaning::stages::groups::with_member(groups, key, values, m).contains(g)
                ==> g.key.span == key.span,
    decreases groups.len(),
{
    use super::meaning::stages::groups::with_member;

    let all = with_member(groups, key, values, m);
    if groups.len() > 0 {
        let less = groups.drop_last();
        assert forall|g: Group| #[trigger] less.contains(g) implies g.key.span == key.span by {
            let i = choose|i: int| 0 <= i < less.len() && less[i] == g;
            assert(groups[i] == g);
            assert(groups.contains(g));
        }
        assert(groups.contains(groups.last()));
        lemma_with_span(less, key, values, m);
        assert forall|g: Group| #[trigger] all.contains(g) implies g.key.span == key.span by {
            let i = choose|i: int| 0 <= i < all.len() && all[i] == g;
            if groups.last().key == key {
                if i < less.len() {
                    assert(less[i] == g);
                    assert(less.contains(g));
                }
            } else {
                let inner = with_member(less, key, values, m);
                if i < inner.len() {
                    assert(inner[i] == g);
                    assert(inner.contains(g));
                }
            }
        }
    }
}

// ---- The theorem with a window
/// Which window a joined row is in: the one whose start stands in the column of an input.
pub(super) open spec fn window_by(
    l: Lowering,
    chain: Chained,
    ctx: Pages,
    asked: Matched,
    k: int,
) -> spec_fn(Tuple) -> Option<Span> {
    |t: Tuple|
        Some(
            choose|sp: Span| #[trigger]
                spans_of(ctx, asked).contains(sp) && value_at(
                    t.row,
                    above(input_at(l, chain, k), "$ws"@),
                ) == Value::Time(sp.start),
        )
}

/// Whether a row is that of a member in a window.
pub(super) open spec fn own_in(
    ctx: Pages,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
) -> spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool {
    |span: Option<Span>|
        row_of_member(
            ctx,
            vars,
            one_pane(
                feds,
                panes,
                match span {
                    Some(sp) => sp.start,
                    None => 0,
                },
            ),
        )
}

/// What the joins of an ordinary query with a tumbling or hopping window are made of and read:
/// the premises of `ordinary::lemma_ordinary_windows`, of all windows.
pub(super) open spec fn joins_right(
    m: Lines,
    l: Lowering,
    window: Window,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    ctx: Pages,
    asked: Matched,
    lie: Lie,
    links: Seq<Link>,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
    panes: Seq<Option<Lie>>,
) -> bool {
    &&& zeros_right(m, ctx, chain, vars_of(links), feds, zeros)
    &&& made_right(m, ctx.query)
    &&& finds_inputs(m.was, ctx.query)
    &&& joins_all(m, ctx, l, chain, vars_of(links), feds)
    &&& forall|sp: Span, q: Picks|
        #![trigger spans_of(ctx, asked).contains(sp), all_given(ctx, q)]
        spans_of(ctx, asked).contains(sp) && all_picks(
            vars_of(links),
            options_of(ctx, keeps(ctx, Some(sp))),
        ).contains(q) ==> all_given(ctx, q)
    &&& vars_of(links).to_set() == variables(ctx.query).to_set()
    &&& 0 < links.len()
    &&& chain.len() == links.len()
    &&& pivot_of(window.kind) is None
    &&& inputs_right(m, ctx, any_row(), chain, vars_of(links), feds)
    &&& paned_else(l, chain, window, w, s, ctx, asked, lie, links, feds, panes)
    &&& joined_as(l, m.last, Some(window), chain, links)
    &&& x.held == held_of(l, feds)
    &&& all_told(l, m.last, Some(window), chain, vars_of(links), w, s, all_panes(feds, panes), x)
}

/// No row is kept where none is to be.
proof fn lemma_none_kept(rows: Table)
    ensures
        rows.filter(|t: Tuple| false).len() == 0,
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        lemma_none_kept(rows.drop_last());
    }
}

/// The windows of a query are those of its `match`.
pub(super) proof fn lemma_all_spans(ctx: Pages, asked: Matched)
    requires
        window_of(ctx.query) == Some(asked),
    ensures
        forall|span: Option<Span>| #[trigger]
            spans(ctx).contains(span) <==> span is Some && spans_of(ctx, asked).contains(span->0),
{
    hide(spans_of);
    let all = spans_of(ctx, asked);
    let some = spans(ctx);
    assert(some == all.map_values(|s: Span| Some(s)));
    assert forall|span: Option<Span>| #[trigger]
        some.contains(span) <==> span is Some && all.contains(span->0) by {
        if some.contains(span) {
            let i = choose|i: int| 0 <= i < some.len() && some[i] == span;
            assert(some[i] == Some(all[i]));
        }
        if span is Some && all.contains(span->0) {
            let i = choose|i: int| 0 <= i < all.len() && all[i] == span->0;
            assert(some[i] == span);
        }
    }
}

/// The joined rows that are in one window are those of its members, and each is in some window.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_one_window_rows(
    m: Lines,
    l: Lowering,
    window: Window,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    ctx: Pages,
    asked: Matched,
    lie: Lie,
    sp: Span,
    links: Seq<Link>,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
    panes: Seq<Option<Lie>>,
    k: int,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
)
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        plain_query(ctx),
        ordinary_lines(ctx.query),
        joins_right(m, l, window, chain, w, s, x, ctx, asked, lie, links, feds, zeros, panes),
        0 <= k < links.len() && panes[k] is Some,
        spans_of(ctx, asked).contains(sp),
        spine(j, links, links.len() as int),
        says_plan(j, p),
        within(at, s),
    ensures
        table(w, p, at) matches Ok(rows) ==> {
            let by = window_by(l, chain, ctx, asked, k);
            &&& matched(
                at_window(rows, by, Some(sp)),
                joined(ctx, keeps(ctx, Some(sp))),
                own_in(ctx, vars_of(links), feds, panes)(Some(sp)),
            )
            &&& forall|i: int|
                0 <= i < rows.len() ==> by(#[trigger] rows[i]) is Some && spans_of(
                    ctx,
                    asked,
                ).contains(by(rows[i])->0)
        },
{
    hide(zeros_right);
    hide(made_right);
    hide(finds_inputs);
    hide(joins_all);
    hide(inputs_right);
    hide(joined_as);
    hide(all_told);
    hide(spine);
    hide(plain_query);
    hide(ordinary_lines);
    hide(all_start);
    hide(one_pane);
    hide(all_panes);
    hide(row_of_member);
    hide(spans_of);
    hide(joined);
    hide(keeps);
    let by = window_by(l, chain, ctx, asked, k);
    let all = spans_of(ctx, asked);
    let name = above(input_at(l, chain, k), "$ws"@);
    assert(lies(ctx.base.env, asked, lie));
    assert forall|q: Picks| #[trigger]
        all_picks(vars_of(links), options_of(ctx, keeps(ctx, Some(sp)))).contains(
            q,
        ) implies all_given(ctx, q) by {
        assert(all.contains(sp));
    }
    lemma_ordinary_windows(
        m,
        l,
        window,
        chain,
        w,
        s,
        x,
        ctx,
        asked,
        lie,
        sp,
        links,
        feds,
        zeros,
        panes,
        j,
        p,
        at,
    );
    if let Ok(rows) = table(w, p, at) {
        let inside = |t: Tuple| all_start(feds, panes, sp.start)(links.len() as int, t);
        let here = in_window(by, Some(sp));
        assert forall|i: int| 0 <= i < rows.len() implies inside(#[trigger] rows[i]) == here(
            rows[i],
        ) && all.contains(by(rows[i])->0) by {
            assert(panes[k] is Some);
            assert(starts_some(ctx, asked, value_at(rows[i].row, name)));
            let found = by(rows[i])->0;
            assert(all.contains(found) && value_at(rows[i].row, name) == Value::Time(found.start));
            lemma_one_window(ctx, asked, lie, found, sp);
        }
        lemma_same_kept(rows, inside, here);
        assert(at_window(rows, by, Some(sp)) == rows.filter(inside));
    }
}

/// Where the rows of each window are those of its members, in some order, all the rows are of
/// members in their windows.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(super) proof fn lemma_all_windows(
    ctx: Pages,
    asked: Matched,
    rows: Table,
    by: spec_fn(Tuple) -> Option<Span>,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
) -> (r: (Seq<Option<Span>>, Seq<Member>, spec_fn(Option<Span>) -> Seq<Member>))
    requires
        window_of(ctx.query) == Some(asked),
        forall|sp: Span| #[trigger]
            spans_of(ctx, asked).contains(sp) ==> matched(
                at_window(rows, by, Some(sp)),
                joined(ctx, keeps(ctx, Some(sp))),
                own(Some(sp)),
            ),
        forall|i: int|
            0 <= i < rows.len() ==> by(#[trigger] rows[i]) is Some && spans_of(ctx, asked).contains(
                by(rows[i])->0,
            ),
    ensures
        rows_of_members(ctx, own, r.0, r.1, rows),
        forall|span: Option<Span>| #[trigger] members_at(r.0, r.1, r.1.len(), span) == (r.2)(span),
        orders(ctx, r.2),
{
    hide(spans_of);
    hide(joined);
    hide(keeps);
    hide(spans);
    let all = spans_of(ctx, asked);
    let of = |span: Option<Span>|
        if span is Some && all.contains(span->0) {
            choose|ys: Seq<Member>| #[trigger]
                along(at_window(rows, by, span), ys, own(span)) && ys.to_multiset() == joined(
                    ctx,
                    keeps(ctx, span),
                ).to_multiset()
        } else {
            Seq::empty()
        };
    assert forall|span: Option<Span>|
        along(#[trigger] at_window(rows, by, span), of(span), own(span)) by {
        if span is Some && all.contains(span->0) {
            assert(matched(at_window(rows, by, span), joined(ctx, keeps(ctx, span)), own(span)));
        } else {
            let none = |t: Tuple| false;
            let here = in_window(by, span);
            assert forall|i: int| 0 <= i < rows.len() implies here(#[trigger] rows[i]) == none(
                rows[i],
            ) by {}
            lemma_same_kept(rows, here, none);
            lemma_none_kept(rows);
            assert(at_window(rows, by, span).len() == 0);
        }
    }
    let members = lemma_by_window(rows, by, of, own);
    let windows = rows.map_values(by);
    lemma_all_spans(ctx, asked);
    assert forall|span: Option<Span>| #[trigger] spans(ctx).contains(span) implies of(
        span,
    ).to_multiset() == joined(ctx, keeps(ctx, span)).to_multiset() by {
        assert(all.contains(span->0));
        assert(matched(at_window(rows, by, span), joined(ctx, keeps(ctx, span)), own(span)));
    }
    assert forall|i: int| 0 <= i < rows.len() implies spans(ctx).contains(#[trigger] windows[i])
        && own(windows[i])(rows[i], members[i]) && joined(ctx, keeps(ctx, windows[i])).contains(
        members[i],
    ) by {
        let span = windows[i];
        assert(span == by(rows[i]));
        assert(all.contains(by(rows[i])->0));
        assert(spans(ctx).contains(span));
        assert(own(by(rows[i]))(rows[i], members[i]));
        let (ys, meant) = (of(span), joined(ctx, keeps(ctx, span)));
        assert(ys.contains(members[i]));
        ys.to_multiset_ensures();
        meant.to_multiset_ensures();
        assert(ys.to_multiset() == meant.to_multiset());
        assert(ys.to_multiset().count(members[i]) > 0);
    }
    assert(has_all_members(ctx, windows, members)) by {
        assert forall|span: Option<Span>| #[trigger] spans(ctx).contains(span) implies members_at(
            windows,
            members,
            members.len(),
            span,
        ).to_multiset() == joined(ctx, keeps(ctx, span)).to_multiset() by {
            assert(members_at(windows, members, members.len(), span) == of(span));
        }
    }
    (windows, members, of)
}

/// The joined rows of an ordinary query with a window: each is of a member in one window of the
/// query, and the members of each window are those that the meaning has, in some order.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_joined_windows(
    m: Lines,
    l: Lowering,
    window: Window,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    ctx: Pages,
    asked: Matched,
    lie: Lie,
    links: Seq<Link>,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
    panes: Seq<Option<Lie>>,
    k: int,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
) -> (r: (Seq<Option<Span>>, Seq<Member>, spec_fn(Option<Span>) -> Seq<Member>))
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        plain_query(ctx),
        ordinary_lines(ctx.query),
        joins_right(m, l, window, chain, w, s, x, ctx, asked, lie, links, feds, zeros, panes),
        0 <= k < links.len() && panes[k] is Some,
        window_of(ctx.query) == Some(asked),
        spans_of(ctx, asked).len() > 0,
        spine(j, links, links.len() as int),
        says_plan(j, p),
        within(at, s),
    ensures
        table(w, p, at) matches Ok(rows) ==> {
            &&& rows_of_members(ctx, own_in(ctx, vars_of(links), feds, panes), r.0, r.1, rows)
            &&& forall|span: Option<Span>| #[trigger]
                members_at(r.0, r.1, r.1.len(), span) == (r.2)(span)
            &&& orders(ctx, r.2)
        },
{
    hide(joins_right);
    hide(spine);
    hide(plain_query);
    hide(ordinary_lines);
    hide(spans_of);
    hide(joined);
    hide(rows_of_members);
    hide(orders);
    hide(window_by);
    hide(own_in);
    hide(at_window);
    hide(matched);
    hide(keeps);
    hide(members_at);
    hide(may_lack);
    hide(groups_read);
    let by = window_by(l, chain, ctx, asked, k);
    let own = own_in(ctx, vars_of(links), feds, panes);
    let all = spans_of(ctx, asked);
    if let Ok(rows) = table(w, p, at) {
        assert forall|sp: Span| #[trigger] all.contains(sp) implies matched(
            at_window(rows, by, Some(sp)),
            joined(ctx, keeps(ctx, Some(sp))),
            own(Some(sp)),
        ) by {
            lemma_one_window_rows(
                m,
                l,
                window,
                chain,
                w,
                s,
                x,
                ctx,
                asked,
                lie,
                sp,
                links,
                feds,
                zeros,
                panes,
                k,
                j,
                p,
                at,
            );
        }
        assert(all.contains(all[0]));
        lemma_one_window_rows(
            m,
            l,
            window,
            chain,
            w,
            s,
            x,
            ctx,
            asked,
            lie,
            all[0],
            links,
            feds,
            zeros,
            panes,
            k,
            j,
            p,
            at,
        );
        lemma_all_windows(ctx, asked, rows, by, own)
    } else {
        (Seq::empty(), Seq::empty(), |span: Option<Span>| Seq::empty())
    }
}

/// Where the groups are of joined rows that are those of the members of each window, the rows
/// that are found are those of the query.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_found_rows_of(
    l: Lowering,
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    of: spec_fn(Option<Span>) -> Seq<Member>,
    rows: Table,
    out: Table,
)
    requires
        are_found_of(l, ctx, m, w, at, windows, members, out),
        rows_of_members(ctx, own, windows, members, rows),
        forall|span: Option<Span>| #[trigger]
            members_at(windows, members, members.len(), span) == of(span),
        orders(ctx, of),
        window_of(ctx.query) matches Some(window) && !(window.kind is After) && !(
        window.kind is Before),
    ensures
        are_rows_of(l, ctx, m, w, at, out),
{
    hide(are_the_groups);
    hide(are_kept);
    hide(are_groups_of);
    hide(orders);
    hide(spans);
    hide(joined);
    hide(keeps);
    hide(rows_of_members);
    hide(members_at);
    let (groups, first) = choose|groups: Seq<Group>, first: Seq<int>| #[trigger]
        are_the_groups(ctx, windows, members, groups, first) && are_kept(
            l,
            ctx,
            m,
            w,
            at,
            groups,
            out,
        );
    assert(windows.len() == members.len() && forall|i: int|
        0 <= i < windows.len() ==> spans(ctx).contains(#[trigger] windows[i])) by {
        reveal(rows_of_members);
    }
    assert forall|span: Option<Span>| #[trigger]
        pages(ctx, windows, members, span) == grouped(ctx, span, of(span)) by {
        assert(members_at(windows, members, members.len(), span) == of(span));
    }
    lemma_groups_of(ctx, windows, members, of, groups, first);
}

/// The rows of an ordinary query with `match .. over` a tumbling or hopping window, before what it
/// says after its `condition`: a row for each group that the meaning makes of the events, for
/// which `condition` is met, and no other, with what `outcome` gives the variables. What the query
/// says after its `condition` stands over them.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub(super) proof fn lemma_query_windows(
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
    s: Scope,
    x: Said,
    asked: Matched,
    lie: Lie,
    links: Seq<Link>,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
    panes: Seq<Option<Lie>>,
    k: int,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
    p: means::Plan,
    at: Scope,
) -> (r: (means::Plan, Scope))
    requires
// The query.

        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        plain_query(ctx),
        ordinary_lines(ctx.query),
        window_of(ctx.query) == Some(asked),
        match_by(ctx.query).len() > 0,
        spans_of(ctx, asked).len() > 0,
        // What the lowering made of it.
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
        joins_right(lines, l, window, chain, w, s, x, ctx, asked, lie, links, feds, zeros, panes),
        0 <= k < links.len() && panes[k] is Some,
        spine(whole.from, links, links.len() as int),
        // What the group reads.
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
                own_in(ctx, vars_of(links), feds, panes),
                values,
                good,
            ),
        w.env == ctx.base.env,
        within(at, s),
        says_plan(whole.mid, p),
    ensures
        are_behind(j, whole.mid, whole.steps),
        are_steps(whole.then, whole.steps, false, whole.tail, whole.counted),
        says_plan(whole.from, r.0),
        within(r.1, at),
        table(w, r.0, r.1) is Err ==> table(w, p, at) is Err,
        table(w, r.0, r.1) is Ok ==> (table(w, p, at) matches Ok(out) && are_rows_of(
            read,
            ctx,
            m,
            w,
            at,
            out,
        )),
{
    hide(joins_right);
    hide(steps_through);
    hide(are_conditions);
    hide(comes_before);
    hide(is_whole);
    hide(are_keys);
    hide(are_joined);
    hide(groups_ask);
    hide(are_steps);
    hide(are_behind);
    hide(spine);
    hide(plain_query);
    hide(ordinary_lines);
    hide(spans_of);
    hide(joined);
    hide(rows_of_members);
    hide(orders);
    hide(are_found_of);
    hide(are_rows_of);
    hide(may_lack);
    hide(own_in);
    let r = lemma_whole_groups(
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
    let (by, source, there) = r;
    if let Ok(rows) = table(w, source, there) {
        let (windows, members, of) = lemma_joined_windows(
            lines,
            l,
            window,
            chain,
            w,
            s,
            x,
            ctx,
            asked,
            lie,
            links,
            feds,
            zeros,
            panes,
            k,
            whole.from,
            source,
            there,
        );
        let own = own_in(ctx, vars_of(links), feds, panes);
        assert(rows_of_members(ctx, own, windows, members, rows));
        assert(are_joined(
            read,
            ctx,
            m,
            w,
            at,
            by,
            outcomes.aggregates@ + whole.counts,
            aims,
            windows,
            members,
            values,
            good,
            rows,
        ));
        let out = table(w, p, at)->Ok_0;
        assert(are_found_of(read, ctx, m, w, at, windows, members, out));
        assert(pivot_of(window.kind) is None && !(asked.kind is After) && !(asked.kind is Before))
            by {
            reveal(joins_right);
        }
        lemma_found_rows_of(read, ctx, m, w, at, own, windows, members, of, rows, out);
    }
    (source, there)
}

// ---- The theorem without a window
/// What the joins of an ordinary query without `match` are made of and read: the premises of
/// `ordinary::lemma_ordinary_rows`.
pub(super) open spec fn joins_all_right(
    m: Lines,
    l: Lowering,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    ctx: Pages,
    links: Seq<Link>,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
) -> bool {
    let keep = keeps(ctx, None);
    &&& zeros_right(m, ctx, chain, vars_of(links), feds, zeros)
    &&& made_right(m, ctx.query)
    &&& finds_inputs(m.was, ctx.query)
    &&& joins_all(m, ctx, l, chain, vars_of(links), feds)
    &&& inputs_right(m, ctx, keep, chain, vars_of(links), feds)
    &&& forall|q: Picks| #[trigger]
        all_picks(vars_of(links), options_of(ctx, keep)).contains(q) ==> all_given(ctx, q)
    &&& vars_of(links).to_set() == variables(ctx.query).to_set()
    &&& 0 < links.len()
    &&& chain.len() == links.len()
    &&& forall|i: int|
        0 <= i < links.len() ==> feeds(#[trigger] feds[i], links[i].plan) && feds[i].reads.world
            == w && feds[i].reads.at == s
    &&& joined_as(l, m.last, None, chain, links)
    &&& x.held == held_of(l, feds)
    &&& all_told(l, m.last, None, chain, vars_of(links), w, s, own_of_feds(feds), x)
}

/// Whether no two joined rows of the meaning have the same events, as where no field that the
/// query reads has several values: then each is a group alone.
pub(super) open spec fn all_alone(ctx: Pages) -> bool {
    let all = joined(ctx, keeps(ctx, None));
    &&& all.no_duplicates()
    &&& forall|a: Member| #[trigger] all.contains(a) ==> key_of(ctx, None, a) is Some
    &&& forall|a: Member, b: Member| #[trigger]
        all.contains(a) && #[trigger] all.contains(b) && a != b ==> alone(ctx, None, a).key
            != alone(ctx, None, b).key
}

/// The groups of some joined rows, each alone.
pub(super) open spec fn each_alone(ctx: Pages, members: Seq<Member>) -> Seq<Group> {
    members.map_values(|m: Member| alone(ctx, None, m))
}

/// Whether the columns and the filters over the joined rows read on each what the pages read of
/// its events.
pub(super) open spec fn events_read(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    w: World,
    at: Scope,
    once: Option<Seq<int>>,
    own: spec_fn(Tuple, Member) -> bool,
) -> bool {
    forall|members: Seq<Member>, rows: Table| #[trigger]
        along(rows, members, own) && (forall|i: int|
            0 <= i < members.len() ==> joined(ctx, keeps(ctx, None)).contains(
                #[trigger] members[i],
            )) && members.to_multiset() == joined(ctx, keeps(ctx, None)).to_multiset()
            ==> events_ask(steps, l, ctx, w, below(once, at), rows, each_alone(ctx, members)) && (
        once is Some ==> forall|i: int|
            0 <= i < members.len() ==> events_stand(
                l,
                #[trigger] events_found(ctx, each_alone(ctx, members))[i],
            ))
}

/// Whether the rows of each plan that `next` may be read as are those of the groups of the meaning,
/// each of one choice of events (`whole::are_events_of`), by the rows that the joins give.
#[verifier::opaque]
pub(super) open spec fn gives_detections(
    whole: Whole,
    ctx: Pages,
    w: World,
    at: Scope,
    next: formal::Json,
    once: Option<Seq<int>>,
) -> bool {
    forall|p: means::Plan| #[trigger]
        says_plan(next, p) ==> exists|source: means::Plan, there: Scope|
            {
                &&& #[trigger] says_plan(whole.from, source)
                &&& #[trigger] within(there, at)
                &&& table(w, source, there) is Err ==> table(w, p, at) is Err
                &&& table(w, source, there) is Ok ==> (table(w, p, at) matches Ok(out) && exists|
                    groups: Seq<Group>,
                | #[trigger]
                    are_groups_of(ctx, groups) && are_events_of(
                        whole.l,
                        ctx,
                        once,
                        w,
                        at,
                        groups,
                        out,
                    ))
            }
}

/// Members in some order of the meaning's, each alone, are the groups of a query without `match`.
#[verifier::rlimit(40)]
pub(super) proof fn lemma_alone_groups(ctx: Pages, members: Seq<Member>)
    requires
        window_of(ctx.query) is None,
        all_alone(ctx),
        members.to_multiset() == joined(ctx, keeps(ctx, None)).to_multiset(),
    ensures
        are_groups_of(ctx, each_alone(ctx, members)),
        forall|i: int|
            0 <= i < members.len() ==> joined(ctx, keeps(ctx, None)).contains(
                #[trigger] members[i],
            ),
{
    hide(joined);
    hide(keeps);
    hide(key_of);
    let all = joined(ctx, keeps(ctx, None));
    let groups = each_alone(ctx, members);
    members.to_multiset_ensures();
    all.to_multiset_ensures();
    all.lemma_multiset_has_no_duplicates();
    assert forall|x: Member| members.to_multiset().contains(x) implies members.to_multiset().count(
        x,
    ) == 1 by {
        assert(all.to_multiset().contains(x));
    }
    members.lemma_multiset_has_no_duplicates_conv();
    assert forall|i: int| 0 <= i < members.len() implies all.contains(#[trigger] members[i]) by {
        assert(members.contains(members[i]));
        assert(members.to_multiset().count(members[i]) > 0);
        assert(all.to_multiset().count(members[i]) > 0);
    }
    lemma_alone(ctx, None, members);
    let of = |span: Option<Span>| members;
    let made = grouped(ctx, None, members);
    assert(spans(ctx) =~= seq![None::<Span>]);
    assert forall|span: Option<Span>| #[trigger]
        spans(ctx).contains(span) implies span is None by {}
    assert(spans(ctx)[0] == None::<Span>);
    assert forall|n: int| 0 <= n < groups.len() implies has_pivot(ctx, #[trigger] groups[n])
        && exists|span: Option<Span>| #[trigger]
        spans(ctx).contains(span) && grouped(ctx, span, of(span)).contains(groups[n]) by {
        assert(made[members.len() - 1 - n] == alone(ctx, None, members[n]));
        assert(spans(ctx).contains(None::<Span>) && grouped(ctx, None, of(None)).contains(
            groups[n],
        ));
    }
    assert forall|span: Option<Span>, h: int|
        spans(ctx).contains(span) && 0 <= h < grouped(
            ctx,
            span,
            of(span),
        ).len() implies groups.contains(#[trigger] grouped(ctx, span, of(span))[h]) by {
        let n = members.len() - 1 - h;
        assert(made[members.len() - 1 - n] == alone(ctx, None, members[n]));
        assert(groups[n] == made[h]);
    }
    assert forall|n: int, k: int| 0 <= n < k < groups.len() implies (#[trigger] groups[n]).key != (
    #[trigger] groups[k]).key by {
        assert(members[n] != members[k]);
        assert(all.contains(members[n]) && all.contains(members[k]));
    }
    assert(orders(ctx, of));
    assert(are_groups_in(ctx, of, groups));
}

/// The rows of an ordinary query without `match`, before what it says after its `condition`: a
/// row for each choice of events for which `condition` is met, or one of them for each
/// combination of the events' ids, with what `outcome` gives the variables. What the query says
/// after its `condition` stands over them (`r`).
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub(super) proof fn lemma_query_events(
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
    s: Scope,
    x: Said,
    links: Seq<Link>,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
    at: Scope,
) -> (r: (formal::Json, Seq<(After, ByteSpan)>, Option<Seq<int>>))
    requires
// The query.

        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        plain_query(ctx),
        ordinary_lines(ctx.query),
        window_of(ctx.query) is None,
        in_turn(ctx.query.outcome@, 0),
        all_alone(ctx),
        // What the lowering made of it.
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
        joins_all_right(lines, l, chain, w, s, x, ctx, links, feds, zeros),
        spine(whole.from, links, links.len() as int),
        // What stands over the joined rows reads.
        forall|once: Option<Seq<int>>| #[trigger]
            events_read(
                steps,
                whole.l,
                ctx,
                w,
                at,
                once,
                row_of_member(ctx, vars_of(links), own_of_feds(feds)),
            ),
        within(at, s),
    ensures
        are_behind(j, r.0, r.1),
        are_steps(whole.then, r.1, false, whole.tail, whole.counted),
        r.2 is Some == (!whole.l.search && has_copies(whole.l)),
        r.2 matches Some(ids) ==> are_kept_ids(whole.l, whole.steps[0].0, ids),
        gives_detections(whole, ctx, w, at, r.0, r.2),
{
    hide(joins_all_right);
    hide(steps_through);
    hide(are_conditions);
    hide(comes_before);
    hide(is_whole);
    hide(events_ask);
    hide(events_stand);
    hide(are_steps);
    hide(are_behind);
    hide(spine);
    hide(plain_query);
    hide(ordinary_lines);
    hide(joined);
    hide(keeps);
    hide(are_events_of);
    hide(are_kept_ids);
    hide(are_groups_of);
    hide(lines_leave_room);
    hide(has_copies);
    hide(row_of_member);
    hide(all_alone);
    hide(each_alone);
    hide(may_lack);
    hide(own_of_feds);
    let r = lemma_whole_events(steps, ctx, listed, w, whole, j, None, outcomes, filters, parts, at);
    reveal(gives_detections);
    let own = row_of_member(ctx, vars_of(links), own_of_feds(feds));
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
            assert(matched(rows, joined(ctx, keeps(ctx, None)), own)) by {
                reveal(joins_all_right);
                lemma_ordinary_rows(
                    lines,
                    l,
                    chain,
                    w,
                    s,
                    x,
                    ctx,
                    keeps(ctx, None),
                    links,
                    feds,
                    zeros,
                    whole.from,
                    source,
                    there,
                );
            }
            let members = choose|members: Seq<Member>| #[trigger]
                along(rows, members, own) && members.to_multiset() == joined(
                    ctx,
                    keeps(ctx, None),
                ).to_multiset();
            lemma_alone_groups(ctx, members);
            let groups = each_alone(ctx, members);
            assert(events_read(steps, whole.l, ctx, w, at, r.2, own));
            assert(events_found(ctx, groups).len() == members.len()) by {
                reveal(each_alone);
            }
            assert(events_ask(steps, whole.l, ctx, w, below(r.2, at), rows, groups));
            assert(groups.len() == members.len()) by {
                reveal(each_alone);
            }
            assert(are_groups_of(ctx, groups));
        }
        assert(says_plan(whole.from, source) && within(there, at));
    }
    r
}

} // verus!
