//! The rows of the plan of a rule of which some events may be absent.
//!
//! What is proved ([`lemma_absent_gives`]): for a rule with `match .. over` a tumbling or hopping
//! window, of which no two events that may be absent are tested against each other
//! (`apart::joins_apart`), as with `condition: $a and #b >= 0 and #c >= 0`, the rows of the plan for
//! which `condition` is met are ones that the meaning allows (`allowed::rows_allowed`): one for each
//! group of its events, and no other. The joined rows of each window are its members
//! (`alone::lemma_alone_inside`); those that stand below the `group` are the ones with an event for
//! each need of `match` (`needs::lemma_matched_rows`), which are the members that the meaning
//! groups ([`lemma_window_kept`]), and a member without a value for a thing of `match` is in no
//! group of the meaning ([`lemma_grouped_more`]).
//!
//! What is asked of the query and of the lowering is in [`is_asked_apart`], of the world in
//! [`is_given`]. Over the rows stands the step that takes the columns of the counts away, which
//! `#b >= 0` has (`plans::are_steps`), and [`lemma_absent_returns`] is of what it leaves: the rows of
//! the plan that is returned.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::algebra::seqs::{lemma_filter_has, lemma_filter_push};
use opentide_semantics::env::{Scope, Table, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Value, value_at};
use opentide_yaral::reading::{Part, Query, Window as Matched};
use vstd::prelude::*;
use vstd::std_specs::btree::btree_set_inv;

use super::Lowering;
use super::absent_all::{left_joint, row_of_several};
use super::allowed::{
    aggregates_alone, first_is_free, lemma_rows_allowed, plain_rule, rows_allowed,
};
use super::alone::{asks_alone, last_pane, last_panes, lefts_of, lemma_alone_inside};
use super::apart::{UpApart, is_up_apart, joins_apart, none_linked};
use super::by_window::{all_panes, one_pane, paned_right};
use super::carried::above;
use super::conditions::{are_conditions, ctx_above, lines_covered};
use super::entire::{
    are_rows_of, at_window, in_window, lemma_by_window, lemma_groups_of, orders, window_by,
};
use super::exists::denies_none;
use super::fed::Fed;
use super::fits::{grows, has_own, proved_in, widens};
use super::found_groups::{
    are_found_of, are_joined, are_kept, are_the_groups, groups_ask, lemma_same_kept,
};
use super::group_row::{comes_before, in_turn, lemma_before_on, lemma_steps_before};
use super::grouped::{Aim, members_at, pages};
use super::grouping::{are_keys, names_of};
use super::having::all_have;
use super::joins::{events_sized, is_full, none_alone, pivot_of};
use super::lacked::names_all;
use super::lefts::{starts_at, starts_first};
use super::lines::{Steps, are_lines, columns_of, steps_through};
use super::linked::{Said, input_at};
use super::matched::{along, matched};
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::events::{Ctx as Pages, Member, joined};
use super::meaning::stages::groups::{
    Group, Span, grouped, keeps, key_of, match_values, spans, spans_of, window_of,
};
use super::meaning::stages::reads::match_by;
use super::needs::{
    finds_matched, is_matched, lemma_kept_members, lemma_matched_rows, matched_at, same_there,
};
use super::ordinary::{Made as Lines, finds_inputs, lemma_events_made, made_right, ordinary_lines};
use super::paired::{joint, vars_of};
use super::plans::{are_behind, are_steps, ends_there};
use super::query::{Read, Window, has_joins, read_by};
use super::spans::{Lie, lemma_one_window};
use super::started::{is_new, lemma_groups, lemma_starts, nothing_later, starts_plainly};
use super::stood::{one_each, plain_lines};
use super::together::all_inputs;
use super::uncounted::{lemma_counts_gone, names_bare};
use super::whole::{Made, Whole, is_made, is_plan_of, lemma_whole_groups, of_count, says_values};
use super::windowed::starts_some;
use crate::form::{Aggregate, Term};
use crate::made::says_plan;
use crate::told::{kept, rows::within};

verus! {

// ---- Members that are in no group
/// Members without a key change no group.
proof fn lemma_grouped_more(ctx: Pages, span: Option<Span>, a: Seq<Member>, b: Seq<Member>)
    requires
        forall|i: int| 0 <= i < b.len() ==> key_of(ctx, span, #[trigger] b[i]) is None,
    ensures
        grouped(ctx, span, a + b) == grouped(ctx, span, a),
    decreases b.len(),
{
    hide(key_of);
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        let less = b.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies key_of(
            ctx,
            span,
            #[trigger] less[i],
        ) is None by {
            assert(less[i] == b[i]);
        }
        lemma_grouped_more(ctx, span, a, less);
        assert((a + b).drop_last() =~= a + less);
        assert((a + b).last() == b[b.len() - 1]);
    }
}

/// Some things are those of which something holds and the others.
proof fn lemma_split<A>(s: Seq<A>, f: spec_fn(A) -> bool)
    ensures
        (s.filter(f) + s.filter(|x: A| !f(x))).to_multiset() == s.to_multiset(),
    decreases s.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    let g = |x: A| !f(x);
    reveal(Seq::filter);
    if s.len() == 0 {
        assert(s.filter(f) + s.filter(g) =~= s);
    } else {
        let (less, x) = (s.drop_last(), s.last());
        lemma_split(less, f);
        assert(s =~= less.push(x));
        lemma_filter_push(less, x, f);
        lemma_filter_push(less, x, g);
        vstd::seq_lib::lemma_multiset_commutative(less.filter(f), less.filter(g));
        vstd::seq_lib::lemma_multiset_commutative(s.filter(f), s.filter(g));
        assert(s.to_multiset() == less.to_multiset().insert(x));
        if f(x) {
            assert(s.filter(f) == less.filter(f).push(x));
            assert(s.filter(g) == less.filter(g));
            assert(s.filter(f).to_multiset() == less.filter(f).to_multiset().insert(x));
        } else {
            assert(s.filter(g) == less.filter(g).push(x));
            assert(s.filter(f) == less.filter(f));
            assert(s.filter(g).to_multiset() == less.filter(g).to_multiset().insert(x));
        }
        assert((s.filter(f) + s.filter(g)).to_multiset() =~= s.to_multiset());
    }
}

/// It is the same which of two things rows are kept by first.
proof fn lemma_kept_twice(
    rows: Table,
    f: spec_fn(Tuple) -> bool,
    g: spec_fn(Tuple) -> bool,
    h: spec_fn(Tuple) -> bool,
)
    requires
        forall|i: int| 0 <= i < rows.len() ==> g(#[trigger] rows[i]) == h(rows[i]),
    ensures
        rows.filter(f).filter(g) == rows.filter(h).filter(f),
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        let (less, t) = (rows.drop_last(), rows.last());
        assert forall|i: int| 0 <= i < less.len() implies g(#[trigger] less[i]) == h(less[i]) by {
            assert(less[i] == rows[i]);
        }
        lemma_kept_twice(less, f, g, h);
        assert(g(rows[rows.len() - 1]) == h(rows[rows.len() - 1]));
        assert(rows =~= less.push(t));
        lemma_filter_push(less, t, f);
        lemma_filter_push(less, t, h);
        lemma_filter_push(less.filter(f), t, g);
        lemma_filter_push(less.filter(h), t, f);
    }
}

/// Rows that are those of some members are so of members that are among them, and what says more
/// of each says less of it too.
proof fn lemma_matched_among(
    rows: Table,
    members: Seq<Member>,
    is: spec_fn(Tuple, Member) -> bool,
    among: spec_fn(Tuple, Member) -> bool,
)
    requires
        matched(rows, members, is),
        forall|t: Tuple, m: Member| #[trigger] is(t, m) && members.contains(m) ==> among(t, m),
    ensures
        matched(rows, members, among),
{
    let ys = choose|ys: Seq<Member>| #[trigger]
        along(rows, ys, is) && ys.to_multiset() == members.to_multiset();
    ys.to_multiset_ensures();
    members.to_multiset_ensures();
    assert forall|i: int| 0 <= i < rows.len() implies among(#[trigger] rows[i], ys[i]) by {
        assert(ys.contains(ys[i]));
        assert(ys.to_multiset().count(ys[i]) > 0);
        assert(members.contains(ys[i]));
        assert(is(rows[i], ys[i]));
    }
    assert(along(rows, ys, among));
}

/// Rows that are kept by what they have in their columns.
proof fn lemma_kept_is(rows: Table, holds: spec_fn(Record) -> bool, f: spec_fn(Tuple) -> bool)
    requires
        forall|i: int| 0 <= i < rows.len() ==> f(#[trigger] rows[i]) == holds(rows[i].row),
    ensures
        kept(rows, holds) == rows.filter(f),
{
    lemma_same_kept(rows, |one: Tuple| holds(one.row), f);
}

// ---- The rows below the group
/// The members of a window that the meaning groups.
pub(super) open spec fn keyed_members(ctx: Pages, span: Option<Span>) -> Seq<Member> {
    joined(ctx, keeps(ctx, span)).filter(|m: Member| match_values(ctx, m) is Some)
}

/// Whether these are the rows of the members of the windows of the query that have a value for
/// each thing of `match`, one for each, as `entire::rows_of_members` says of all.
pub(super) open spec fn rows_of_keyed(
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
        ) && keyed_members(ctx, windows[i]).contains(members[i])
    &&& forall|span: Option<Span>| #[trigger]
        spans(ctx).contains(span) ==> members_at(
            windows,
            members,
            members.len(),
            span,
        ).to_multiset() == keyed_members(ctx, span).to_multiset()
}

/// The windows of a query are those of its `match`.
proof fn lemma_spans_are(ctx: Pages, asked: Matched)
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

/// Where the rows of each window are those of its members that the meaning groups, all the rows
/// are of such members in their windows.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_keyed_windows(
    ctx: Pages,
    asked: Matched,
    rows: Table,
    by: spec_fn(Tuple) -> Option<Span>,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
) -> (r: (Seq<Option<Span>>, Seq<Member>))
    requires
        window_of(ctx.query) == Some(asked),
        forall|sp: Span| #[trigger]
            spans_of(ctx, asked).contains(sp) ==> matched(
                at_window(rows, by, Some(sp)),
                keyed_members(ctx, Some(sp)),
                own(Some(sp)),
            ),
        forall|i: int|
            0 <= i < rows.len() ==> by(#[trigger] rows[i]) is Some && spans_of(ctx, asked).contains(
                by(rows[i])->0,
            ),
    ensures
        rows_of_keyed(ctx, own, r.0, r.1, rows),
{
    hide(spans_of);
    hide(keyed_members);
    hide(spans);
    let all = spans_of(ctx, asked);
    let of = |span: Option<Span>|
        if span is Some && all.contains(span->0) {
            choose|ys: Seq<Member>| #[trigger]
                along(at_window(rows, by, span), ys, own(span)) && ys.to_multiset()
                    == keyed_members(ctx, span).to_multiset()
        } else {
            Seq::empty()
        };
    assert forall|span: Option<Span>|
        along(#[trigger] at_window(rows, by, span), of(span), own(span)) by {
        if span is Some && all.contains(span->0) {
            assert(matched(at_window(rows, by, span), keyed_members(ctx, span), own(span)));
        } else {
            let here = in_window(by, span);
            assert forall|i: int| 0 <= i < rows.len() implies !here(#[trigger] rows[i]) by {}
            opentide_semantics::algebra::seqs::lemma_filter_none(rows, here);
            assert(at_window(rows, by, span).len() == 0);
        }
    }
    let members = lemma_by_window(rows, by, of, own);
    let windows = rows.map_values(by);
    lemma_spans_are(ctx, asked);
    assert forall|span: Option<Span>| #[trigger] spans(ctx).contains(span) implies of(
        span,
    ).to_multiset() == keyed_members(ctx, span).to_multiset() by {
        assert(all.contains(span->0));
        assert(matched(at_window(rows, by, span), keyed_members(ctx, span), own(span)));
    }
    assert forall|i: int| 0 <= i < rows.len() implies spans(ctx).contains(#[trigger] windows[i])
        && own(windows[i])(rows[i], members[i]) && keyed_members(ctx, windows[i]).contains(
        members[i],
    ) by {
        let span = windows[i];
        assert(span == by(rows[i]));
        assert(all.contains(by(rows[i])->0));
        assert(spans(ctx).contains(span));
        assert(own(by(rows[i]))(rows[i], members[i]));
        let (ys, meant) = (of(span), keyed_members(ctx, span));
        assert(ys.contains(members[i]));
        ys.to_multiset_ensures();
        meant.to_multiset_ensures();
        assert(ys.to_multiset() == meant.to_multiset());
        assert(ys.to_multiset().count(members[i]) > 0);
    }
    assert forall|span: Option<Span>| #[trigger] spans(ctx).contains(span) implies members_at(
        windows,
        members,
        members.len(),
        span,
    ).to_multiset() == keyed_members(ctx, span).to_multiset() by {
        assert(members_at(windows, members, members.len(), span) == of(span));
    }
    (windows, members)
}

/// The rows that are found for such rows are those of the query: the members that are in no
/// group are all that the meaning has beside them.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_found_keyed(
    l: Lowering,
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    rows: Table,
    out: Table,
)
    requires
        are_found_of(l, ctx, m, w, at, windows, members, out),
        rows_of_keyed(ctx, own, windows, members, rows),
        match_by(ctx.query).len() > 0,
        window_of(ctx.query) matches Some(window) && !(window.kind is After) && !(
        window.kind is Before),
    ensures
        are_rows_of(l, ctx, m, w, at, out),
{
    hide(are_the_groups);
    hide(are_kept);
    hide(spans);
    hide(joined);
    hide(keeps);
    hide(members_at);
    hide(grouped);
    hide(match_values);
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
    let valued = |m: Member| match_values(ctx, m) is Some;
    let none = |m: Member| !valued(m);
    let here = |span: Option<Span>| members_at(windows, members, members.len(), span);
    let of = |span: Option<Span>| here(span) + joined(ctx, keeps(ctx, span)).filter(none);
    assert forall|span: Option<Span>| #[trigger] spans(ctx).contains(span) implies of(
        span,
    ).to_multiset() == joined(ctx, keeps(ctx, span)).to_multiset() by {
        let all = joined(ctx, keeps(ctx, span));
        lemma_split(all, valued);
        assert(all.filter(|m: Member| !valued(m)) == all.filter(none));
        assert(keyed_members(ctx, span) == all.filter(valued));
        vstd::seq_lib::lemma_multiset_commutative(here(span), all.filter(none));
        vstd::seq_lib::lemma_multiset_commutative(all.filter(valued), all.filter(none));
    }
    assert(orders(ctx, of));
    assert forall|span: Option<Span>| #[trigger]
        pages(ctx, windows, members, span) == grouped(ctx, span, of(span)) by {
        let all = joined(ctx, keeps(ctx, span));
        lemma_split(all, valued);
        assert(all.filter(|m: Member| !valued(m)) == all.filter(none));
        let rest = all.filter(none);
        assert forall|i: int| 0 <= i < rest.len() implies key_of(
            ctx,
            span,
            #[trigger] rest[i],
        ) is None by {
            assert(rest.contains(rest[i]));
            lemma_filter_has(all, none, rest[i]);
            assert(!valued(rest[i]));
        }
        lemma_grouped_more(ctx, span, here(span), rest);
    }
    lemma_groups_of(ctx, windows, members, of, groups, first);
}

// ---- One window
/// Whether a row of the left joins is that of a member in a window.
pub(super) open spec fn own_apart(
    ctx: Pages,
    up: UpApart,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    zero: spec_fn(int, int) -> Value,
) -> spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool {
    |span: Option<Span>|
        {
            let n = up.apart.links.len() as int;
            let start = match span {
                Some(sp) => sp.start,
                None => 0,
            };
            row_of_several(
                ctx,
                left_joint(
                    joint(vars_of(up.apart.links), one_pane(feds.take(n), panes.take(n), start), n),
                    vars_of(up.apart.lasts),
                    up.apart.ones,
                    zero,
                    last_pane(feds, panes, n, start),
                    up.apart.lasts.len() as int,
                ),
            )
        }
}

/// What the left joins are given of the world, and what the `group` reads of their rows: as
/// `ruled::Given` and `ruled::Grouped`, with what an absent event has for each zero (`zero`).
pub(super) ghost struct Absent {
    pub s: Scope,
    pub x: Said,
    pub said: Seq<Said>,
    pub lie: Lie,
    pub feds: Seq<Fed>,
    pub panes: Seq<Option<Lie>>,
    pub zeros: spec_fn(int, int) -> opentide_semantics::value::Text,
    pub zero: spec_fn(int, int) -> Value,
    /// The first of the events that have to be there, whose window is that of the group.
    pub k: int,
    pub m: int,
    pub aims: Seq<Aim>,
    pub values: spec_fn(Record) -> Seq<Value>,
    pub good: spec_fn(Record) -> bool,
}

/// Whether that is what the source gives for the joins of a query.
pub(super) open spec fn joins_given(
    g: Absent,
    ctx: Pages,
    w: World,
    at: Scope,
    l: Lowering,
    window: Window,
    asked: Matched,
    lines: Lines,
    up: UpApart,
) -> bool {
    let n = up.apart.links.len() as int;
    let e = lefts_of(up.joins, up.apart, g.said);
    &&& within(at, g.s)
    &&& starts_first(l, up.joins[0]@[0]@, g.k)
    &&& paned_right(
        l,
        all_inputs(e),
        window,
        w,
        g.s,
        ctx,
        asked,
        g.lie,
        up.apart.links + up.apart.lasts,
        g.feds,
        g.panes,
    )
    &&& forall|sp: Span| #[trigger]
        spans_of(ctx, asked).contains(sp) ==> asks_alone(
            lines,
            l,
            Some(window),
            e,
            g.feds,
            g.zeros,
            g.zero,
            w,
            g.s,
            all_panes(g.feds.take(n), g.panes.take(n)),
            last_panes(g.feds, g.panes, n),
            g.x,
            ctx,
            keeps(ctx, Some(sp)),
        )
    // A row has the id of an event just where the member has one.
    &&& forall|sp: Span, t: Tuple, m: Member|
        spans_of(ctx, asked).contains(sp) && #[trigger] own_apart(ctx, up, g.feds, g.panes, g.zero)(
            Some(sp),
        )(t, m) && joined(ctx, keeps(ctx, Some(sp))).contains(m) ==> same_there(l, ctx, t.row, m)
}

/// The rows of one window that stand below the `group` are those of its members that the meaning
/// groups, and each is in some window.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_window_kept(
    g: Absent,
    ctx: Pages,
    w: World,
    at: Scope,
    of: Whole,
    up: UpApart,
    l: Lowering,
    events: super::query::Events,
    window: Window,
    asked: Matched,
    lines: Lines,
    needs: Seq<std::collections::BTreeSet<usize>>,
    sp: Span,
    p: means::Plan,
    there: Scope,
)
    requires
        is_up_apart(of, up, l, events, ctx.query, Some(window), true),
        lines.last == up.last,
        names_all(l, ctx.query),
        groups_read(ctx.query).len() == 0,
        ctx.query.matched@.len() <= 1,
        forall|c: int, b: int| #[trigger]
            is_matched(ctx.query, c, b) ==> finds_matched(l, matched_at(ctx.query, c, b)),
        super::needs::are_needs(l, ctx.query, needs),
        joins_given(g, ctx, w, at, l, window, asked, lines, up),
        spans_of(ctx, asked).contains(sp),
        says_plan(up.j, p),
        within(there, at),
    ensures
        table(w, p, there) matches Ok(all) ==> {
            let by = window_by(l, up.joins[0]@[0]@, ctx, asked, g.k);
            let rows = kept(all, |row: Record| all_have(l, row, needs));
            &&& matched(
                at_window(rows, by, Some(sp)),
                keyed_members(ctx, Some(sp)),
                own_apart(ctx, up, g.feds, g.panes, g.zero)(Some(sp)),
            )
            &&& forall|i: int|
                0 <= i < all.len() ==> by(#[trigger] all[i]) is Some && spans_of(
                    ctx,
                    asked,
                ).contains(by(all[i])->0)
        },
{
    hide(is_up_apart);
    hide(names_all);
    hide(groups_read);
    hide(asks_alone);
    hide(paned_right);
    hide(spans_of);
    hide(joined);
    hide(keeps);
    hide(matched);
    hide(row_of_several);
    hide(left_joint);
    hide(same_there);
    hide(finds_matched);
    hide(is_matched);
    hide(all_have);
    let n = up.apart.links.len() as int;
    let first = up.joins[0]@[0]@;
    let own = own_apart(ctx, up, g.feds, g.panes, g.zero)(Some(sp));
    let k = lemma_alone_inside(
        lines,
        ctx,
        w,
        of,
        up,
        l,
        events,
        window,
        true,
        g.said,
        asked,
        g.lie,
        sp,
        g.feds,
        g.panes,
        g.zeros,
        g.zero,
        g.x,
        p,
        there,
        g.s,
    );
    assert(k == g.k);
    if let Ok(all) = table(w, p, there) {
        let by = window_by(l, first, ctx, asked, k);
        let name = above(input_at(l, first, k), "$ws"@);
        let begins = |t: Tuple| starts_at(input_at(l, first, k), sp.start, t);
        let valued = |t: Tuple| all_have(l, t.row, needs);
        let here = in_window(by, Some(sp));
        assert(super::spans::lies(ctx.base.env, asked, g.lie)) by {
            reveal(paned_right);
        }
        assert forall|i: int| 0 <= i < all.len() implies here(#[trigger] all[i]) == begins(all[i])
            && by(all[i]) is Some && spans_of(ctx, asked).contains(by(all[i])->0) by {
            assert(starts_some(ctx, asked, value_at(all[i].row, name)));
            let found = by(all[i])->0;
            assert(spans_of(ctx, asked).contains(found) && value_at(all[i].row, name)
                == Value::Time(found.start));
            lemma_one_window(ctx, asked, g.lie, found, sp);
        }
        let inside = all.filter(begins);
        let meant = joined(ctx, keeps(ctx, Some(sp)));
        let among = |t: Tuple, m: Member| own(t, m) && meant.contains(m);
        assert(matched(inside, meant, own));
        lemma_matched_among(inside, meant, own, among);
        lemma_kept_members(l, ctx, needs, inside, meant, among);
        lemma_kept_twice(all, valued, here, begins);
        let rows = kept(all, |row: Record| all_have(l, row, needs));
        lemma_kept_is(all, |row: Record| all_have(l, row, needs), valued);
        lemma_kept_is(inside, |row: Record| all_have(l, row, needs), valued);
        assert(rows == all.filter(valued));
        assert(kept(inside, |row: Record| all_have(l, row, needs)) == inside.filter(valued));
        assert(at_window(rows, by, Some(sp)) == inside.filter(valued));
        lemma_matched_among(inside.filter(valued), keyed_members(ctx, Some(sp)), among, own);
    }
}

/// The rows below the `group` of such a query are those of the members that the meaning groups,
/// each in its window.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(super) proof fn lemma_below_group(
    g: Absent,
    ctx: Pages,
    w: World,
    at: Scope,
    of: Whole,
    up: UpApart,
    l: Lowering,
    events: super::query::Events,
    window: Window,
    asked: Matched,
    lines: Lines,
    p: means::Plan,
    there: Scope,
) -> (r: (Seq<Option<Span>>, Seq<Member>))
    requires
        is_up_apart(of, up, l, events, ctx.query, Some(window), true),
        !says_values(of.l, ctx.query),
        lines.last == up.last,
        names_all(l, ctx.query),
        groups_read(ctx.query).len() == 0,
        ctx.query.matched@.len() <= 1,
        window_of(ctx.query) == Some(asked),
        spans_of(ctx, asked).len() > 0,
        btree_set_inv(&l.optional),
        forall|i: int| 0 <= i < l.inputs@.len() ==> has_own((#[trigger] l.inputs@[i]).source),
        forall|c: int, b: int| #[trigger]
            is_matched(ctx.query, c, b) ==> finds_matched(l, matched_at(ctx.query, c, b)),
        joins_given(g, ctx, w, at, l, window, asked, lines, up),
        says_plan(of.from, p),
        within(there, at),
    ensures
        table(w, p, there) matches Ok(rows) ==> rows_of_keyed(
            ctx,
            own_apart(ctx, up, g.feds, g.panes, g.zero),
            r.0,
            r.1,
            rows,
        ),
{
    hide(joins_given);
    hide(names_all);
    hide(groups_read);
    hide(spans_of);
    hide(matched);
    hide(own_apart);
    hide(keyed_members);
    hide(rows_of_keyed);
    hide(at_window);
    hide(window_by);
    hide(finds_matched);
    hide(is_matched);
    hide(says_values);
    hide(all_have);
    if let Ok(rows) = table(w, p, there) {
        assert forall|c: int, b: int| #[trigger] is_matched(ctx.query, c, b) implies finds_matched(
            of.l,
            matched_at(ctx.query, c, b),
        ) by {
            assert(finds_matched(l, matched_at(ctx.query, c, b)));
            reveal(finds_matched);
        }
        let (needs, q, here, all) = lemma_matched_rows(
            w,
            up.having,
            up.j,
            of.l,
            ctx.query,
            p,
            there,
            rows,
        );
        let by = window_by(l, up.joins[0]@[0]@, ctx, asked, g.k);
        let own = own_apart(ctx, up, g.feds, g.panes, g.zero);
        assert(super::needs::are_needs(l, ctx.query, needs)) by {
            super::needs::lemma_needs_counts(of.l, l, ctx.query, needs);
        }
        assert forall|row: Record| #[trigger]
            all_have(of.l, row, needs) == all_have(l, row, needs) by {
            reveal(all_have);
        }
        assert forall|sp: Span| #[trigger] spans_of(ctx, asked).contains(sp) implies matched(
            at_window(rows, by, Some(sp)),
            keyed_members(ctx, Some(sp)),
            own(Some(sp)),
        ) && forall|i: int|
            0 <= i < all.len() ==> by(#[trigger] all[i]) is Some && spans_of(ctx, asked).contains(
                by(all[i])->0,
            ) by {
            lemma_window_kept(
                g,
                ctx,
                w,
                at,
                of,
                up,
                l,
                events,
                window,
                asked,
                lines,
                needs,
                sp,
                q,
                here,
            );
            let (f, h) = (
                |t: Tuple| all_have(of.l, t.row, needs),
                |t: Tuple| all_have(l, t.row, needs),
            );
            lemma_same_kept(all, f, h);
            lemma_kept_is(all, |row: Record| all_have(of.l, row, needs), f);
            lemma_kept_is(all, |row: Record| all_have(l, row, needs), h);
            assert(rows == all.filter(f));
            assert(rows == kept(all, |row: Record| all_have(l, row, needs)));
        }
        assert(spans_of(ctx, asked).contains(spans_of(ctx, asked)[0]));
        let valued = |t: Tuple| all_have(of.l, t.row, needs);
        lemma_kept_is(all, |row: Record| all_have(of.l, row, needs), valued);
        assert(rows == all.filter(valued));
        assert forall|i: int| 0 <= i < rows.len() implies by(#[trigger] rows[i]) is Some
            && spans_of(ctx, asked).contains(by(rows[i])->0) by {
            assert(rows.contains(rows[i]));
            lemma_filter_has(all, valued, rows[i]);
            let k = choose|k: int| 0 <= k < all.len() && all[k] == rows[i];
            assert(by(all[k]) is Some);
        }
        lemma_keyed_windows(ctx, asked, rows, by, own)
    } else {
        (Seq::empty(), Seq::empty())
    }
}

// ---- From what `assemble` gives
/// What such a query is made of, as `tied::are_tied` says of one of which each event has to be
/// there.
pub(super) open spec fn are_apart(
    of: Whole,
    made: Made,
    query: Query,
    read: Read,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    up: UpApart,
) -> bool {
    let n = query.outcome@.len() as int;
    &&& steps_through(steps, query.outcome@, made.by, made.grouped)
    &&& proved_in(steps.at[0])
    &&& columns_of(made.outcomes) == steps.made[n]
    &&& comes_before(steps.at[n], made.last)
    &&& are_conditions(
        steps.at[n],
        made.last,
        ctx_above(made.grouped),
        made.filters,
        parts,
        query.condition@,
    )
    &&& made_right(lines, query)
    &&& finds_inputs(lines.was, query)
    &&& lines.last == up.last
    &&& is_up_apart(of, up, made.last, read.events, query, made.window, made.grouped)
}

/// A query of which some events may be absent is made of its lines.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(super) proof fn lemma_apart_made<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    query: Query,
    read: Read<'p>,
) -> (r: (Steps<'a, 's>, Seq<Part>, Lines<'a, 's, 'p>, UpApart<'p>))
    requires
        is_plan_of(of, made, j, query),
        has_joins(before, of, made, query, read),
        btree_set_inv(&made.first.optional),
        is_new(before),
        starts_plainly(query),
        ends_there(query),
        window_of(query) matches Some(w) ==> !(w.kind is After) && !(w.kind is Before),
        plain_lines(query),
        ordinary_lines(query),
        are_lines(made.first, query.outcome@, made.grouped),
        lines_covered(query.condition@),
        absent_apart(made.last),
    ensures
        are_apart(of, made, query, read, r.0, r.1, r.2, r.3),
        proved_in(made.last),
        made.last.optional == made.first.optional,
{
    hide(starts_plainly);
    hide(absent_apart);
    hide(proved_in);
    hide(are_lines);
    hide(are_conditions);
    hide(made_right);
    hide(lines_covered);
    hide(ordinary_lines);
    hide(plain_lines);
    hide(one_each);
    hide(steps_through);
    hide(finds_inputs);
    hide(super::query::are_sorted);
    hide(super::plans::only_filters);
    let n = query.outcome@.len() as int;
    let (first, then) = choose|first: Lowering, then: Lowering| #[trigger]
        read_by(before, first, then, query, made.first, read);
    lemma_starts(before, first, then, query, made.first, read);
    assert(proved_in(made.first));
    let steps = choose|steps: Steps| #[trigger] is_made(made, steps, query);
    assert(steps.at[0] == made.first);
    lemma_steps_before(steps, query.outcome@, made.by, made.grouped, 0, n);
    assert(steps.at[n].optional == made.first.optional);
    assert(grows(steps.at[n], made.last));
    lemma_before_on(made.first, steps.at[n], made.last);
    assert(proved_in(made.last)) by {
        assert(proved_in(steps.at[n]));
        reveal(proved_in);
    }
    lemma_joins_apart(before, first, then, query, made.first, made.last, read);
    assert(made.window == read.rest.window);
    let parts = choose|parts: Seq<Part>| #[trigger]
        are_conditions(
            steps.at[n],
            made.last,
            ctx_above(made.grouped),
            made.filters,
            parts,
            query.condition@,
        );
    let up = choose|up: UpApart| #[trigger]
        is_up_apart(of, up, made.last, read.events, query, made.window, made.grouped);
    lemma_events_made(first, then, query, read.events, up.last);
    let lines = choose|m: Lines| #[trigger]
        made_right(m, query) && m.l == then && m.now == read.events && m.last == up.last
            && m.was.inputs == first.inputs && finds_inputs(m.was, query);
    (steps, parts, lines, up)
}

/// What is asked of the lowering of the events that may be absent: one may and one has to be
/// there, each placeholder is of one that has to be there too, and no two that may be absent are
/// tested against each other.
pub(super) open spec fn absent_apart(l: Lowering) -> bool {
    &&& none_alone(l)
    &&& none_linked(l)
    &&& !is_full(l)
    &&& exists|i: usize| #[trigger] l.optional@.contains(i) && i < l.inputs@.len()
    &&& exists|i: usize| !(#[trigger] l.optional@.contains(i)) && i < l.inputs@.len()
}

/// The joins of such a query are as `chains_apart` asks.
#[verifier::spinoff_prover]
proof fn lemma_joins_apart(
    before: Lowering,
    first: Lowering,
    then: Lowering,
    query: Query,
    after: Lowering,
    last: Lowering,
    read: Read,
)
    requires
        read_by(before, first, then, query, after, read),
        is_new(before),
        starts_plainly(query),
        ends_there(query),
        window_of(query) matches Some(w) ==> !(w.kind is After) && !(w.kind is Before),
        plain_lines(query),
        ordinary_lines(query),
        super::tied::starts_right(first, then, after, query),
        comes_before(after, last),
        !after.search,
        absent_apart(last),
    ensures
        joins_apart(last, read.events, query, read.rest.window),
{
    hide(super::query::are_sorted);
    hide(super::expr::covered);
    hide(none_alone);
    hide(none_linked);
    hide(starts_plainly);
    assert(nothing_later(query) && query.setup@.len() == 0) by {
        reveal(starts_plainly);
    }
    lemma_events_made(first, then, query, read.events, read.events);
    let m = choose|m: Lines| #[trigger]
        made_right(m, query) && m.l == then && m.now == read.events && m.last == read.events
            && m.was.inputs == first.inputs && m.was.rows == first.rows && m.was.search
            == first.search && finds_inputs(m.was, query);
    assert(grows(m.mid, m.is));
    assert(grows(m.is, m.l));
    assert(widens(after, Lowering { defined: after.defined, ..last }));
    assert(then.inputs@.len() == first.inputs@.len());
    assert(read.events.wheres@.len() == 0) by {
        if m.sorting.wheres.len() > 0 {
            let n = m.sorting.wheres[0];
            assert(m.sorting.places[n] is Where);
        }
    }
    assert(last.search == after.search);
    assert(events_sized(last, read.events)) by {
        assert(read.events.bound@.len() == first.inputs@.len());
        assert(read.events.filters@.len() == first.inputs@.len());
    }
    if let Some(w) = read.rest.window {
        assert(pivot_of(w.kind) is None);
    }
    assert(last.inputs@.len() > 1) by {
        let a = choose|i: usize| #[trigger] last.optional@.contains(i) && i < last.inputs@.len();
        let b = choose|i: usize| !(#[trigger] last.optional@.contains(i)) && i < last.inputs@.len();
        assert(a != b);
    }
}

// ---- The theorem
/// Whether the keys and the aggregates of the `group` read on the rows below it what the pages
/// read of their members (`entire::group_reads`).
pub(super) open spec fn keyed_reads(
    g: Absent,
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    w: World,
    at: Scope,
    by: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    up: UpApart,
) -> bool {
    forall|windows: Seq<Option<Span>>, members: Seq<Member>, rows: Table| #[trigger]
        rows_of_keyed(ctx, own_apart(ctx, up, g.feds, g.panes, g.zero), windows, members, rows)
            ==> are_joined(
            l,
            ctx,
            g.m,
            w,
            at,
            by,
            aggs,
            g.aims,
            windows,
            members,
            g.values,
            g.good,
            rows,
        ) && groups_ask(steps, l, ctx, g.m, w, at, windows, members, names_of(by), g.aims)
}

/// Whether the world gives a query of which some events may be absent what its plan asks.
pub(super) open spec fn is_given(
    g: Absent,
    of: Whole,
    made: Made,
    ctx: Pages,
    w: World,
    at: Scope,
    window: Window,
    asked: Matched,
    steps: Steps,
    lines: Lines,
    up: UpApart,
) -> bool {
    &&& joins_given(g, ctx, w, at, made.last, window, asked, lines, up)
    &&& in_turn(ctx.query.outcome@, g.m)
    &&& made.by || g.m == ctx.query.outcome@.len()
    &&& forall|by: Seq<(String, Term)>| #[trigger]
        are_keys(of.l, made.keys, of.bounds, by) ==> keyed_reads(
            g,
            steps,
            made.last,
            ctx,
            w,
            at,
            by,
            made.outcomes.aggregates@ + of.counts,
            up,
        )
}

/// What is asked of a rule of which some events may be absent, of what `assemble` gives of it, and
/// of the world.
pub(super) open spec fn is_asked_apart<'a, 's, 'p>(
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
) -> bool {
    // What `assemble` gives.
    &&& is_plan_of(of, made, j, ctx.query)
    &&& has_joins(before, of, made, ctx.query, read)
    // The query.
    &&& groups_read(ctx.query).len() == 0
    &&& plain_lines(ctx.query)
    &&& ordinary_lines(ctx.query)
    &&& window_of(ctx.query) == Some(asked)
    &&& !(asked.kind is After) && !(asked.kind is Before)
    &&& starts_plainly(ctx.query)
    &&& ends_there(ctx.query)
    &&& match_by(ctx.query).len() > 0
    &&& match_by(ctx.query)[0].is is Variable
    &&& are_lines(made.first, ctx.query.outcome@, true)
    &&& lines_covered(ctx.query.condition@)
    &&& asked.kind is Tumbling ==> denies_none(
        ctx.query,
    )
    // The lowering, where its code is not proved.
    &&& names_all(made.last, ctx.query)
    &&& absent_apart(made.last)
    &&& btree_set_inv(&made.first.optional)
    &&& forall|i: int|
        0 <= i < made.last.inputs@.len() ==> has_own((#[trigger] made.last.inputs@[i]).source)
    &&& forall|c: int, b: int| #[trigger]
        is_matched(ctx.query, c, b) ==> finds_matched(made.last, matched_at(ctx.query, c, b))
    &&& made.window == Some(window)
    &&& is_new(before)
    &&& !says_values(of.l, ctx.query)
    // The world.
    &&& spans_of(ctx, asked).len() > 0
    &&& w.env == ctx.base.env
    &&& forall|steps: Steps<'a, 's>, parts: Seq<Part>, lines: Lines<'a, 's, 'p>, up: UpApart<'p>|
     #[trigger]
        are_apart(of, made, ctx.query, read, steps, parts, lines, up) ==> exists|g: Absent|
         #[trigger]
            is_given(g, of, made, ctx, w, at, window, asked, steps, lines, up)
}

/// The rows of a rule of which some events may be absent are those of its meaning: one for each
/// group of the events for which `condition` is met, and no other.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub(super) proof fn lemma_absent_rows<'a, 's, 'p>(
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
        is_asked_apart(before, of, made, j, ctx, read, asked, window, w, at),
        says_plan(of.mid, p),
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
    hide(names_all);
    hide(absent_apart);
    hide(are_lines);
    hide(lines_covered);
    hide(ordinary_lines);
    hide(plain_lines);
    hide(starts_plainly);
    hide(is_new);
    hide(groups_read);
    hide(spans_of);
    hide(are_steps);
    hide(are_behind);
    hide(are_rows_of);
    hide(are_found_of);
    hide(are_joined);
    hide(groups_ask);
    hide(rows_of_keyed);
    hide(own_apart);
    hide(are_keys);
    hide(made_right);
    hide(finds_inputs);
    hide(are_conditions);
    hide(steps_through);
    hide(comes_before);
    hide(super::whole::is_whole);
    hide(says_values);
    hide(joins_given);
    hide(finds_matched);
    hide(is_matched);
    hide(in_turn);
    hide(read_by);
    assert(super::query::is_read(before, ctx.query, made.first, read) && made.grouped
        == read.grouped && made.window == read.rest.window) by {
        reveal(has_joins);
    }
    lemma_groups(before, ctx.query, made.first, read);
    assert(made.grouped);
    let (steps, parts, lines, up) = lemma_apart_made(before, of, made, j, ctx.query, read);
    let g = choose|g: Absent| #[trigger]
        is_given(g, of, made, ctx, w, at, window, asked, steps, lines, up);
    assert(!of.beside) by {
        reveal(is_plan_of);
    }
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
    assert(ctx.query.matched@.len() <= 1) by {
        reveal(starts_plainly);
    }
    let aggs = made.outcomes.aggregates@ + of.counts;
    let (by, source, there) = lemma_whole_groups(
        steps,
        made.last,
        ctx,
        made.by,
        g.m,
        w,
        of,
        j,
        made.keys,
        Some(window),
        made.outcomes,
        g.aims,
        made.filters,
        parts,
        p,
        at,
    );
    if let Ok(rows) = table(w, source, there) {
        let (windows, members) = lemma_below_group(
            g,
            ctx,
            w,
            at,
            of,
            up,
            made.last,
            read.events,
            window,
            asked,
            lines,
            source,
            there,
        );
        let own = own_apart(ctx, up, g.feds, g.panes, g.zero);
        assert(rows_of_keyed(ctx, own, windows, members, rows));
        assert(keyed_reads(g, steps, made.last, ctx, w, at, by, aggs, up));
        assert(are_joined(
            made.last,
            ctx,
            g.m,
            w,
            at,
            by,
            aggs,
            g.aims,
            windows,
            members,
            g.values,
            g.good,
            rows,
        ));
        let out = table(w, p, at)->Ok_0;
        assert(are_found_of(made.last, ctx, g.m, w, at, windows, members, out));
        lemma_found_keyed(made.last, ctx, g.m, w, at, own, windows, members, rows, out);
    }
    (source, there, g.m)
}

/// So they are ones that the meaning allows.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_absent_gives<'a, 's, 'p>(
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
) -> (r: (means::Plan, Scope))
    requires
        is_asked_apart(before, of, made, j, ctx, read, asked, window, w, at),
        plain_rule(ctx),
        aggregates_alone(ctx.query),
        first_is_free(ctx),
        says_plan(of.mid, p),
    ensures
        are_behind(j, of.mid, of.steps),
        are_steps(of.then, of.steps, false, of.tail, of.counted),
        of.tail.len() == 0,
        says_plan(of.from, r.0),
        within(r.1, at),
        table(w, r.0, r.1) is Ok ==> (table(w, p, at) matches Ok(out) && rows_allowed(
            made.last,
            ctx,
            w,
            at,
            out,
        )),
{
    hide(is_asked_apart);
    hide(rows_allowed);
    hide(are_rows_of);
    hide(plain_rule);
    hide(first_is_free);
    hide(aggregates_alone);
    hide(in_turn);
    hide(are_steps);
    hide(are_behind);
    let r = lemma_absent_rows(before, of, made, j, ctx, read, asked, window, w, at, p);
    if table(w, r.0, r.1) is Ok {
        lemma_rows_allowed(made.last, ctx, r.2, w, at, table(w, p, at)->Ok_0);
    }
    (r.0, r.1)
}

/// The plan that is returned gives them without the columns of the counts, where no variable of the
/// groups has a name with a `$` before it (`uncounted::names_bare`).
#[verifier::spinoff_prover]
pub(super) proof fn lemma_absent_returns<'a, 's, 'p>(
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
) -> (r: (means::Plan, Scope))
    requires
        is_asked_apart(before, of, made, j, ctx, read, asked, window, w, at.part(0)),
        of.counted.len() > 0,
        names_bare(made.last),
        plain_rule(ctx),
        aggregates_alone(ctx.query),
        first_is_free(ctx),
        says_plan(j, p),
    ensures
        says_plan(of.from, r.0),
        within(r.1, at),
        table(w, r.0, r.1) is Ok ==> (table(w, p, at) matches Ok(out) && rows_allowed(
            of.l,
            ctx,
            w,
            at,
            out,
        )),
{
    hide(is_asked_apart);
    hide(rows_allowed);
    hide(plain_rule);
    hide(first_is_free);
    hide(aggregates_alone);
    hide(are_steps);
    hide(are_behind);
    hide(names_bare);
    let low = at.part(0);
    lemma_asked_lines(before, of, made, j, ctx, read, asked, window, w, low);
    assert(of.tail =~= Seq::empty());
    let q = lemma_counts_gone(
        made.last,
        of.l,
        of.then,
        ctx,
        j,
        of.mid,
        of.steps,
        of.counted,
        w,
        at,
        p,
    );
    lemma_absent_gives(before, of, made, j, ctx, read, asked, window, w, low, q)
}

/// What stands over the rows of such a query.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_absent_steps<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    query: Query,
    read: Read<'p>,
)
    requires
        is_plan_of(of, made, j, query),
        has_joins(before, of, made, query, read),
        btree_set_inv(&made.first.optional),
        is_new(before),
        starts_plainly(query),
        ends_there(query),
        window_of(query) matches Some(w) ==> !(w.kind is After) && !(w.kind is Before),
        plain_lines(query),
        ordinary_lines(query),
        match_by(query).len() > 0,
        match_by(query)[0].is is Variable,
        are_lines(made.first, query.outcome@, true),
        lines_covered(query.condition@),
        absent_apart(made.last),
    ensures
        are_behind(j, of.mid, of.steps),
        are_steps(of.then, of.steps, false, of.tail, of.counted),
        of.tail.len() == 0,
        of.l == (Lowering { counts: of.l.counts, ..made.last }),
        of.l.counts@.len() == 0,
        forall|k: int| 0 <= k < of.counted.len() ==> of_count((#[trigger] of.counted[k])@),
{
    hide(is_plan_of);
    hide(has_joins);
    hide(absent_apart);
    hide(are_lines);
    hide(lines_covered);
    hide(ordinary_lines);
    hide(plain_lines);
    hide(starts_plainly);
    hide(ends_there);
    hide(is_new);
    hide(are_steps);
    hide(are_behind);
    hide(super::whole::is_whole);
    hide(is_up_apart);
    hide(read_by);
    hide(super::query::is_read);
    hide(window_of);
    hide(match_by);
    hide(are_apart);
    hide(proved_in);
    assert(super::query::is_read(before, query, made.first, read) && made.grouped == read.grouped)
        by {
        reveal(has_joins);
    }
    lemma_groups(before, query, made.first, read);
    let (steps, parts, lines, up) = lemma_apart_made(before, of, made, j, query, read);
    assert(is_up_apart(of, up, made.last, read.events, query, made.window, made.grouped)) by {
        reveal(are_apart);
    }
    lemma_up_apart(of, up, made.last, read.events, query, made.window, made.grouped);
    assert(super::whole::is_whole(of, j, Some(made.keys), made.window, made.outcomes, made.filters))
        by {
        reveal(is_plan_of);
    }
    lemma_whole_over(of, j, made.keys, made.window, made.outcomes, made.filters);
}

/// What `whole::is_whole` says of the steps over a grouped plan.
#[verifier::spinoff_prover]
proof fn lemma_whole_over(
    of: Whole,
    j: formal::Json,
    keys: Seq<(String, crate::form::Term)>,
    window: Option<Window>,
    outcomes: super::query::Outcomes,
    filters: Seq<(crate::form::Predicate, opentide_core::ByteSpan)>,
)
    requires
        super::whole::is_whole(of, j, Some(keys), window, outcomes, filters),
    ensures
        are_behind(j, of.mid, of.steps),
        are_steps(of.then, of.steps, false, of.tail, of.counted),
        of.l.counts@.len() == 0,
        forall|k: int| 0 <= k < of.counted.len() ==> of_count((#[trigger] of.counted[k])@),
{
    hide(are_steps);
    hide(are_behind);
    hide(super::plans::are_gathered);
}

/// What `apart::is_up_apart` says of the steps of `after` and of the lowering that is left.
#[verifier::spinoff_prover]
proof fn lemma_up_apart(
    of: Whole,
    up: UpApart,
    l: Lowering,
    events: super::query::Events,
    query: Query,
    window: Option<Window>,
    grouped: bool,
)
    requires
        is_up_apart(of, up, l, events, query, window, grouped),
    ensures
        of.tail.len() == 0,
        of.l == (Lowering { counts: of.l.counts, ..l }),
{
    hide(says_values);
    hide(super::joins::is_order);
    hide(super::apart::are_chains);
    hide(super::joins::stand_apart);
    hide(super::joins::joined_apart_as);
    hide(super::plans::only_filters);
    hide(super::having::keeps_matched);
}

/// The same of a rule as [`is_asked_apart`] has it.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_asked_lines<'a, 's, 'p>(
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
)
    requires
        is_asked_apart(before, of, made, j, ctx, read, asked, window, w, at),
    ensures
        are_behind(j, of.mid, of.steps),
        are_steps(of.then, of.steps, false, of.tail, of.counted),
        of.tail.len() == 0,
        of.l == (Lowering { counts: of.l.counts, ..made.last }),
        of.l.counts@.len() == 0,
        forall|k: int| 0 <= k < of.counted.len() ==> of_count((#[trigger] of.counted[k])@),
{
    hide(is_plan_of);
    hide(has_joins);
    hide(names_all);
    hide(absent_apart);
    hide(are_lines);
    hide(lines_covered);
    hide(ordinary_lines);
    hide(plain_lines);
    hide(starts_plainly);
    hide(ends_there);
    hide(is_new);
    hide(groups_read);
    hide(spans_of);
    hide(says_values);
    hide(finds_matched);
    hide(is_matched);
    hide(window_of);
    hide(match_by);
    hide(are_apart);
    hide(is_given);
    hide(denies_none);
    hide(has_own);
    hide(btree_set_inv);
    hide(are_steps);
    hide(are_behind);
    lemma_absent_steps(before, of, made, j, ctx.query, read);
}

} // verus!
