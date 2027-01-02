//! The keys of the joined rows of an ordinary rule with a window: each row that is that of some
//! events in a window has the values of what `match` lists of them, and the ends of the window,
//! under the keys of the `group`.
//!
//! What is proved ([`lemma_keys_joined`]): the first part of `found_groups::are_joined`, which is
//! all of it that is not of the aggregates. That the keys are those of `match` is of the code
//! (`started::keys_told`, [`lemma_keys_first`]), where no two things of `match` may have one name
//! (`started::names_apart`). What stays a premise is of a joined row alone ([`reads_match`]): it
//! fits what the pages ask of its events, the parts of `match` are [`ready`] to be read of them, and
//! those have a value of each field or call that `match` lists itself. Of rows of several inputs
//! `yaral::aboved` proves the first of these from what each input's rows fit. That they have one of
//! each placeholder is proved by `yaral::match_held`, and that the ends of the window are under the
//! columns that the keys read them from by `yaral::own_ends`.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Table, Tuple};
use opentide_semantics::keys::lacks;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Value, key};
use opentide_yaral::reading::Query;
use vstd::prelude::*;

use super::entire::{group_reads, rows_of_members};
use super::expr::{lemma_same_ready, ready};
use super::fits::fits;
use super::fits::grows;
use super::found_groups::{are_aims, are_joined, groups_ask};
use super::grouped::{Aim, bounds, keyed_in, one_kind, rows_fit};
use super::grouping::{adds_bounds, are_keys, are_said, has_bounds, lemma_bounds_worth, names_of};
use super::keyed::{lemma_keyed, names_parts};
use super::lines::Steps;
use super::match_held::{is_valued, lists_names};
use super::meaning::stages::events::{Ctx as Pages, Member, asked_of, joined};
use super::meaning::stages::groups::{
    Span, all_intervals, blocks, hop_edges, hop_origin, hop_step, hops, keeps, match_values, nanos,
    spans, spans_of, tumbling_origin, window_of,
};
use super::meaning::stages::reads::{match_by, once};
use super::meaning::value;
use super::ordinary::ordinary_lines;
use super::page::{keeps_case, lemma_one_worth, terms_worth};
use super::query::WindowKind;
use super::query::{Read, is_read, read_by};
use super::shows::terms_of;
use super::started::{
    is_new, keys_told, lemma_starts, names_apart, names_first, starts_plainly, window_kept,
};
use super::stood::plain_lines;
use super::{Ctx, Lowering};
use crate::form::{Aggregate, Term, Value as _};
use crate::made::nodes::says_aggregate;
use crate::made::says_term;
use crate::told::rows::within;
use crate::told::windowed::ones;
use crate::told::worth;

verus! {

/// What the keys of the events of a window are: the value of each thing of `match`, and the ends
/// of the window.
pub(super) open spec fn key_values(ctx: Pages, span: Option<Span>, m: Member) -> Seq<Value> {
    let by = match_by(ctx.query);
    Seq::new(by.len(), |k: int| value(asked_of(ctx, m), by[k], 0)) + bounds(span)
}

/// Whether a row is that of some joined events in a window of the query.
pub(super) open spec fn is_of(
    ctx: Pages,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
    row: Record,
    span: Option<Span>,
    m: Member,
) -> bool {
    &&& exists|t: Tuple| t.row == row && #[trigger] own(span)(t, m)
    &&& spans(ctx).contains(span)
    &&& joined(ctx, keeps(ctx, span)).contains(m)
}

/// Whether it is that of any.
pub(super) open spec fn is_of_some(
    ctx: Pages,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
) -> spec_fn(Record) -> bool {
    |row: Record| exists|span: Option<Span>, m: Member| #[trigger] is_of(ctx, own, row, span, m)
}

/// The keys of a row: those of the events that it is of. Of a row of none, some values, as many.
pub(super) open spec fn values_of(
    ctx: Pages,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
) -> spec_fn(Record) -> Seq<Value> {
    |row: Record|
        if is_of_some(ctx, own)(row) {
            let (span, m) = choose|span: Option<Span>, m: Member| #[trigger]
                is_of(ctx, own, row, span, m);
            key_values(ctx, span, m)
        } else {
            Seq::new(match_by(ctx.query).len() + 2, |k: int| Value::Missing)
        }
}

/// Whether a row reads what the pages ask of its events, as far as the keys do, but for the window:
/// it fits them (`l` is the lowering that read `match`), and they have one value of each thing of
/// `match`, which is proved of placeholders (`match_held::lemma_valued`).
pub(super) open spec fn reads_match(
    l: Lowering,
    ctx: Pages,
    w: World,
    here: Scope,
    span: Option<Span>,
    m: Member,
) -> bool {
    let by = match_by(ctx.query);
    &&& fits(l, Ctx::Above, asked_of(ctx, m), w, here)
    &&& forall|k: int|
        0 <= k < by.len() ==> ready(l, Ctx::Above, asked_of(ctx, m), #[trigger] by[k], 0)
    &&& lists_names(ctx.query) || is_valued(ctx, span, m)
}

/// The same with the columns of the window, which have its ends (`last` is the lowering that
/// gathers the rows).
pub(super) open spec fn reads_member(
    l: Lowering,
    last: Lowering,
    window: (int, WindowKind, int),
    ctx: Pages,
    w: World,
    here: Scope,
    span: Option<Span>,
    m: Member,
) -> bool {
    &&& reads_match(l, ctx, w, here, span, m)
    &&& is_valued(ctx, span, m)
    &&& span matches Some(sp) ==> has_bounds(last, window.0, window.1, window.2, w, here, sp)
}

/// Whether each joined row reads what `match` lists.
pub(super) open spec fn read_matches(
    l: Lowering,
    ctx: Pages,
    w: World,
    at: Scope,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
) -> bool {
    forall|here: Scope, span: Option<Span>, m: Member|
        within(here, at) && #[trigger] is_of(ctx, own, here.row, span, m) ==> reads_match(
            l,
            ctx,
            w,
            here,
            span,
            m,
        )
}

/// Whether each joined row reads that and the window.
pub(super) open spec fn read_members(
    l: Lowering,
    last: Lowering,
    window: (int, WindowKind, int),
    ctx: Pages,
    w: World,
    at: Scope,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
) -> bool {
    forall|here: Scope, span: Option<Span>, m: Member|
        within(here, at) && #[trigger] is_of(ctx, own, here.row, span, m) ==> reads_member(
            l,
            last,
            window,
            ctx,
            w,
            here,
            span,
            m,
        )
}

/// Whether the keys are worth what `match` lists, read by the lowering that it left.
pub(super) open spec fn keys_first(l: Lowering, query: Query, keys: Seq<(String, Term)>) -> bool {
    terms_worth(l, l, Ctx::Above, terms_of(keys), match_by(query), true)
}

/// The keys that the code makes of `match` are worth what it lists, where no two things in it may
/// have one name and its window is lowered.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_keys_first(before: Lowering, query: Query, after: Lowering, read: Read)
    requires
        is_read(before, query, after, read),
        is_new(before),
        starts_plainly(query),
        plain_lines(query),
        ordinary_lines(query),
        names_apart(query),
        window_kept(query, read.rest),
    ensures
        keys_first(Lowering { rows: false, ..after }, query, read.rest.keys@),
        read.rest.keys@.len() == match_by(query).len(),
        !after.search,
{
    hide(super::query::are_sorted);
    hide(grows);
    hide(super::fits::proved_in);
    hide(super::keyed::keys_covered);
    hide(super::started::are_found);
    hide(super::tied::starts_right);
    hide(fits);
    hide(ready);
    let (first, then) = choose|first: Lowering, then: Lowering| #[trigger]
        read_by(before, first, then, query, after, read);
    lemma_starts(before, first, then, query, after, read);
    let l = Lowering { rows: false, ..after };
    let keys = read.rest.keys@;
    let by = match_by(query);
    assert(names_first(before, query, first, read.names@));
    assert(read.names@.len() == by.len());
    assert(names_parts(read.names@, by));
    assert(keys_told(then, l, read.names@, keys));
    assert(terms_worth(then, l, Ctx::Above, terms_of(keys), by, true));
    assert forall|k: int, q: super::meaning::asked::Asked, w: World, s: Scope|
        #![trigger worth(w, terms_of(keys)[k], s, value(q, by[k], 0))]
        0 <= k < keys.len() && fits(l, Ctx::Above, q, w, s) && ready(l, Ctx::Above, q, by[k], 0)
            && keeps_case(l, w) implies worth(w, terms_of(keys)[k], s, value(q, by[k], 0)) by {
        lemma_same_ready(then, l, Ctx::Above, q, by[k], 0);
    }
}

/// On a row of some events the keys are worth those of the events.
#[verifier::spinoff_prover]
proof fn lemma_member_worth(
    l: Lowering,
    last: Lowering,
    window: (int, WindowKind, int),
    ctx: Pages,
    w: World,
    here: Scope,
    span: Option<Span>,
    m: Member,
    keys: Seq<(String, Term)>,
    by: Seq<(String, Term)>,
)
    requires
        keys_first(l, ctx.query, keys),
        !l.search,
        keys.len() == match_by(ctx.query).len(),
        adds_bounds(last, window.0, window.1, window.2, keys, by),
        window.1 is Tumbling || window.1 is Hop,
        span is Some,
        reads_member(l, last, window, ctx, w, here, span, m),
    ensures
        by.len() == key_values(ctx, span, m).len(),
        forall|k: int|
            0 <= k < by.len() ==> worth(w, (#[trigger] by[k]).1, here, key_values(ctx, span, m)[k]),
{
    hide(fits);
    hide(ready);
    hide(worth);
    let n = keys.len() as int;
    let values = key_values(ctx, span, m);
    lemma_bounds_worth(last, window.0, window.1, window.2, keys, by, w, here, span->0);
    assert forall|k: int| 0 <= k < by.len() implies worth(
        w,
        (#[trigger] by[k]).1,
        here,
        values[k],
    ) by {
        if k < n {
            let part = match_by(ctx.query)[k];
            assert(by.take(n)[k] == by[k]);
            assert(terms_of(keys)[k] == by[k].1);
            assert(ready(l, Ctx::Above, asked_of(ctx, m), part, 0));
            assert(worth(w, terms_of(keys)[k], here, value(asked_of(ctx, m), part, 0)));
        } else {
            assert(by[n + (k - n)] == by[k]);
            assert(values[k] == bounds(span)[k - n]);
        }
    }
}

/// So the keys of the row are theirs, whichever events of the row are asked.
#[verifier::spinoff_prover]
proof fn lemma_values_worth(
    l: Lowering,
    last: Lowering,
    window: (int, WindowKind, int),
    ctx: Pages,
    w: World,
    at: Scope,
    here: Scope,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
    span: Option<Span>,
    m: Member,
    keys: Seq<(String, Term)>,
    by: Seq<(String, Term)>,
)
    requires
        keys_first(l, ctx.query, keys),
        !l.search,
        keys.len() == match_by(ctx.query).len(),
        adds_bounds(last, window.0, window.1, window.2, keys, by),
        are_said(by),
        window.1 is Tumbling || window.1 is Hop,
        window_of(ctx.query) is Some,
        read_members(l, last, window, ctx, w, at, own),
        within(here, at),
        is_of(ctx, own, here.row, span, m),
    ensures
        values_of(ctx, own)(here.row) == key_values(ctx, span, m),
        reads_member(l, last, window, ctx, w, here, span, m),
        forall|k: int|
            0 <= k < by.len() ==> worth(
                w,
                (#[trigger] by[k]).1,
                here,
                values_of(ctx, own)(here.row)[k],
            ),
        by.len() == values_of(ctx, own)(here.row).len(),
{
    hide(reads_member);
    hide(keys_first);
    hide(adds_bounds);
    hide(key_values);
    assert(is_of_some(ctx, own)(here.row));
    let (sp, one) = choose|sp: Option<Span>, one: Member| #[trigger]
        is_of(ctx, own, here.row, sp, one);
    assert(span is Some && sp is Some);
    lemma_member_worth(l, last, window, ctx, w, here, span, m, keys, by);
    lemma_member_worth(l, last, window, ctx, w, here, sp, one, keys, by);
    let (a, b) = (key_values(ctx, span, m), key_values(ctx, sp, one));
    assert forall|k: int| 0 <= k < a.len() implies a[k] == b[k] by {
        let t = by[k].1;
        assert(worth(w, t, here, a[k]) && worth(w, t, here, b[k]));
        let x = choose|x: means::Term| says_term(t.formal(), x);
        lemma_one_worth(w, x, here, a[k], b[k]);
    }
    assert(a =~= b);
}

/// The rows of the members of each window have the keys of their events: what the `group` asks of
/// them but for the aggregates (`found_groups::are_joined`).
#[verifier::spinoff_prover]
pub(super) proof fn lemma_keys_joined(
    l: Lowering,
    last: Lowering,
    window: (int, WindowKind, int),
    ctx: Pages,
    w: World,
    at: Scope,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
    keys: Seq<(String, Term)>,
    by: Seq<(String, Term)>,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    rows: Table,
)
    requires
        keys_first(l, ctx.query, keys),
        !l.search,
        0 < match_by(ctx.query).len() == keys.len(),
        adds_bounds(last, window.0, window.1, window.2, keys, by),
        are_said(by),
        window.1 is Tumbling || window.1 is Hop,
        window_of(ctx.query) is Some,
        names_apart(ctx.query),
        w.env == ctx.base.env,
        read_members(l, last, window, ctx, w, at, own),
        rows_of_members(ctx, own, windows, members, rows),
        forall|a: Option<Span>, b: Option<Span>|
            spans(ctx).contains(a) && spans(ctx).contains(b) ==> #[trigger] one_kind(a, b),
    ensures
        by.len() > 0,
        rows_fit(ctx, windows, members, match_by(ctx.query).len(), rows, values_of(ctx, own)),
        forall|i: int| 0 <= i < rows.len() ==> #[trigger] keyed_in(ctx, windows, members, i),
        forall|i: int| 0 <= i < rows.len() ==> is_of_some(ctx, own)(#[trigger] rows[i].row),
        forall|i: int|
            0 <= i < rows.len() ==> !lacks(ones(values_of(ctx, own)((#[trigger] rows[i]).row))),
        forall|row: Record| (#[trigger] values_of(ctx, own)(row)).len() == by.len(),
        forall|here: Scope, k: int|
            within(here, at) && is_of_some(ctx, own)(here.row) && 0 <= k < by.len()
                ==> #[trigger] worth(w, by[k].1, here, values_of(ctx, own)(here.row)[k]),
{
    hide(keys_first);
    hide(super::entire::has_all_members);
    hide(super::grouped::are_keyed);
    hide(match_values);
    hide(joined);
    hide(keeps);
    hide(spans);
    hide(lacks);
    hide(has_bounds);
    hide(fits);
    hide(ready);
    hide(read_members);
    let values = values_of(ctx, own);
    let parts = match_by(ctx.query);
    assert(by.len() == parts.len() + 2);
    assert forall|i: int| 0 <= i < rows.len() implies is_of(
        ctx,
        own,
        (#[trigger] rows[i]).row,
        windows[i],
        members[i],
    ) && values(rows[i].row) == key_values(ctx, windows[i], members[i]) && match_values(
        ctx,
        members[i],
    ) is Some && !lacks(ones(values(rows[i].row))) by {
        let here = Scope { row: rows[i].row, ..at };
        assert(own(windows[i])(rows[i], members[i]));
        assert(is_of(ctx, own, here.row, windows[i], members[i]));
        lemma_values_worth(
            l,
            last,
            window,
            ctx,
            w,
            at,
            here,
            own,
            windows[i],
            members[i],
            keys,
            by,
        );
    }
    if rows.len() > 0 {
        assert(ctx.base.search == l.search) by {
            let here = Scope { row: rows[0].row, ..at };
            reveal(read_members);
            reveal(fits);
            assert(is_of(ctx, own, here.row, windows[0], members[0]));
            assert(asked_of(ctx, members[0]).search == ctx.base.search);
        }
        assert forall|i: int| 0 <= i < rows.len() implies match_values(
            ctx,
            #[trigger] members[i],
        ) is Some by {
            assert(is_of(ctx, own, rows[i].row, windows[i], members[i]));
        }
        assert forall|i: int| 0 <= i < rows.len() implies {
            let of = values((#[trigger] rows[i]).row);
            &&& of.len() == parts.len() + bounds(windows[i]).len()
            &&& of.skip(parts.len() as int) == bounds(windows[i])
            &&& forall|k: int|
                0 <= k < parts.len() ==> key(#[trigger] of[k]) == key(
                    value(asked_of(ctx, members[i]), parts[k], 0),
                )
        } by {
            let of = values(rows[i].row);
            assert(of == key_values(ctx, windows[i], members[i]));
            assert(of.skip(parts.len() as int) =~= bounds(windows[i]));
        }
        lemma_keyed(l, w, ctx, windows, members, rows, values);
    } else {
        reveal(super::grouped::are_keyed);
    }
    assert forall|row: Record| (#[trigger] values(row)).len() == by.len() by {
        if is_of_some(ctx, own)(row) {
            let (span, m) = choose|span: Option<Span>, m: Member| #[trigger]
                is_of(ctx, own, row, span, m);
            reveal(spans);
            assert(span is Some);
        }
    }
    assert forall|here: Scope, k: int|
        within(here, at) && is_of_some(ctx, own)(here.row) && 0 <= k
            < by.len() implies #[trigger] worth(w, by[k].1, here, values(here.row)[k]) by {
        let (span, m) = choose|span: Option<Span>, m: Member| #[trigger]
            is_of(ctx, own, here.row, span, m);
        lemma_values_worth(l, last, window, ctx, w, at, here, own, span, m, keys, by);
    }
}

/// Whether all windows of the query have the same ends in them, as blocks and hops do.
pub(super) open spec fn windows_alike(ctx: Pages) -> bool {
    forall|a: Option<Span>, b: Option<Span>|
        spans(ctx).contains(a) && spans(ctx).contains(b) ==> #[trigger] one_kind(a, b)
}

/// What is so of each element of some lists is so of each of them one after another.
proof fn lemma_flat_all<T>(of: Seq<Seq<T>>, p: spec_fn(T) -> bool)
    requires
        forall|i: int, k: int| 0 <= i < of.len() && 0 <= k < of[i].len() ==> p(#[trigger] of[i][k]),
    ensures
        forall|k: int| 0 <= k < of.flatten().len() ==> p(#[trigger] of.flatten()[k]),
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.drop_first();
        assert forall|i: int, k: int| 0 <= i < rest.len() && 0 <= k < rest[i].len() implies p(
            #[trigger] rest[i][k],
        ) by {
            assert(rest[i] == of[i + 1]);
            assert(p(of[i + 1][k]));
        }
        lemma_flat_all(rest, p);
        assert(of.flatten() == of.first() + rest.flatten());
        assert forall|k: int| 0 <= k < of.flatten().len() implies p(#[trigger] of.flatten()[k]) by {
            if k < of[0].len() {
                assert(p(of[0][k]));
            } else {
                assert(p(rest.flatten()[k - of[0].len()]));
            }
        }
    }
}

/// And of each of them once.
proof fn lemma_once_all<T>(of: Seq<T>, p: spec_fn(T) -> bool)
    requires
        forall|k: int| 0 <= k < of.len() ==> p(#[trigger] of[k]),
    ensures
        forall|k: int| 0 <= k < once(of).len() ==> p(#[trigger] once(of)[k]),
    decreases of.len(),
{
    if of.len() > 0 {
        let less = of.drop_last();
        assert forall|k: int| 0 <= k < less.len() implies p(#[trigger] less[k]) by {
            assert(less[k] == of[k]);
        }
        lemma_once_all(less, p);
        assert(p(of[of.len() - 1]));
        let before = once(less);
        assert forall|k: int| 0 <= k < once(of).len() implies p(#[trigger] once(of)[k]) by {
            if k < before.len() {
                assert(once(of)[k] == before[k]);
            } else {
                assert(once(of)[k] == of.last());
            }
        }
    }
}

/// Blocks and hops of some seconds all have the same ends in them.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_windows_alike(ctx: Pages)
    requires
        window_of(ctx.query) matches Some(window) && (window.kind is Tumbling || window.kind is Hop)
            && window.seconds is Some,
    ensures
        windows_alike(ctx),
{
    let window = window_of(ctx.query)->0;
    let env = ctx.base.env;
    let size = nanos(window.seconds->0 as int);
    let all = all_intervals(ctx);
    let ends = if window.kind is Tumbling {
        (true, false)
    } else {
        hop_edges(env)
    };
    let p = |s: Span| s.with_start == ends.0 && s.with_end == ends.1;
    let each = if window.kind is Tumbling {
        all.map_values(|at: (int, int)| blocks(at.0, at.1, size, tumbling_origin(env, size)))
    } else {
        all.map_values(
            |at: (int, int)|
                hops(
                    env,
                    at.0,
                    at.1,
                    size,
                    hop_step(env, window.seconds->0 as int),
                    hop_origin(env),
                ),
        )
    };
    lemma_flat_all(each, p);
    lemma_once_all(each.flatten(), p);
    assert(spans_of(ctx, window) == once(each.flatten()));
    assert forall|a: Option<Span>, b: Option<Span>|
        spans(ctx).contains(a) && spans(ctx).contains(b) implies #[trigger] one_kind(a, b) by {
        let i = choose|i: int| 0 <= i < spans(ctx).len() && spans(ctx)[i] == a;
        let k = choose|k: int| 0 <= k < spans(ctx).len() && spans(ctx)[k] == b;
        assert(p(spans_of(ctx, window)[i]) && p(spans_of(ctx, window)[k]));
    }
}

/// Whether the aggregates of the `group` read on the joined rows what the pages read of their
/// members, and what stands above it can be asked of each group: what is left of
/// `entire::group_reads` where the keys are told.
pub(super) open spec fn totals_read(
    steps: Steps,
    last: Lowering,
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    by: Seq<(String, Term)>,
    made: Seq<Aggregate>,
    aims: Seq<Aim>,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
) -> bool {
    forall|windows: Seq<Option<Span>>, members: Seq<Member>, rows: Table| #[trigger]
        rows_of_members(ctx, own, windows, members, rows) ==> (forall|aggs: Seq<means::Aggregate>|
            aggs.len() == made.len() && (forall|k: int|
                0 <= k < made.len() ==> says_aggregate((#[trigger] made[k]).formal(), aggs[k]))
                ==> #[trigger] are_aims(
                last,
                ctx,
                m,
                w,
                at,
                names_of(by),
                aims,
                members,
                rows,
                is_of_some(ctx, own),
                aggs,
            )) && groups_ask(steps, last, ctx, m, w, at, windows, members, names_of(by), aims)
}

/// The `group` reads of the joined rows what the pages read of their events: the keys, by the
/// code and what each row reads, and the aggregates, as is asked.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_group_reads(
    steps: Steps,
    l: Lowering,
    of: Lowering,
    last: Lowering,
    window: (int, WindowKind, int),
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    keys: Seq<(String, Term)>,
    by: Seq<(String, Term)>,
    made: Seq<Aggregate>,
    aims: Seq<Aim>,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
)
    requires
        keys_first(l, ctx.query, keys),
        !l.search,
        0 < match_by(ctx.query).len() == keys.len(),
        are_keys(of, keys, Some(window), by),
        are_said(by),
        window.1 is Tumbling || window.1 is Hop,
        window_of(ctx.query) is Some,
        names_apart(ctx.query),
        w.env == ctx.base.env,
        read_members(l, of, window, ctx, w, at, own),
        windows_alike(ctx),
        totals_read(steps, last, ctx, m, w, at, by, made, aims, own),
    ensures
        group_reads(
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
        ),
{
    hide(keys_first);
    hide(adds_bounds);
    hide(are_said);
    hide(read_members);
    hide(rows_of_members);
    hide(groups_ask);
    hide(are_aims);
    hide(rows_fit);
    hide(names_apart);
    assert forall|windows: Seq<Option<Span>>, members: Seq<Member>, rows: Table| #[trigger]
        rows_of_members(ctx, own, windows, members, rows) implies are_joined(
        last,
        ctx,
        m,
        w,
        at,
        by,
        made,
        aims,
        windows,
        members,
        values_of(ctx, own),
        is_of_some(ctx, own),
        rows,
    ) && groups_ask(steps, last, ctx, m, w, at, windows, members, names_of(by), aims) by {
        lemma_keys_joined(l, of, window, ctx, w, at, own, keys, by, windows, members, rows);
    }
}

} // verus!
