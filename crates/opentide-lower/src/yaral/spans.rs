//! The windows that the lowering gives the rows of a variable are those of `match`.
//!
//! What is proved, of tumbling and of hop windows ([`lemma_own_spans`]): the windows that
//! `super::windows` gives a row with a time are those of `stages::groups::spans_of` that the
//! row's event is in, each once. So for each window of the meaning the rows with its start in
//! `$ws` are the rows of the events that the window keeps (`stages::groups::keeps`), as often
//! and in their order ([`lemma_kept_rows`]), and two rows have one `$ws` only in one window
//! ([`lemma_one_window`]), which is what the join on `$ws` asks.
//!
//! Ghost only.

use opentide_semantics::env::{Env, Table, Tuple};
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::text::fits;
use opentide_semantics::value::{Record, Text, Value, value_at};
use opentide_yaral::reading::{Window, WindowKind};
use vstd::arithmetic::div_mod::{
    lemma_div_is_ordered, lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse,
    lemma_mod_bound, lemma_truncate_middle,
};
use vstd::arithmetic::mul::{lemma_mul_inequality, lemma_mul_is_distributive_add_other_way};
use vstd::prelude::*;

use super::chosen::{
    lemma_ones, lemma_spread_filter, lemma_spread_none, lemma_spread_same, spread,
};
use super::meaning::asked::From;
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{Ctx, rows_of, source_of};
use super::meaning::stages::groups::{
    Span, all_intervals, block, blocks, day, during, hop_edges, hop_origin, hop_step, hops,
    intervals, keeps, meets, nanos, spans_of, step_name, tumbling_origin,
};
use super::meaning::stages::reads::{once, variables};
use super::windows::{block_start, bounded, grid, hop_rows, hop_starts, started};

verus! {

/// Whether a list of some is one of theirs.
pub(super) proof fn lemma_spread_has<A, B>(xs: Seq<A>, f: spec_fn(A) -> Seq<B>, y: B)
    ensures
        spread(xs, f).contains(y) <==> exists|i: int|
            0 <= i < xs.len() && f(#[trigger] xs[i]).contains(y),
    decreases xs.len(),
{
    if xs.len() == 0 {
        lemma_spread_none(xs, f);
    } else {
        let (less, x) = (xs.drop_last(), xs.last());
        lemma_spread_has(less, f, y);
        assert(less.push(x) =~= xs);
        super::chosen::lemma_spread_push(less, x, f);
        let (a, b) = (spread(less, f), f(x));
        if (a + b).contains(y) {
            let n = choose|n: int| 0 <= n < (a + b).len() && (a + b)[n] == y;
            if n < a.len() {
                assert(a[n] == y);
                let i = choose|i: int| 0 <= i < less.len() && f(#[trigger] less[i]).contains(y);
                assert(f(xs[i]).contains(y));
            } else {
                assert(b[n - a.len()] == y);
                assert(f(xs[xs.len() - 1]).contains(y));
            }
        }
        if exists|i: int| 0 <= i < xs.len() && f(#[trigger] xs[i]).contains(y) {
            let i = choose|i: int| 0 <= i < xs.len() && f(#[trigger] xs[i]).contains(y);
            if i < less.len() {
                assert(f(less[i]).contains(y));
                let n = choose|n: int| 0 <= n < a.len() && a[n] == y;
                assert((a + b)[n] == y);
            } else {
                let n = choose|n: int| 0 <= n < b.len() && b[n] == y;
                assert((a + b)[a.len() + n] == y);
            }
        }
    }
}

/// Some things each once are the same things.
pub(super) proof fn lemma_once_has<T>(xs: Seq<T>, x: T)
    ensures
        once(xs).contains(x) <==> xs.contains(x),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let (less, y) = (xs.drop_last(), xs.last());
        lemma_once_has(less, x);
        lemma_once_has(less, y);
        let before = once(less);
        assert(xs.contains(x) <==> less.contains(x) || x == y) by {
            if xs.contains(x) {
                let i = choose|i: int| 0 <= i < xs.len() && xs[i] == x;
                if i < less.len() {
                    assert(less[i] == x);
                }
            }
            if less.contains(x) {
                let i = choose|i: int| 0 <= i < less.len() && less[i] == x;
                assert(xs[i] == x);
            }
            assert(xs[xs.len() - 1] == y);
        }
        assert(before.push(y).contains(x) <==> before.contains(x) || x == y) by {
            let all = before.push(y);
            if all.contains(x) {
                let i = choose|i: int| 0 <= i < all.len() && all[i] == x;
                if i < before.len() {
                    assert(before[i] == x);
                }
            }
            if before.contains(x) {
                let i = choose|i: int| 0 <= i < before.len() && before[i] == x;
                assert(all[i] == x);
            }
            assert(all[before.len() as int] == y);
        }
    }
}

/// How the windows of a `match` with one length lie: which, how long, how far apart they start
/// and where the first does.
pub(super) ghost struct Lie {
    pub hop: bool,
    pub size: int,
    pub step: int,
    pub origin: int,
}

/// Whether the windows of `match` lie so, by what the environment has for what is open. Which
/// ends of a hop window are in it is open too: the lowering takes the start and not the end.
pub(super) open spec fn lies(env: Env, window: Window, l: Lie) -> bool {
    &&& window.seconds matches Some(s) && s > 0 && l.size == nanos(s as int)
    &&& if l.hop {
        &&& window.kind is Hop
        &&& (env.opened)(step_name(window.seconds->0 as int)).value == Value::Duration(l.step)
        &&& (env.opened)("yaral:hop_origin"@).value == Value::Time(l.origin)
        &&& 0 < l.step <= l.size
        &&& hop_edges(env) == (true, false)
    } else {
        &&& window.kind is Tumbling
        &&& grid(env, window.seconds->0 as int, "yaral:tumbling_origin"@) == Value::Time(l.origin)
    }
}

/// The starts of the windows that the lowering gives a time.
pub(super) open spec fn own_starts(l: Lie, t: int) -> Seq<int> {
    if l.hop {
        hop_starts(t, l.size, l.step, l.origin)
    } else {
        seq![block_start(t, l.size, l.origin)]
    }
}

/// The window that starts at a time.
pub(super) open spec fn span_at(l: Lie, start: int) -> Span {
    Span { start, end: start + l.size, with_start: true, with_end: false }
}

/// The start of a window of the grid.
spec fn grid_point(l: Lie, q: int) -> int {
    l.origin + q * if l.hop {
        l.step
    } else {
        l.size
    }
}

/// A size divides a day in nanoseconds where it does in seconds.
proof fn lemma_day(s: int)
    requires
        0 < s,
    ensures
        day() % nanos(s) == 0 <==> 86_400int % s == 0,
{
    let n = 1_000_000_000int;
    assert(day() % nanos(s) == n * (86_400int % s)) by {
        lemma_truncate_middle(86_400, n, s);
        assert(day() == n * 86_400);
        assert(nanos(s) == n * s);
    }
}

/// The number of a step that is at or below a time.
proof fn lemma_steps(x: int, d: int, q: int)
    requires
        0 < d,
    ensures
        q * d <= x <==> q <= x / d,
{
    lemma_fundamental_div_mod(x, d);
    lemma_mod_bound(x, d);
    let k = x / d;
    assert(d * k == k * d) by (nonlinear_arith);
    if q <= k {
        lemma_mul_inequality(q, k, d);
    } else {
        lemma_mul_inequality(k + 1, q, d);
        assert((k + 1) * d == k * d + d) by (nonlinear_arith);
    }
}

/// A window of the meaning is on the grid, as long as each is.
proof fn lemma_on_grid(ctx: Ctx, window: Window, l: Lie, s: Span)
    requires
        lies(ctx.base.env, window, l),
        spans_of(ctx, window).contains(s),
    ensures
        s == span_at(l, s.start),
        exists|q: int| s.start == #[trigger] grid_point(l, q),
{
    let env = ctx.base.env;
    let all = all_intervals(ctx);
    let seconds = window.seconds->0 as int;
    let size = l.size;
    if l.hop {
        let f = |at: (int, int)|
            hops(env, at.0, at.1, size, hop_step(env, window.seconds->0 as int), hop_origin(env));
        lemma_once_has(all.map_values(f).flatten(), s);
        assert(spread(all, f).contains(s));
        lemma_spread_has(all, f, s);
        let i = choose|i: int| 0 <= i < all.len() && f(#[trigger] all[i]).contains(s);
        let of = f(all[i]);
        let k = choose|k: int| 0 <= k < of.len() && of[k] == s;
        let q = (all[i].0 - size - l.origin) / l.step + k;
        assert(s.start == grid_point(l, q));
    } else {
        lemma_day(seconds);
        let f = |at: (int, int)| blocks(at.0, at.1, size, tumbling_origin(env, size));
        lemma_once_has(all.map_values(f).flatten(), s);
        assert(spread(all, f).contains(s));
        lemma_spread_has(all, f, s);
        let i = choose|i: int| 0 <= i < all.len() && f(#[trigger] all[i]).contains(s);
        let of = f(all[i]);
        let k = choose|k: int| 0 <= k < of.len() && of[k] == s;
        let first = (all[i].0 - l.origin) / size;
        assert(first * size + k * size == (first + k) * size) by (nonlinear_arith);
        assert(s.start == grid_point(l, first + k));
    }
}

/// So a window of the meaning is told by its start.
pub(super) proof fn lemma_span_at(ctx: Ctx, window: Window, l: Lie, s: Span)
    requires
        lies(ctx.base.env, window, l),
        spans_of(ctx, window).contains(s),
    ensures
        s == span_at(l, s.start),
{
    lemma_on_grid(ctx, window, l, s);
}

/// The windows that the lowering gives a time are those of the grid that hold it, each once.
proof fn lemma_own_starts(l: Lie, t: int, start: int)
    requires
        0 < l.size,
        l.hop ==> 0 < l.step,
    ensures
        own_starts(l, t).no_duplicates(),
        own_starts(l, t).contains(start) <==> meets(span_at(l, start), t, t) && exists|q: int|
            start == #[trigger] grid_point(l, q),
{
    let own = own_starts(l, t);
    let d = if l.hop {
        l.step
    } else {
        l.size
    };
    let x = t - l.origin;
    if l.hop {
        let low = (x - l.size) / d + 1;
        assert(t - l.size - l.origin == x - l.size);
        assert forall|i: int, j: int|
            0 <= i < own.len() && 0 <= j < own.len() && i != j implies own[i] != own[j] by {
            assert((low + i) * d != (low + j) * d) by (nonlinear_arith)
                requires
                    i != j,
                    0 < d,
            ;
        }
        if own.contains(start) {
            let k = choose|k: int| 0 <= k < own.len() && own[k] == start;
            let q = low + k;
            assert(start == grid_point(l, q));
            lemma_steps(x, d, q);
            lemma_steps(x - l.size, d, q);
        }
        if meets(span_at(l, start), t, t) && exists|q: int| start == #[trigger] grid_point(l, q) {
            let q = choose|q: int| start == #[trigger] grid_point(l, q);
            lemma_steps(x, d, q);
            lemma_steps(x - l.size, d, q);
            assert(own[q - low] == start);
        }
    } else {
        let q = x / d;
        lemma_steps(x, d, q);
        lemma_steps(x, d, q + 1);
        assert((q + 1) * d == q * d + d) by (nonlinear_arith);
        assert(own[0] == grid_point(l, q));
        if meets(span_at(l, start), t, t) && exists|q: int| start == #[trigger] grid_point(l, q) {
            let r = choose|r: int| start == #[trigger] grid_point(l, r);
            lemma_steps(x, d, r);
            lemma_steps(x, d, r + 1);
            assert((r + 1) * d == r * d + d) by (nonlinear_arith);
            assert(r == q);
        }
    }
}

/// The windows that the lowering gives an event's time are those of `match` that the event is
/// in, each once, where the event is one of the query's.
pub(super) proof fn lemma_own_spans(ctx: Ctx, window: Window, l: Lie, t: int, s: Span)
    requires
        lies(ctx.base.env, window, l),
        all_intervals(ctx).contains((t, t)),
    ensures
        own_starts(l, t).no_duplicates(),
        spans_of(ctx, window).contains(s) && meets(s, t, t) <==> own_starts(l, t).contains(s.start)
            && s == span_at(l, s.start),
{
    let env = ctx.base.env;
    let all = all_intervals(ctx);
    let size = l.size;
    lemma_own_starts(l, t, s.start);
    if spans_of(ctx, window).contains(s) {
        lemma_on_grid(ctx, window, l, s);
    }
    if own_starts(l, t).contains(s.start) && s == span_at(l, s.start) {
        let i = choose|i: int| 0 <= i < all.len() && all[i] == (t, t);
        let k = choose|k: int| 0 <= k < own_starts(l, t).len() && own_starts(l, t)[k] == s.start;
        if l.hop {
            let f = |at: (int, int)|
                hops(
                    env,
                    at.0,
                    at.1,
                    size,
                    hop_step(env, window.seconds->0 as int),
                    hop_origin(env),
                );
            let of = f(all[i]);
            lemma_div_is_ordered(t - size - l.origin, t - l.origin, l.step);
            assert(of[k + 1] == s);
            lemma_spread_has(all, f, s);
            lemma_once_has(all.map_values(f).flatten(), s);
        } else {
            lemma_day(window.seconds->0 as int);
            let f = |at: (int, int)| blocks(at.0, at.1, size, tumbling_origin(env, size));
            let of = f(all[i]);
            assert(0int / size == 0) by (nonlinear_arith)
                requires
                    0 < size,
            ;
            let first = block(t, size, tumbling_origin(env, size)).start;
            assert(all[i].0 == t && all[i].1 == t);
            assert(0int * size == 0) by (nonlinear_arith);
            assert(of.len() == 1);
            assert(of[0].start == first && of[0].end == first + size);
            assert(own_starts(l, t)[0] == first);
            assert(of[0] == s);
            lemma_spread_has(all, f, s);
            lemma_once_has(all.map_values(f).flatten(), s);
        }
    }
}

/// The rows that the lowering makes of one with a time.
pub(super) open spec fn window_rows(l: Lie, times: spec_fn(Record) -> int) -> spec_fn(Tuple) -> Seq<
    Tuple,
> {
    |t: Tuple| own_starts(l, times(t.row)).map_values(|start: int| stamped(l, t, start))
}

/// A row with its window's columns.
pub(super) open spec fn stamped(l: Lie, t: Tuple, start: int) -> Tuple {
    if l.hop {
        bounded(t, start, l.size)
    } else {
        started(t, start)
    }
}

/// The rows of a tumbling window, each with its block, written as those of a hop are.
pub(super) proof fn lemma_blocks_spread(l: Lie, rows: Table, times: spec_fn(Record) -> int)
    requires
        !l.hop,
    ensures
        rows.map_values(|t: Tuple| started(t, block_start(times(t.row), l.size, l.origin)))
            == spread(rows, window_rows(l, times)),
{
    let m = |t: Tuple| started(t, block_start(times(t.row), l.size, l.origin));
    let one = |t: Tuple| seq![m(t)];
    lemma_ones(rows, m);
    assert forall|i: int| 0 <= i < rows.len() implies one(#[trigger] rows[i]) == window_rows(
        l,
        times,
    )(rows[i]) by {
        assert(one(rows[i]) =~= window_rows(l, times)(rows[i]));
    }
    lemma_spread_same(rows, one, window_rows(l, times));
}

/// And those of a hop window.
pub(super) proof fn lemma_hops_spread(l: Lie, rows: Table, times: spec_fn(Record) -> int)
    requires
        l.hop,
    ensures
        spread(rows, hop_rows(times, l.size, l.step, l.origin)) == spread(
            rows,
            window_rows(l, times),
        ),
{
    let f = hop_rows(times, l.size, l.step, l.origin);
    assert forall|i: int| 0 <= i < rows.len() implies f(#[trigger] rows[i]) == window_rows(
        l,
        times,
    )(rows[i]) by {
        assert(f(rows[i]) =~= window_rows(l, times)(rows[i]));
    }
    lemma_spread_same(rows, f, window_rows(l, times));
}

/// Whether a row is in the window that starts at a time.
pub(super) open spec fn starts_at(start: int) -> spec_fn(Tuple) -> bool {
    |t: Tuple| value_at(t.row, "$ws"@) == Value::Time(start)
}

/// The start in a row's column is the one it was given.
proof fn lemma_stamp(l: Lie, t: Tuple, start: int, other: int)
    ensures
        starts_at(other)(stamped(l, t, start)) <==> start == other,
{
    reveal_strlit("$ws");
    reveal_strlit("$we");
    assert("$ws"@[2] != "$we"@[2]);
    let first = opentide_semantics::value::with(t.row, "$ws"@, Value::Time(start));
    lemma_with(t.row, "$ws"@, Value::Time(start), "$ws"@);
    lemma_with(first, "$we"@, Value::Time(start + l.size), "$ws"@);
}

/// A row with its window's columns has the start, and every other column as it was.
pub(super) proof fn lemma_stamped(l: Lie, t: Tuple, start: int)
    ensures
        stamped(l, t, start).behind == t.behind,
        value_at(stamped(l, t, start).row, "$ws"@) == Value::Time(start),
        forall|name: Text|
            name != "$ws"@ && name != "$we"@ ==> #[trigger] value_at(stamped(l, t, start).row, name)
                == value_at(t.row, name),
{
    lemma_stamp(l, t, start, start);
    let first = opentide_semantics::value::with(t.row, "$ws"@, Value::Time(start));
    assert forall|name: Text| name != "$ws"@ && name != "$we"@ implies #[trigger] value_at(
        stamped(l, t, start).row,
        name,
    ) == value_at(t.row, name) by {
        lemma_with(t.row, "$ws"@, Value::Time(start), name);
        lemma_with(first, "$we"@, Value::Time(start + l.size), name);
    }
}

/// Of things that are there once, at most one passes for one.
proof fn lemma_only(of: Seq<int>, x: int, l: Lie, t: Tuple)
    requires
        of.no_duplicates(),
    ensures
        of.map_values(|start: int| stamped(l, t, start)).filter(starts_at(x)) == if of.contains(x) {
            seq![stamped(l, t, x)]
        } else {
            Seq::empty()
        },
    decreases of.len(),
{
    let m = |start: int| stamped(l, t, start);
    reveal(Seq::filter);
    if of.len() > 0 {
        let (less, last) = (of.drop_last(), of.last());
        assert(less.no_duplicates());
        lemma_only(less, x, l, t);
        assert(of.map_values(m).drop_last() =~= less.map_values(m));
        lemma_stamp(l, t, last, x);
        assert(of[of.len() - 1] == last);
        if less.contains(x) {
            let i = choose|i: int| 0 <= i < less.len() && less[i] == x;
            assert(of[i] == x);
        } else if of.contains(x) {
            let i = choose|i: int| 0 <= i < of.len() && of[i] == x;
            if i < less.len() {
                assert(less[i] == x);
            }
            assert(Seq::<Tuple>::empty().push(stamped(l, t, x)) =~= seq![stamped(l, t, x)]);
        }
    }
}

/// The rows with the start of a window of `match` are those whose time is in it, with its
/// columns, as often and in their order.
pub(super) proof fn lemma_kept_rows(
    ctx: Ctx,
    window: Window,
    l: Lie,
    s: Span,
    rows: Table,
    times: spec_fn(Record) -> int,
)
    requires
        lies(ctx.base.env, window, l),
        spans_of(ctx, window).contains(s),
        forall|i: int|
            0 <= i < rows.len() ==> all_intervals(ctx).contains(
                (times((#[trigger] rows[i]).row), times(rows[i].row)),
            ),
    ensures
        spread(rows, window_rows(l, times)).filter(starts_at(s.start)) == rows.filter(
            |t: Tuple| meets(s, times(t.row), times(t.row)),
        ).map_values(|t: Tuple| stamped(l, t, s.start)),
    decreases rows.len(),
{
    let f = window_rows(l, times);
    let g = starts_at(s.start);
    let keep = |t: Tuple| meets(s, times(t.row), times(t.row));
    let m = |t: Tuple| stamped(l, t, s.start);
    reveal(Seq::filter);
    if rows.len() == 0 {
        lemma_spread_none(rows, f);
        assert(rows.filter(keep).map_values(m) =~= Seq::empty());
    } else {
        let (less, t) = (rows.drop_last(), rows.last());
        assert forall|i: int| 0 <= i < less.len() implies all_intervals(ctx).contains(
            (times((#[trigger] less[i]).row), times(less[i].row)),
        ) by {
            assert(less[i] == rows[i]);
        }
        lemma_kept_rows(ctx, window, l, s, less, times);
        assert(less.push(t) =~= rows);
        super::chosen::lemma_spread_push(less, t, f);
        let (a, b) = (spread(less, f), f(t));
        Seq::filter_distributes_over_add(a, b, g);
        let when = times(t.row);
        assert(rows[rows.len() - 1] == t);
        lemma_own_spans(ctx, window, l, when, s);
        lemma_on_grid(ctx, window, l, s);
        lemma_only(own_starts(l, when), s.start, l, t);
        assert(rows.filter(keep).map_values(m) =~= less.filter(keep).map_values(m) + b.filter(g));
    }
}

/// Every row is in a window of `match`.
pub(super) proof fn lemma_has_window(
    ctx: Ctx,
    window: Window,
    l: Lie,
    rows: Table,
    times: spec_fn(Record) -> int,
    row: Tuple,
)
    requires
        lies(ctx.base.env, window, l),
        spread(rows, window_rows(l, times)).contains(row),
        forall|i: int|
            0 <= i < rows.len() ==> all_intervals(ctx).contains(
                (times((#[trigger] rows[i]).row), times(rows[i].row)),
            ),
    ensures
        exists|s: Span| #[trigger] spans_of(ctx, window).contains(s) && starts_at(s.start)(row),
{
    let f = window_rows(l, times);
    lemma_spread_has(rows, f, row);
    let i = choose|i: int| 0 <= i < rows.len() && f(#[trigger] rows[i]).contains(row);
    let when = times(rows[i].row);
    let own = own_starts(l, when);
    let given = f(rows[i]);
    let k = choose|k: int| 0 <= k < given.len() && given[k] == row;
    let s = span_at(l, own[k]);
    assert(own.contains(own[k]));
    lemma_own_spans(ctx, window, l, when, s);
    lemma_stamp(l, rows[i], own[k], own[k]);
}

/// Two rows have the same start only in one window of `match`.
pub(super) proof fn lemma_one_window(ctx: Ctx, window: Window, l: Lie, a: Span, b: Span)
    requires
        lies(ctx.base.env, window, l),
        spans_of(ctx, window).contains(a),
        spans_of(ctx, window).contains(b),
    ensures
        a.start == b.start <==> a == b,
{
    lemma_on_grid(ctx, window, l, a);
    lemma_on_grid(ctx, window, l, b);
}

/// The time of an event of the query is one of those that its windows are made of.
pub(super) proof fn lemma_event_time(ctx: Ctx, var: Text, n: int, t: int)
    requires
        variables(ctx.query).contains(var),
        source_of(ctx, var) is Events,
        0 <= n < rows_of(ctx, var).len(),
        rows_of(ctx, var)[n].time == Some(t),
    ensures
        all_intervals(ctx).contains((t, t)),
        forall|s: Span| #[trigger]
            keeps(ctx, Some(s))(var, rows_of(ctx, var)[n]) <==> meets(s, t, t),
{
    let rows = rows_of(ctx, var);
    let vars = variables(ctx.query);
    let f = |v: Text| intervals(ctx, v, rows_of(ctx, v));
    lemma_intervals_has(ctx, var, rows, n, t);
    let i = choose|i: int| 0 <= i < vars.len() && vars[i] == var;
    assert(f(vars[i]).contains((t, t)));
    lemma_spread_has(vars, f, (t, t));
}

/// The time of a row is among those of the rows.
proof fn lemma_intervals_has(ctx: Ctx, var: Text, rows: Seq<Source>, n: int, t: int)
    requires
        source_of(ctx, var) is Events,
        0 <= n < rows.len(),
        rows[n].time == Some(t),
    ensures
        intervals(ctx, var, rows).contains((t, t)),
    decreases rows.len(),
{
    let less = rows.drop_last();
    let before = intervals(ctx, var, less);
    let all = intervals(ctx, var, rows);
    if n < less.len() {
        lemma_intervals_has(ctx, var, less, n, t);
        let i = choose|i: int| 0 <= i < before.len() && before[i] == (t, t);
        assert(all[i] == (t, t));
    } else {
        assert(during(ctx, var, rows.last()) == Some((t, t)));
        assert(all[before.len() as int] == (t, t));
    }
}

} // verus!
