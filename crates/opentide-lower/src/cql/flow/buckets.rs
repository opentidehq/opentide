//! What the key of `bucket()` is, and which spans its `fill` adds. A plan cuts the event's time, in nanoseconds, into spans
//! with `bin` and writes the start of the span in milliseconds. The meaning
//! (`stages::aggregates::start_of`) cuts the time in milliseconds. Both name one instant
//! (functions-bucket: `_bucket` is "the corresponding bucket's start time in
//! milliseconds").
//!
//! The empty spans of the meaning (`stages::aggregates::asked_span`) are the points of the
//! plan's `fill`, which runs from the start of the window's first span to the window's end.
//!
//! Of the `fill` node itself, with no field: every point has a row, one of the table or the
//! one the node adds.
//!
//! Only ghost code: a normal build has none of it. No step of `bucket()` is proved yet. What
//! the `group` of the spans says, what the row the `fill` adds holds against `per_group` of
//! no event, and the two nodes behind it remain.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope, Stop, Table, Tuple, each_row};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Sets, as_keys, different_keys, measured, set};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{fill, point, points};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{bin, cast, down, int_value, time};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, key, one, over, value_at, with};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Kind, OnEmpty};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::stages::Asked;
#[cfg(verus_keep_ghost)]
use super::super::stages::aggregates::{asked_span, until};

verus! {

/// The start of a span of `width` milliseconds, from nanoseconds: cut in nanoseconds and
/// then made milliseconds, it is what cutting in milliseconds gives.
pub proof fn lemma_span_start(x: int, origin: int, width: int)
    requires
        width > 0,
    ensures
        ({
            let (o, w, ms) = (origin * 1_000_000, width * 1_000_000, x / 1_000_000);
            (o + (x - o) / w * w) / 1_000_000 == ms - (ms - origin) % width
        }),
{
    let (o, w, unit) = (origin * 1_000_000, width * 1_000_000, 1_000_000int);
    let ms = x / unit;
    let spans = (x - o) / w;
    assert(spans == (ms - origin) / width) by {
        let r = x % unit;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, unit);
        let (k, s) = ((ms - origin) / width, (ms - origin) % width);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(ms - origin, width);
        assert(0 <= unit * s + r < w) by (nonlinear_arith)
            requires
                0 <= s < width,
                0 <= r < unit,
                unit == 1_000_000,
                w == width * 1_000_000,
        ;
        assert(x - o == k * w + (unit * s + r)) by (nonlinear_arith)
            requires
                x == unit * ms + r,
                ms - origin == width * k + s,
                o == origin * 1_000_000,
                w == width * 1_000_000,
                unit == 1_000_000,
        ;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x - o, w, k, unit * s + r);
    }
    assert((o + spans * w) / unit == origin + spans * width) by {
        assert(o + spans * w == (origin + spans * width) * unit) by (nonlinear_arith)
            requires
                o == origin * 1_000_000,
                w == width * 1_000_000,
                unit == 1_000_000,
        ;
        vstd::arithmetic::div_mod::lemma_div_multiples_vanish(origin + spans * width, unit);
        vstd::arithmetic::mul::lemma_mul_is_commutative(origin + spans * width, unit);
    }
    assert(origin + spans * width == ms - (ms - origin) % width) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(ms - origin, width);
        vstd::arithmetic::mul::lemma_mul_is_commutative(spans, width);
    }
}

/// The key a plan writes for a time: the start of its span, in milliseconds.
pub proof fn lemma_bucket_key(x: int, origin: int, width: int)
    requires
        width > 0,
    ensures
        ({
            let (o, w) = (origin * 1_000_000, width * 1_000_000);
            let start = bin(Value::Time(x), Value::Duration(w), Value::Time(o));
            let ms = x / 1_000_000;
            start is Time ==> cast(start, Kind::Int, Some(1_000_000int), Fraction::Floor)
                == int_value(ms - (ms - origin) % width)
        }),
{
    let (o, w) = (origin * 1_000_000, width * 1_000_000);
    let y = o + down(x - o, w) * w;
    assert(w > 0) by (nonlinear_arith)
        requires
            width > 0,
            w == width * 1_000_000,
    ;
    assert(down(x - o, w) == (x - o) / w);
    assert(bin(Value::Time(x), Value::Duration(w), Value::Time(o)) == time(y));
    lemma_span_start(x, origin, width);
}

/// The points of a `fill` over times: `f + k·w` for each `k` that keeps it below `t`.
pub proof fn lemma_points_of_times(f: int, t: int, w: int, k: int)
    requires
        w > 0,
        0 <= k,
    ensures
        ({
            let all = points(Value::Time(f), Value::Time(t), Value::Duration(w));
            &&& (k < all.len() <==> f + k * w < t)
            &&& (k < all.len() ==> all[k] == time(f + k * w))
        }),
{
    let (from, to, step) = (Value::Time(f), Value::Time(t), Value::Duration(w));
    let all = points(from, to, step);
    assert(measured(from, to, step) == Some((t - f, 1int)));
    if t - f <= 0 {
        assert(all.len() == 0);
        assert(f + k * w >= t) by (nonlinear_arith)
            requires
                k >= 0,
                w > 0,
                t <= f,
        ;
    } else {
        let n = t - f;
        let len = -((-n) / w);
        assert(down(-(n * 1), 1int * w) == (-n) / w);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(-n, w);
        let r = (-n) % w;
        assert(-n == w * (-len) + r);
        assert(len >= 0) by (nonlinear_arith)
            requires
                -n == w * (-len) + r,
                0 <= r < w,
                n > 0,
                w > 0,
        ;
        assert(all.len() == len);
        assert(k < len <==> f + k * w < t) by (nonlinear_arith)
            requires
                -n == w * (-len) + r,
                0 <= r < w,
                n == t - f,
                w > 0,
        ;
        if k < all.len() {
            assert(all[k] == point(from, step, k));
        }
    }
}

/// A span of the window is one whose start is at or behind that of the window's first
/// span and below the window's end.
proof fn lemma_span_of_window(q: Asked, j: int, origin: int, width: int, from: int)
    requires
        q.start == Some(from),
        width > 0,
    ensures
        ({
            let (o, w, s) = (origin * 1_000_000, width * 1_000_000, origin + j * width);
            let first = (from - o) / w;
            asked_span(q, s, origin, width) <==> first <= j && o + j * w < until(q)
        }),
{
    let (o, w, s) = (origin * 1_000_000, width * 1_000_000, origin + j * width);
    let (first, r) = ((from - o) / w, (from - o) % w);
    assert(w > 0) by (nonlinear_arith)
        requires
            width > 0,
            w == width * 1_000_000,
    ;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(from - o, w);
    assert((s - origin) % width == 0) by {
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(j, width);
    }
    assert(s * 1_000_000 == o + j * w) by (nonlinear_arith)
        requires
            s == origin + j * width,
            o == origin * 1_000_000,
            w == width * 1_000_000,
    ;
    assert((s + width) * 1_000_000 == o + j * w + w) by (nonlinear_arith)
        requires
            s == origin + j * width,
            o == origin * 1_000_000,
            w == width * 1_000_000,
    ;
    assert(o + j * w + w > from <==> first <= j) by (nonlinear_arith)
        requires
            from - o == w * first + r,
            0 <= r < w,
    ;
}

/// The spans the meaning asks a run with a window to give are the points of the `fill`:
/// from `bin` of the window's start, by the width, below the window's end.
pub proof fn lemma_asked_spans_are_points(q: Asked, j: int, origin: int, width: int, from: int)
    requires
        q.start == Some(from),
        width > 0,
    ensures
        ({
            let (o, w, s) = (origin * 1_000_000, width * 1_000_000, origin + j * width);
            let first = (from - o) / w;
            let all = points(Value::Time(o + first * w), Value::Time(until(q)), Value::Duration(w));
            asked_span(q, s, origin, width) <==> 0 <= j - first < all.len()
        }),
{
    let (o, w) = (origin * 1_000_000, width * 1_000_000);
    let first = (from - o) / w;
    let f = o + first * w;
    assert(w > 0) by (nonlinear_arith)
        requires
            width > 0,
            w == width * 1_000_000,
    ;
    lemma_span_of_window(q, j, origin, width, from);
    if first <= j {
        let k = j - first;
        lemma_points_of_times(f, until(q), w, k);
        assert(f + k * w == o + j * w) by (nonlinear_arith)
            requires
                f == o + first * w,
                k == j - first,
        ;
    }
}

/// What one of the parts gives is among what they give together.
proof fn lemma_each_row_has<T>(n: nat, f: spec_fn(int) -> Fate<Seq<T>>, i: int, j: int)
    requires
        each_row(n, f) is Ok,
        0 <= i < n,
        f(i) is Ok,
        0 <= j < f(i)->Ok_0.len(),
    ensures
        each_row(n, f)->Ok_0.contains(f(i)->Ok_0[j]),
    decreases n,
{
    let done = each_row((n - 1) as nat, f)->Ok_0;
    let out = each_row(n, f)->Ok_0;
    if i == n - 1 {
        assert(out == done + f(i)->Ok_0);
        assert(out[done.len() + j] == f(i)->Ok_0[j]);
    } else {
        lemma_each_row_has((n - 1) as nat, f, i, j);
        let at = choose|at: int| 0 <= at < done.len() && done[at] == f(i)->Ok_0[j];
        assert(out[at] == done[at]);
    }
}

/// Where the parts together give something, none of them failed the run.
proof fn lemma_each_row_parts<T>(n: nat, f: spec_fn(int) -> Fate<Seq<T>>, i: int)
    requires
        each_row(n, f) is Ok,
        0 <= i < n,
    ensures
        f(i) is Ok || f(i) == Err::<Seq<T>, Stop>(Stop::Row),
    decreases n,
{
    if i < n - 1 {
        lemma_each_row_parts((n - 1) as nat, f, i);
    }
}

/// A part that drops a row is left out: the parts together never give that.
proof fn lemma_each_row_keeps<T>(n: nat, f: spec_fn(int) -> Fate<Seq<T>>)
    ensures
        each_row(n, f) != Err::<Seq<T>, Stop>(Stop::Row),
    decreases n,
{
    if n > 0 {
        lemma_each_row_keeps((n - 1) as nat, f);
    }
}

/// Of rows with no key there is one combination, the empty one.
proof fn lemma_no_keys(all: Seq<Seq<Value>>)
    requires
        all.len() > 0,
        forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i]).len() == 0,
    ensures
        different_keys(all).len() > 0,
        different_keys(all)[0].len() == 0,
    decreases all.len(),
{
    let before = different_keys(all.drop_last());
    assert(all.last() == all[all.len() - 1]);
    if all.len() > 1 {
        assert forall|i: int| 0 <= i < all.drop_last().len() implies (
        #[trigger] all.drop_last()[i]).len() == 0 by {
            assert(all.drop_last()[i] == all[i]);
        }
        lemma_no_keys(all.drop_last());
    } else {
        assert(all.drop_last().len() == 0);
        assert(before.len() == 0);
    }
}

/// With no field, every point of a `fill` has a row of what it gives: a row of the table
/// that is there at that point, or the row it adds, where its values can be set.
pub proof fn lemma_fill_covers(
    table: Table,
    axis: Text,
    from: Value,
    to: Value,
    step: Value,
    sets: Sets,
    on_empty: Option<OnEmpty>,
    at: Scope,
    k: int,
)
    requires
        fill(table, Seq::empty(), axis, from, to, step, sets, on_empty, at) is Ok,
        table.len() > 0 || on_empty == Some(OnEmpty::Row),
        0 <= k < points(one(from), one(to), one(step)).len(),
    ensures
        ({
            let out = fill(table, Seq::empty(), axis, from, to, step, sets, on_empty, at)->Ok_0;
            let g = points(one(from), one(to), one(step))[k];
            let row = with(over(Seq::empty(), Seq::empty()), axis, g);
            let added = set(row, sets, at.part(0).on(k as nat, row));
            ||| exists|i: int|
                0 <= i < table.len() && key(value_at((#[trigger] table[i]).row, axis)) == key(g)
                    && out.contains(table[i])
            ||| (added matches Ok(made) ==> out.contains(
                Tuple { row: made, behind: Set::empty() },
            ))
        }),
{
    reveal(fill);
    let names = Seq::<Text>::empty();
    let combination = |t: Tuple| names.map_values(|n: Text| value_at(t.row, n));
    let all = if table.len() == 0 && names.len() == 0 && on_empty == Some(OnEmpty::Row) {
        seq![Seq::<Value>::empty()]
    } else {
        different_keys(table.map_values(combination))
    };
    if table.len() > 0 {
        lemma_no_keys(table.map_values(combination));
    }
    assert(all.len() > 0 && all[0] =~= Seq::<Value>::empty());
    let grid = points(one(from), one(to), one(step));
    let row_of = |c: int, k: int|
        with(
            over(Seq::empty(), Seq::new(names.len(), |n: int| (names[n], all[c][n]))),
            axis,
            grid[k],
        );
    let there = |c: int, k: int|
        exists|i: int|
            0 <= i < table.len() && as_keys(combination(#[trigger] table[i])) == as_keys(all[c])
                && key(value_at(table[i].row, axis)) == key(grid[k]);
    let one_point = |c: int|
        |k: int|
            if there(c, k) {
                Ok(Seq::empty())
            } else {
                match set(row_of(c, k), sets, at.part(c as nat).on(k as nat, row_of(c, k))) {
                    Err(stop) => Err(stop),
                    Ok(row) => Ok(seq![Tuple { row, behind: Set::empty() }]),
                }
            };
    let per = |c: int| each_row(grid.len(), one_point(c));
    let added = each_row(all.len(), per);
    let out = fill(table, names, axis, from, to, step, sets, on_empty, at)->Ok_0;
    assert(added is Ok && out == table + added->Ok_0) by {
        assert(fill(table, names, axis, from, to, step, sets, on_empty, at) =~= match added {
            Err(stop) => Err(stop),
            Ok(added) => Ok(table + added),
        });
    }
    let g = grid[k];
    let row = with(over(Seq::empty(), Seq::empty()), axis, g);
    assert(Seq::new(names.len(), |n: int| (names[n], all[0][n])) =~= Seq::<(Text, Value)>::empty());
    assert(row_of(0, k) == row);
    if there(0, k) {
        let i = choose|i: int|
            0 <= i < table.len() && as_keys(combination(#[trigger] table[i])) == as_keys(all[0])
                && key(value_at(table[i].row, axis)) == key(grid[k]);
        assert(out[i] == table[i]);
    } else if set(row, sets, at.part(0).on(k as nat, row)) matches Ok(made) {
        let new = Tuple { row: made, behind: Set::empty() };
        assert(one_point(0)(k) == Ok::<Seq<Tuple>, Stop>(seq![new]));
        lemma_each_row_parts(all.len(), per, 0);
        lemma_each_row_keeps(grid.len(), one_point(0));
        assert(per(0) is Ok);
        lemma_each_row_has(grid.len(), one_point(0), k, 0);
        let mine = per(0)->Ok_0;
        let j = choose|j: int| 0 <= j < mine.len() && mine[j] == new;
        lemma_each_row_has(all.len(), per, 0, j);
        let more = added->Ok_0;
        let i = choose|i: int| 0 <= i < more.len() && more[i] == new;
        assert(out[table.len() + i] == new);
    }
}

} // verus!
