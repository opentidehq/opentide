//! What the key of `bucket()` is, and which spans its `fill` adds. A plan cuts the event's time, in nanoseconds, into spans
//! with `bin` and writes the start of the span in milliseconds. The meaning
//! (`stages::aggregates::start_of`) cuts the time in milliseconds. Both name one instant
//! (functions-bucket: `_bucket` is "the corresponding bucket's start time in
//! milliseconds").
//!
//! The empty spans of the meaning (`stages::aggregates::asked_span`) are the points of the
//! plan's `fill`, which runs from the start of the window's first span to the window's end.
//!
//! Only ghost code: a normal build has none of it. No step of `bucket()` is proved yet: of
//! the plan's nodes, what the `fill` adds and what the `group` of the spans says remain.
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::measured;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{point, points};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{bin, cast, down, int_value, time};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Kind};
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

} // verus!
