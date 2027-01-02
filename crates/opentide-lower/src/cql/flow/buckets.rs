//! What the key of `bucket()` is. A plan cuts the event's time, in nanoseconds, into spans
//! with `bin` and writes the start of the span in milliseconds. The meaning
//! (`stages::aggregates::start_of`) cuts the time in milliseconds. Both name one instant
//! (functions-bucket: `_bucket` is "the corresponding bucket's start time in
//! milliseconds").
//!
//! Only ghost code: a normal build has none of it. No step of `bucket()` is proved yet.
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{bin, cast, down, int_value, time};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Kind};
use vstd::prelude::*;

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

} // verus!
