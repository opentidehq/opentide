//! `modulo` and `bin` (specs/mir.md, "Functions").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::number as formal;
use opentide_semantics::words::Whole;

use crate::arithmetic::{duration, int, operand, time};
use crate::keyed::one;
use crate::leftover::leftover;
#[cfg(verus_keep_ghost)]
use crate::leftover::whole_of;
#[cfg(verus_keep_ghost)]
use crate::nearest::lemma_nearest_times;
use crate::numeral::number;
use crate::ratio::{as_int, fraction, real_value, signed};
#[cfg(verus_keep_ghost)]
use crate::ratio::{ratio_of, signed_of};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::value_of;

verus! {

/// Two divisors above 0, multiplied.
proof fn lemma_above(a: int, b: int)
    requires
        a > 0,
        b > 0,
    ensures
        a * b > 0,
{
    assert(a * b > 0) by (nonlinear_arith)
        requires
            a > 0,
            b > 0,
    ;
}

/// A product is 0 only when one of the two is.
proof fn lemma_nought(m: int, d: int)
    requires
        d > 0,
    ensures
        (m * d == 0) == (m == 0),
        (m * d < 0) == (m < 0),
        d * m == m * d,
{
    assert(((m * d == 0) == (m == 0)) && ((m * d < 0) == (m < 0)) && d * m == m * d)
        by (nonlinear_arith)
        requires
            d > 0,
    ;
}

} // verus!

/// What the division leaves.
#[verus_spec(r =>
    ensures
        value_of(r) == formal::modulo(value_of(*a), value_of(*b), result),
)]
pub fn modulo(a: &Value, b: &Value, result: Whole) -> Value {
    let (Some(a), Some(b)) = (operand(a), operand(b)) else {
        return Value::Missing;
    };
    let (x, y) = (fraction(&a), fraction(&b));
    proof_decl! { let ghost ((n, d), (m, e)) = (ratio_of(x), ratio_of(y)); }
    if y.top.is_zero() {
        return Value::Missing;
    }
    proof! {
        lemma_nought(m, d);
        lemma_above(d, e);
        let (over, under) = formal::ratio(value_of(a), value_of(b));
        let whole = if result is Floor { formal::down(over, under) } else { formal::towards_zero(over, under) };
        assert(whole == whole_of(n * e, m * d, result));
        assert(d == 1 && e == 1 ==> n * e == n && m * d == m) by (nonlinear_arith);
    }
    match (&a, &b) {
        (Value::Int(_), Value::Int(_)) => int(as_int(&leftover(&x.top, &y.top, result))),
        (Value::Duration(_), Value::Duration(_)) => {
            duration(as_int(&leftover(&x.top, &y.top, result)))
        }
        (Value::Int(_) | Value::Real(_), Value::Int(_) | Value::Real(_)) => {
            let (top, by) = (x.top.by(&y.under), y.top.by(&x.under));
            let left = leftover(&top, &by, result);
            proof! {
                let whole = whole_of(n * e, m * d, result);
                assert(whole * m * d == whole * (m * d)) by (nonlinear_arith);
            }
            real_value(&left, &x.under.times(&y.under))
        }
        _ => Value::Missing,
    }
}

/// The greatest `o + k·w` that is at most `x`, when it fits an `int`.
#[verus_spec(r =>
    requires
        w > 0,
    ensures
        match r {
            Some(m) => m == o + formal::down(x - o, w as int) * w,
            None => !opentide_semantics::text::fits(o + formal::down(x - o, w as int) * w),
        },
)]
fn stepped(x: i64, o: i64, w: i64) -> Option<i64> {
    let (from, by) = (signed(o).turned().plus(&signed(x)), signed(w));
    let left = leftover(&from, &by, Whole::Floor);
    as_int(&signed(x).plus(&left.turned()))
}

/// The same of numbers, some `real`.
#[verus_spec(r =>
    requires
        formal::fraction(value_of(*width)).0 > 0,
    ensures
        ({
            let (n, d) = formal::fraction(value_of(*x));
            let (m, e) = formal::fraction(value_of(*origin));
            let (k, f) = formal::fraction(value_of(*width));
            let steps = formal::down((n * e - m * d) * f, d * e * k);
            value_of(r) == formal::real_value(m * f + steps * k * e, e * f)
        }),
)]
fn stepped_real(x: &Value, origin: &Value, width: &Value) -> Value {
    let (x, from, by) = (fraction(x), fraction(origin), fraction(width));
    let more = x.top.by(&from.under).plus(&from.top.by(&x.under).turned());
    let more = more.by(&by.under);
    let step = by.top.by(&x.under.times(&from.under));
    proof_decl! {
        let ghost (n, d) = ratio_of(x);
        let ghost (m, e) = ratio_of(from);
        let ghost (k, f) = ratio_of(by);
        let ghost (all, one) = ((n * e - m * d) * f, d * e * k);
        let ghost steps = formal::down(all, one);
    }
    proof! {
        lemma_above(d, e);
        lemma_above(d * e, k);
        lemma_above(e, f);
        assert(k * (d * e) == d * e * k) by (nonlinear_arith);
    }
    let left = leftover(&more, &step, Whole::Floor);
    // `m f d + all - left` over `e f d`: the same fraction, both times `d`.
    let top = from
        .top
        .by(&by.under.times(&x.under))
        .plus(&more)
        .plus(&left.turned());
    let under = from.under.times(&by.under).times(&x.under);
    proof! {
        assert(signed_of(left) == all - steps * one);
        assert(signed_of(top) == (m * f + steps * k * e) * d) by {
            let more = steps * k * e;
            assert(m * (f * d) == (m * f) * d) by (nonlinear_arith);
            assert(steps * (d * e * k) == (steps * k) * (d * e)) by (nonlinear_arith);
            assert((steps * k) * (d * e) == ((steps * k) * e) * d) by (nonlinear_arith);
            assert((m * f + more) * d == (m * f) * d + more * d) by (nonlinear_arith);
        }
        lemma_above(e * f, d);
        lemma_nearest_times(m * f + steps * k * e, e * f, d);
    }
    real_value(&top, &under)
}

/// "The greatest `origin + k·width` that is at most the value."
#[verus_spec(r =>
    ensures
        value_of(r) == formal::bin(value_of(*v), value_of(*width), value_of(*origin)),
)]
pub fn bin(v: &Value, width: &Value, origin: &Value) -> Value {
    match (one(v), one(origin), one(width)) {
        (Value::Time(x), Value::Time(o), Value::Duration(w)) if *w > 0 => time(stepped(*x, *o, *w)),
        (Value::Duration(x), Value::Duration(o), Value::Duration(w)) if *w > 0 => {
            duration(stepped(*x, *o, *w))
        }
        (_, _, by) => {
            if matches!(by, Value::Time(_) | Value::Duration(_)) {
                return Value::Missing;
            }
            let (Some(x), Some(from), Some(by)) = (number(v), number(origin), number(width)) else {
                return Value::Missing;
            };
            let size = fraction(&by).top;
            if size.is_zero() || size.is_below() {
                return Value::Missing;
            }
            if let (Value::Int(x), Value::Int(o), Value::Int(w)) = (&x, &from, &by) {
                return int(stepped(*x, *o, *w));
            }
            stepped_real(&x, &from, &by)
        }
    }
}
