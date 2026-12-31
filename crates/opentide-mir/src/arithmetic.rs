//! Sums, differences, products and quotients of numbers, times and durations
//! (specs/mir.md, "Functions").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::number as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value as Means;
use opentide_semantics::words::{Half, Quotient};

use crate::keyed::one;
use crate::numeral::number;
use crate::quick::{quick_product, quick_quotient, quick_sum};
use crate::ratio::{Ratio, down, fitting, fraction, real_value, rounded, towards_zero};
#[cfg(verus_keep_ghost)]
use crate::ratio::{ratio_of, signed_of};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::value_of;

/// An operation that needs no option.
#[verus_verify]
#[derive(Clone, Copy)]
pub enum Operation {
    /// The sum.
    Add,
    /// The difference.
    Subtract,
    /// The product.
    Multiply,
}

verus! {

/// What it is to the definition.
pub open spec fn operation_of(of: Operation) -> formal::Operation {
    match of {
        Operation::Add => formal::Operation::Add,
        Operation::Subtract => formal::Operation::Subtract,
        Operation::Multiply => formal::Operation::Multiply,
    }
}

} // verus!

/// An `int`, when one was found.
#[verus_spec(r =>
    ensures
        value_of(r) == match n {
            Some(n) => Means::Int(n as int),
            None => Means::Missing,
        },
)]
pub(crate) fn int(n: Option<i64>) -> Value {
    match n {
        Some(n) => Value::Int(n),
        None => Value::Missing,
    }
}

/// A time, in the same way.
#[verus_spec(r =>
    ensures
        value_of(r) == match n {
            Some(n) => Means::Time(n as int),
            None => Means::Missing,
        },
)]
pub(crate) fn time(n: Option<i64>) -> Value {
    match n {
        Some(n) => Value::Time(n),
        None => Value::Missing,
    }
}

/// A duration, in the same way.
#[verus_spec(r =>
    ensures
        value_of(r) == match n {
            Some(n) => Means::Duration(n as int),
            None => Means::Missing,
        },
)]
pub(crate) fn duration(n: Option<i64>) -> Value {
    match n {
        Some(n) => Value::Duration(n),
        None => Value::Missing,
    }
}

/// An operand: a time or duration as it is, anything else as a number.
#[verus_spec(r =>
    ensures
        match r {
            Some(v) => formal::operand(value_of(*of)) == Some(value_of(v)),
            None => formal::operand(value_of(*of)) is None,
        },
        r matches Some(v) ==> v is Int || v is Real || v is Time || v is Duration,
)]
pub(crate) fn operand(of: &Value) -> Option<Value> {
    match one(of) {
        Value::Time(n) => Some(Value::Time(*n)),
        Value::Duration(n) => Some(Value::Duration(*n)),
        _ => match number(of) {
            Some(Value::Int(n)) => Some(Value::Int(n)),
            Some(Value::Real(bits)) => Some(Value::Real(bits)),
            _ => None,
        },
    }
}

/// A whole number of nanoseconds times a number, "a duration".
#[verus_spec(r =>
    requires
        by is Int || by is Real,
    ensures
        ({
            let (m, e) = formal::fraction(value_of(*by));
            &&& value_of(r) == formal::duration(formal::rounded(nanos * m, e, Half::Even))
            &&& value_of(r) == formal::duration(formal::rounded(m * nanos, e, Half::Even))
        }),
)]
fn scaled_duration(nanos: i64, by: &Value) -> Value {
    let by = fraction(by);
    let top = by.top.times(&crate::ratio::signed(nanos));
    proof! {
        let m = signed_of(by.top);
        assert(m * nanos == nanos * m) by (nonlinear_arith);
    }
    duration(rounded(&top, &by.under, Half::Even))
}

/// The product of two whole numbers, when it fits an `int`.
#[verus_spec(r =>
    ensures
        match r {
            Some(m) => m == x * y,
            None => !fits(x * y),
        },
)]
pub(crate) fn multiplied(x: i64, y: i64) -> Option<i64> {
    proof! {
        assert(-0x4000_0000_0000_0000_0000_0000_0000_0000 <= x * y
            <= 0x4000_0000_0000_0000_0000_0000_0000_0000) by (nonlinear_arith)
            requires
                -0x8000_0000_0000_0000 <= x <= 0x7fff_ffff_ffff_ffff,
                -0x8000_0000_0000_0000 <= y <= 0x7fff_ffff_ffff_ffff;
    }
    fitting(i128::from(x) * i128::from(y))
}

/// The product of two operands.
#[verus_spec(r =>
    requires
        a is Int || a is Real || a is Time || a is Duration,
        b is Int || b is Real || b is Time || b is Duration,
        formal::operand(value_of(*a)) == Some(value_of(*a)),
        formal::operand(value_of(*b)) == Some(value_of(*b)),
    ensures
        value_of(r) == formal::arithmetic(formal::Operation::Multiply, value_of(*a), value_of(*b)),
)]
fn product(a: &Value, b: &Value) -> Value {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => int(multiplied(*x, *y)),
        (Value::Duration(x), Value::Int(_) | Value::Real(_)) => scaled_duration(*x, b),
        (Value::Int(_) | Value::Real(_), Value::Duration(y)) => scaled_duration(*y, a),
        (Value::Int(_) | Value::Real(_), Value::Int(_) | Value::Real(_)) => {
            if let Some(r) = quick_product(a, b) {
                return r;
            }
            let (x, y) = (fraction(a), fraction(b));
            proof! { lemma_above(x.under.is(), y.under.is()); }
            real_value(&x.top.times(&y.top), &x.under.times(&y.under))
        }
        _ => Value::Missing,
    }
}

verus! {

/// The product of two divisors is above 0.
proof fn lemma_above(a: nat, b: nat)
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

/// How often the second of two operands counts in a sum: once, or once less.
pub open(crate) spec fn sign(less: bool) -> int {
    if less {
        -1
    } else {
        1
    }
}

} // verus!

/// The sum of two whole numbers, or their difference, when it fits an `int`.
#[verus_spec(r =>
    ensures
        match r {
            Some(m) => m == x + sign(less) * y,
            None => !fits(x + sign(less) * y),
        },
)]
fn added(x: i64, y: i64, less: bool) -> Option<i64> {
    let (x, y) = (i128::from(x), i128::from(y));
    fitting(if less { x - y } else { x + y })
}

/// The sum of two numbers as exact fractions, or their difference.
#[verus_spec(r =>
    ensures
        ({
            let ((n, d), (m, e)) = (formal::fraction(value_of(*a)), formal::fraction(value_of(*b)));
            value_of(r) == formal::real_value(n * e + sign(less) * m * d, d * e)
        }),
)]
fn real_sum(a: &Value, b: &Value, less: bool) -> Value {
    if let Some(r) = quick_sum(a, b, less) {
        return r;
    }
    let (x, y) = (fraction(a), fraction(b));
    proof! {
        lemma_above(x.under.is(), y.under.is());
        let (m, d, once) = (signed_of(y.top), x.under.is() as int, sign(less));
        assert(once * m * d == if less { -(m * d) } else { m * d }) by (nonlinear_arith)
            requires once == if less { -1int } else { 1int };
    }
    let more = y.top.by(&x.under);
    let more = if less { more.turned() } else { more };
    real_value(&x.top.by(&y.under).plus(&more), &x.under.times(&y.under))
}

/// The sum of two operands, or their difference.
#[verus_spec(r =>
    requires
        a is Int || a is Real || a is Time || a is Duration,
        b is Int || b is Real || b is Time || b is Duration,
        formal::operand(value_of(*a)) == Some(value_of(*a)),
        formal::operand(value_of(*b)) == Some(value_of(*b)),
    ensures
        value_of(r) == formal::arithmetic(
            if less { formal::Operation::Subtract } else { formal::Operation::Add },
            value_of(*a),
            value_of(*b),
        ),
)]
fn sum(a: &Value, b: &Value, less: bool) -> Value {
    proof! {
        let x = value_of(*a);
        let y = value_of(*b);
        let op = if less { formal::Operation::Subtract } else { formal::Operation::Add };
        let (n, d) = formal::fraction(x);
        let (m, e) = formal::fraction(y);
        let exact = formal::real_value(n * e + sign(less) * m * d, d * e);
        assert(x is Real && less ==> formal::arithmetic(op, x, y) == if formal::clocked(y) { Means::Missing } else { exact });
        assert(x is Real && !less ==> formal::arithmetic(op, x, y) == if formal::clocked(y) { Means::Missing } else { exact });
        assert(x is Int && y is Int ==> formal::arithmetic(op, x, y) == formal::int_value(x->Int_0 + sign(less) * y->Int_0));
        assert(x is Int && formal::clocked(y) ==> formal::arithmetic(op, x, y) == Means::Missing);
        assert(x is Int && y is Real ==> formal::arithmetic(op, x, y) == exact);
        assert(x is Time ==> formal::arithmetic(op, x, y) == if y is Duration { formal::time(x->Time_0 + sign(less) * y->Duration_0) } else if y is Time && less { formal::duration(x->Time_0 - y->Time_0) } else { Means::Missing });
        assert(x is Duration ==> formal::arithmetic(op, x, y) == if y is Duration { formal::duration(x->Duration_0 + sign(less) * y->Duration_0) } else if y is Time && !less { formal::time(x->Duration_0 + y->Time_0) } else { Means::Missing });
    }
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => int(added(*x, *y, less)),
        (Value::Time(x), Value::Time(y)) if less => duration(added(*x, *y, true)),
        (Value::Time(x), Value::Duration(y)) => time(added(*x, *y, less)),
        (Value::Duration(x), Value::Time(y)) if !less => time(added(*x, *y, false)),
        (Value::Duration(x), Value::Duration(y)) => duration(added(*x, *y, less)),
        (Value::Int(_) | Value::Real(_), Value::Int(_) | Value::Real(_)) => real_sum(a, b, less),
        _ => Value::Missing,
    }
}

/// "Numbers. A time minus a time is a duration; a time plus or minus a
/// duration a time; a duration times a number a duration."
#[verus_spec(r =>
    ensures
        value_of(r) == formal::arithmetic(operation_of(op), value_of(*a), value_of(*b)),
)]
pub fn arithmetic(op: Operation, a: &Value, b: &Value) -> Value {
    proof! {
        lemma_operand(value_of(*a));
        lemma_operand(value_of(*b));
    }
    let (Some(a), Some(b)) = (operand(a), operand(b)) else {
        return Value::Missing;
    };
    match op {
        Operation::Multiply => product(&a, &b),
        Operation::Add => sum(&a, &b, false),
        Operation::Subtract => sum(&a, &b, true),
    }
}

verus! {

/// An operand is one itself.
proof fn lemma_operand(v: Means)
    ensures
        formal::operand(v) matches Some(x) ==> formal::operand(x) == Some(x),
{
}

/// The parts of a quotient of two operands.
pub open(crate) spec fn quotient_of(r: Option<Ratio>, a: Means, b: Means) -> bool {
    match r {
        Some(r) => ratio_of(r) == formal::ratio(a, b) && r.under.is() > 0 && formal::fraction(b).0
            != 0,
        None => formal::fraction(b).0 == 0,
    }
}

} // verus!

/// `a / b` as a fraction; `None` for a `b` of 0.
#[verus_spec(r =>
    ensures
        quotient_of(r, value_of(*a), value_of(*b)),
)]
fn quotient(a: &Value, b: &Value) -> Option<Ratio> {
    let (x, y) = (fraction(a), fraction(b));
    if y.top.is_zero() {
        return None;
    }
    proof! {
        let (n, d) = ratio_of(x);
        let (m, e) = ratio_of(y);
        let size = y.top.size.is();
        lemma_above(x.under.is(), size);
        assert(d * m == if m < 0 { -(d * size) } else { d * size }) by (nonlinear_arith)
            requires
                m == if m < 0 { -(size as int) } else { size as int };
    }
    let top = x.top.by(&y.under);
    let below = y.top.is_below();
    Some(Ratio {
        top: if below { top.turned() } else { top },
        under: x.under.times(&y.top.size),
    })
}

/// "Dividing by zero is `missing`. A duration by a duration is a number, by a
/// number a duration."
#[verus_spec(r =>
    ensures
        value_of(r) == formal::divide(value_of(*a), value_of(*b), result),
)]
pub fn divide(a: &Value, b: &Value, result: Quotient) -> Value {
    let (Some(a), Some(b)) = (operand(a), operand(b)) else {
        return Value::Missing;
    };
    if matches!(a, Value::Time(_)) || matches!(b, Value::Time(_)) {
        return Value::Missing;
    }
    let (long, by_long) = (
        matches!(a, Value::Duration(_)),
        matches!(b, Value::Duration(_)),
    );
    if by_long && !long {
        return Value::Missing;
    }
    if matches!(result, Quotient::Real) && !long {
        if let Some(r) = quick_quotient(&a, &b) {
            return r;
        }
    }
    let Some(ratio) = quotient(&a, &b) else {
        return Value::Missing;
    };
    let spent = long && !by_long;
    match result {
        Quotient::Real => {
            if spent {
                duration(rounded(&ratio.top, &ratio.under, Half::Even))
            } else {
                real_value(&ratio.top, &ratio.under)
            }
        }
        Quotient::Floor => whole_as(spent, down(&ratio.top, &ratio.under)),
        Quotient::Truncate => whole_as(spent, towards_zero(&ratio.top, &ratio.under)),
    }
}

/// A whole quotient as a duration or an `int`.
#[verus_spec(r =>
    ensures
        value_of(r) == match n {
            Some(n) => if spent { Means::Duration(n as int) } else { Means::Int(n as int) },
            None => Means::Missing,
        },
)]
fn whole_as(spent: bool, n: Option<i64>) -> Value {
    if spent { duration(n) } else { int(n) }
}
