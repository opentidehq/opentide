//! Numbers, times and durations (specs/mir.md, "Functions").
//!
//! "The arithmetic of `real` is IEEE 754's": what is exact is computed exactly
//! and rounded once, by [`nearest`]. The functions that no fraction gives
//! (`real_function`) are named and not defined.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::json::{as_text, shortest_digits, shortest_point};
#[cfg(verus_keep_ghost)]
use crate::text::{digits_value, fits, read_duration, read_number, read_time};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{one, scaled, two_to};
use crate::words::{Fraction, Half, Kind, Quotient, Whole};

verus! {

/// How often `d` is doubled until `n / d` is below 2^53, the first size that 53
/// binary digits do not hold.
pub open spec fn doublings(n: nat, d: nat) -> nat
    decreases n - d,
{
    if d == 0 || n < two_to(53) * d || n < 2 * d {
        0
    } else {
        1 + doublings(n, 2 * d)
    }
}

/// The bits of the double nearest to a fraction above 0 or at it: its number
/// of units of 2^-1074, times a power of 2, "rounded to 53 binary digits",
/// half to even. The digits stand below the power, so digits that round up to
/// 2^53 give the next power.
pub open spec fn nearest_size(n: nat, d: nat) -> nat {
    let units = n * two_to(1074);
    let power = doublings(units, d);
    (power * two_to(52) + rounded(units as int, (d * two_to(power)) as int, Half::Even)) as nat
}

/// The double nearest to `n / d`, for `d` above 0; `None` beyond the greatest.
pub open spec fn nearest(n: int, d: int) -> Option<u64> {
    let size = nearest_size(
        (if n < 0 {
            -n
        } else {
            n
        }) as nat,
        d as nat,
    );
    if size >= 2047 * two_to(52) {
        None
    } else if n < 0 {
        Some((two_to(63) + size) as u64)
    } else {
        Some(size as u64)
    }
}

/// Whether a double is a number, and not an infinity or none at all.
pub open spec fn is_finite(bits: u64) -> bool {
    bits as nat / two_to(52) % 2048 != 2047
}

/// The functions of doubles that are named and not defined.
pub ghost enum RealFunction {
    /// The square root.
    Sqrt,
    /// The logarithm to the base e.
    Ln,
    /// To another base.
    Log,
    /// The power.
    Pow,
    /// e to its power.
    Exp,
    /// The sine.
    Sin,
    /// The cosine.
    Cos,
    /// The tangent.
    Tan,
    /// The arcsine.
    Asin,
    /// The arccosine.
    Acos,
    /// The arctangent.
    Atan,
    /// The angle of a point.
    Atan2,
}

/// Their values; `None` "where it is undefined".
pub uninterp spec fn real_function(f: RealFunction, x: u64, y: u64) -> Option<u64>;

/// A double times a unit, "through its shortest decimal form, […] to the
/// nearest nanosecond", half to even.
pub open spec fn real_times(bits: u64, unit: int) -> int {
    let digits = shortest_digits(bits);
    let size = digits_value(digits) * unit;
    let n = if bits >= two_to(63) {
        -size
    } else {
        size
    };
    // Where the digits' last stands after the point, or how many zeros follow.
    let point = shortest_point(bits) - digits.len();
    if point >= 0 {
        n * ten_to(point as nat)
    } else {
        rounded(n, ten_to((-point) as nat) as int, Half::Even)
    }
}

/// A value read as a number: `None` when it is none.
pub open spec fn number(v: Value) -> Option<Value> {
    match one(v) {
        Value::Int(n) => Some(Value::Int(n)),
        Value::Real(r) => Some(Value::Real(r)),
        Value::Str(s) => read_number(s),
        _ => None,
    }
}

/// A number, or a time or duration in nanoseconds, as an exact fraction whose
/// divisor is above 0.
pub open spec fn fraction(v: Value) -> (int, int) {
    match v {
        Value::Int(n) => (n, 1),
        Value::Time(n) => (n, 1),
        Value::Duration(n) => (n, 1),
        Value::Real(r) => (scaled(r), two_to(1074) as int),
        _ => (0, 1),
    }
}

/// An `int`, when it fits "a 64-bit signed integer"; else `missing`.
pub open spec fn int_value(n: int) -> Value {
    if fits(n) {
        Value::Int(n)
    } else {
        Value::Missing
    }
}

/// A time, in the same way.
pub open spec fn time(n: int) -> Value {
    if fits(n) {
        Value::Time(n)
    } else {
        Value::Missing
    }
}

/// A duration, in the same way.
pub open spec fn duration(n: int) -> Value {
    if fits(n) {
        Value::Duration(n)
    } else {
        Value::Missing
    }
}

/// The `real` nearest to a fraction.
pub open spec fn real_value(n: int, d: int) -> Value {
    match nearest(n, d) {
        Some(r) => Value::Real(r),
        None => Value::Missing,
    }
}

/// The whole number at most a fraction.
pub open spec fn down(n: int, d: int) -> int {
    if d > 0 {
        n / d
    } else {
        0
    }
}

/// The one towards zero.
pub open spec fn towards_zero(n: int, d: int) -> int {
    if n < 0 {
        -down(-n, d)
    } else {
        down(n, d)
    }
}

/// The nearest one, and which when two are.
pub open spec fn rounded(n: int, d: int, half: Half) -> int {
    let low = down(n, d);
    let twice = 2 * (n - low * d);
    let up = if twice == d {
        match half {
            Half::Up => true,
            Half::Away => n > 0,
            Half::Even => low % 2 == 1,
        }
    } else {
        twice > d
    };
    if up {
        low + 1
    } else {
        low
    }
}

/// 10 to the power of n.
pub open spec fn ten_to(n: nat) -> nat
    decreases n,
{
    if n == 0 {
        1
    } else {
        10 * ten_to((n - 1) as nat)
    }
}

/// Whether a value is a time or a duration.
pub open spec fn clocked(v: Value) -> bool {
    v is Time || v is Duration
}

/// An operand: a time or duration as it is, anything else as a number.
pub open spec fn operand(v: Value) -> Option<Value> {
    if clocked(one(v)) {
        Some(one(v))
    } else {
        number(v)
    }
}

/// The four operations that need no option.
pub ghost enum Operation {
    /// The sum.
    Add,
    /// The difference.
    Subtract,
    /// The product.
    Multiply,
}

/// "Numbers. A time minus a time is a duration; a time plus or minus a
/// duration a time; a duration times a number a duration." Two `int`s give an
/// `int`.
pub open spec fn arithmetic(op: Operation, a: Value, b: Value) -> Value {
    match (operand(a), operand(b)) {
        (Some(a), Some(b)) => {
            let ((n, d), (m, e)) = (fraction(a), fraction(b));
            match op {
                Operation::Multiply => match (a, b) {
                    (Value::Int(x), Value::Int(y)) => int_value(x * y),
                    (Value::Duration(x), _) if !clocked(b) => duration(
                        rounded(x * m, e, Half::Even),
                    ),
                    (_, Value::Duration(y)) if !clocked(a) => duration(
                        rounded(n * y, d, Half::Even),
                    ),
                    _ => if clocked(a) || clocked(b) {
                        Value::Missing
                    } else {
                        real_value(n * m, d * e)
                    },
                },
                _ => {
                    let sign = if op is Add {
                        1int
                    } else {
                        -1
                    };
                    match (a, b) {
                        (Value::Int(x), Value::Int(y)) => int_value(x + sign * y),
                        (Value::Time(x), Value::Time(y)) => if op is Subtract {
                            duration(x - y)
                        } else {
                            Value::Missing
                        },
                        (Value::Time(x), Value::Duration(y)) => time(x + sign * y),
                        (Value::Duration(x), Value::Time(y)) => if op is Add {
                            time(x + y)
                        } else {
                            Value::Missing
                        },
                        (Value::Duration(x), Value::Duration(y)) => duration(x + sign * y),
                        _ => if clocked(a) || clocked(b) {
                            Value::Missing
                        } else {
                            real_value(n * e + sign * m * d, d * e)
                        },
                    }
                },
            }
        },
        _ => Value::Missing,
    }
}

/// `a / b` as a fraction whose divisor is above 0, for `b` other than 0.
pub open spec fn ratio(a: Value, b: Value) -> (int, int) {
    let ((n, d), (m, e)) = (fraction(a), fraction(b));
    if m < 0 {
        (-(n * e), -(d * m))
    } else {
        (n * e, d * m)
    }
}

/// "Dividing by zero is `missing`. A duration by a duration is a number, by a
/// number a duration."
pub open spec fn divide(a: Value, b: Value, result: Quotient) -> Value {
    match (operand(a), operand(b)) {
        (Some(a), Some(b)) => if fraction(b).0 == 0 || a is Time || b is Time || (b is Duration
            && !(a is Duration)) {
            Value::Missing
        } else {
            let (n, d) = ratio(a, b);
            let whole = if result is Floor {
                down(n, d)
            } else {
                towards_zero(n, d)
            };
            if a is Duration && !(b is Duration) {
                if result is Real {
                    duration(rounded(n, d, Half::Even))
                } else {
                    duration(whole)
                }
            } else if result is Real {
                real_value(n, d)
            } else {
                int_value(whole)
            }
        },
        _ => Value::Missing,
    }
}

/// What the division leaves.
pub open spec fn modulo(a: Value, b: Value, result: Whole) -> Value {
    match (operand(a), operand(b)) {
        (Some(a), Some(b)) => if fraction(b).0 == 0 || a is Time || b is Time || (a is Duration)
            != (b is Duration) {
            Value::Missing
        } else {
            let (n, d) = ratio(a, b);
            let whole = if result is Floor {
                down(n, d)
            } else {
                towards_zero(n, d)
            };
            match (a, b) {
                (Value::Int(x), Value::Int(y)) => int_value(x - whole * y),
                (Value::Duration(x), Value::Duration(y)) => duration(x - whole * y),
                _ => {
                    let ((n, d), (m, e)) = (fraction(a), fraction(b));
                    real_value(n * e - whole * m * d, d * e)
                },
            }
        },
        _ => Value::Missing,
    }
}

/// The size of a number or a duration.
pub open spec fn absolute(v: Value) -> Value {
    match operand(v) {
        Some(Value::Int(n)) => int_value(
            if n < 0 {
                -n
            } else {
                n
            },
        ),
        Some(Value::Duration(n)) => duration(
            if n < 0 {
                -n
            } else {
                n
            },
        ),
        Some(Value::Real(r)) => {
            let (n, d) = fraction(Value::Real(r));
            real_value(
                if n < 0 {
                    -n
                } else {
                    n
                },
                d,
            )
        },
        _ => Value::Missing,
    }
}

/// A number as the double nearest to it.
pub open spec fn as_real(v: Value) -> Option<u64> {
    match number(v) {
        Some(Value::Real(r)) => Some(r),
        Some(Value::Int(n)) => nearest(n, 1),
        _ => None,
    }
}

/// A function of one or two doubles.
pub open spec fn real_call(f: RealFunction, x: Value, y: Value) -> Value {
    match (as_real(x), as_real(y)) {
        (Some(x), Some(y)) => match real_function(f, x, y) {
            Some(r) => Value::Real(r),
            None => Value::Missing,
        },
        _ => Value::Missing,
    }
}

/// The power: of an `int` to an `int` that is not negative an `int`.
pub open spec fn power(a: Value, b: Value) -> Value {
    match (number(a), number(b)) {
        (Some(Value::Int(x)), Some(Value::Int(y))) if y >= 0 => int_value(
            vstd::arithmetic::power::pow(x, y as nat),
        ),
        _ => real_call(RealFunction::Pow, a, b),
    }
}

/// Rounded to so many digits after the point; an `int` unless there are any.
pub open spec fn round(v: Value, half: Half, digits: int) -> Value {
    match number(v) {
        None => Value::Missing,
        Some(v) => {
            let (n, d) = fraction(v);
            if digits > 0 {
                let scale = ten_to(digits as nat) as int;
                real_value(rounded(n * scale, d, half), scale)
            } else {
                let scale = ten_to((-digits) as nat) as int;
                int_value(rounded(n, d * scale, half) * scale)
            }
        },
    }
}

/// "The greatest `origin + k·width` that is at most the value": for three
/// numbers, or a time or duration, an origin "of the same type" and a
/// duration.
pub open spec fn bin(v: Value, width: Value, origin: Value) -> Value {
    match (one(v), one(origin), one(width)) {
        (Value::Time(x), Value::Time(o), Value::Duration(w)) if w > 0 => time(
            o + down(x - o, w) * w,
        ),
        (Value::Duration(x), Value::Duration(o), Value::Duration(w)) if w > 0 => duration(
            o + down(x - o, w) * w,
        ),
        _ => match (number(v), number(origin), number(width)) {
            (Some(x), Some(o), Some(w)) if fraction(w).0 > 0 && !clocked(one(width)) => match (
                x,
                o,
                w,
            ) {
                (Value::Int(x), Value::Int(o), Value::Int(w)) => int_value(o + down(x - o, w) * w),
                _ => {
                    let ((n, d), (m, e), (k, f)) = (fraction(x), fraction(o), fraction(w));
                    let steps = down((n * e - m * d) * f, d * e * k);
                    real_value(m * f + steps * k * e, e * f)
                },
            },
            _ => Value::Missing,
        },
    }
}

/// The whole number a value is, when it is one.
pub open spec fn whole(v: Value) -> Option<int> {
    match number(v) {
        Some(v) => {
            let (n, d) = fraction(v);
            if d > 0 && n % d == 0 && fits(n / d) {
                Some(n / d)
            } else {
                None
            }
        },
        None => None,
    }
}

/// "`fraction` says what an `int` does with one."
pub open spec fn cut_to_int(v: Value, how: Fraction) -> Value {
    let (n, d) = fraction(v);
    cut_ratio(n, d, how)
}

/// A value of another type; `missing` when it does not convert. "`unit` is
/// REQUIRED between a number and a time or duration: how much one is."
pub open spec fn cast(v: Value, to: Kind, unit: Option<int>, how: Fraction) -> Value {
    let v = one(v);
    match to {
        Kind::List => if v is Missing {
            v
        } else {
            Value::List(crate::value::listed(v))
        },
        Kind::Str => match as_text(v) {
            Some(s) => Value::Str(s),
            None => Value::Missing,
        },
        Kind::Map => if v is Map {
            v
        } else {
            Value::Missing
        },
        Kind::Bool => match v {
            Value::Bool(_) => v,
            _ => match as_text(v) {
                Some(s) => {
                    let s = crate::text::fold(crate::words::Case::Ascii, s);
                    if s == "true"@ {
                        Value::Bool(true)
                    } else if s == "false"@ {
                        Value::Bool(false)
                    } else {
                        Value::Missing
                    }
                },
                None => Value::Missing,
            },
        },
        Kind::Ip => match v {
            Value::Ip(..) => v,
            Value::Str(s) => match crate::address::read_network(s) {
                Some((six, n, None)) => Value::Ip(six, n),
                _ => Value::Missing,
            },
            _ => Value::Missing,
        },
        Kind::Int | Kind::Real => match v {
            // Not through a double, so that a large time loses nothing.
            Value::Time(n) | Value::Duration(n) => match unit {
                Some(u) if u > 0 => if to is Int {
                    cut_ratio(n, u, how)
                } else {
                    real_value(n, u)
                },
                _ => Value::Missing,
            },
            _ => match if let Value::Bool(b) = v {
                Some(
                    Value::Int(
                        if b {
                            1
                        } else {
                            0
                        },
                    ),
                )
            } else {
                number(v)
            } {
                None => Value::Missing,
                Some(read) => if to is Int {
                    cut_to_int(read, how)
                } else {
                    match as_real(read) {
                        Some(r) => Value::Real(r),
                        None => Value::Missing,
                    }
                },
            },
        },
        Kind::Time | Kind::Duration => {
            let made = |n: int|
                if to is Time {
                    time(n)
                } else {
                    duration(n)
                };
            match (v, number(v), unit) {
                (Value::Time(_), _, _) => if to is Time {
                    v
                } else {
                    Value::Missing
                },
                (Value::Duration(_), _, _) => if to is Duration {
                    v
                } else {
                    Value::Missing
                },
                (_, Some(Value::Int(n)), Some(u)) => made(n * u),
                (_, Some(Value::Real(r)), Some(u)) => made(real_times(r, u)),
                (Value::Str(s), _, _) => match if to is Time {
                    read_time(s)
                } else {
                    read_duration(s)
                } {
                    Some(n) => made(n),
                    None => Value::Missing,
                },
                _ => Value::Missing,
            }
        },
    }
}

/// A fraction as an `int`.
pub open spec fn cut_ratio(n: int, d: int, how: Fraction) -> Value {
    match how {
        Fraction::Cut => int_value(towards_zero(n, d)),
        Fraction::Floor => int_value(down(n, d)),
        Fraction::Round => int_value(rounded(n, d, Half::Away)),
        Fraction::Missing => if d > 0 && n % d == 0 {
            int_value(n / d)
        } else {
            Value::Missing
        },
    }
}

} // verus!
