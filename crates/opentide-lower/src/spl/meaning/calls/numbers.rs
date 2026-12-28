//! The functions of numbers: `tonumber`, `round`, `abs`, `floor`, `ceil`, logarithms,
//! angles, `pi`, `min`, `max` and the bits.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::plain as parts;
#[cfg(verus_keep_ghost)]
use super::super::plain;
#[cfg(verus_keep_ghost)]
use super::super::values::{Made, Ty, as_number, written_whole};
#[cfg(verus_keep_ghost)]
use super::{gone, items, made_number, nothing, several, text_given, text_in};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{
    RealFunction, absolute, cut_ratio, down, fraction, int_value, real_call, real_value, round,
    whole,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::read_number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Text, Value, numbers, texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Half};
use vstd::prelude::*;

verus! {

/// Whether a name is one of this file's.
pub open spec fn is_one(name: Text) -> bool {
    ||| name == "tonumber"@
    ||| name == "round"@
    ||| name == "abs"@
    ||| name == "floor"@
    ||| name == "ceil"@
    ||| name == "ceiling"@
    ||| name == "ln"@
    ||| name == "log"@
    ||| name == "sqrt"@
    ||| name == "sin"@
    ||| name == "cos"@
    ||| name == "tan"@
    ||| name == "asin"@
    ||| name == "acos"@
    ||| name == "atan"@
    ||| name == "atan2"@
    ||| name == "pi"@
    ||| name == "min"@
    ||| name == "max"@
    ||| name == "bit_and"@
    ||| name == "bit_or"@
    ||| name == "bit_xor"@
}

/// The function of doubles that a name of one argument is.
pub open spec fn real_named(name: Text) -> Option<RealFunction> {
    if name == "ln"@ {
        Some(RealFunction::Ln)
    } else if name == "sqrt"@ {
        Some(RealFunction::Sqrt)
    } else if name == "sin"@ {
        Some(RealFunction::Sin)
    } else if name == "cos"@ {
        Some(RealFunction::Cos)
    } else if name == "tan"@ {
        Some(RealFunction::Tan)
    } else if name == "asin"@ {
        Some(RealFunction::Asin)
    } else if name == "acos"@ {
        Some(RealFunction::Acos)
    } else if name == "atan"@ {
        Some(RealFunction::Atan)
    } else {
        None
    }
}

/// A call of one of them.
pub(in crate::spl) open spec fn given(
    name: Text,
    args: Seq<Made>,
    written: Seq<parts::Expr>,
) -> Option<Made> {
    let n = args.len();
    if name == "tonumber"@ && n == 1 {
        Some(to_number(args[0]))
    } else if name == "round"@ && n == 1 {
        rounded_to(args[0], 0)
    } else if name == "round"@ && n == 2 {
        match written_whole(written[1]) {
            // Splunk gives nothing for some very long ones: a box.
            Some(digits) if -100 <= digits <= 100 => rounded_to(args[0], digits),
            _ => None,
        }
    } else if name == "abs"@ && n == 1 {
        kept(args[0], |x: Value| absolute(x))
    } else if name == "floor"@ && n == 1 {
        kept(args[0], |x: Value| floor_of(x))
    } else if (name == "ceil"@ || name == "ceiling"@) && n == 1 {
        kept(args[0], |x: Value| ceiling_of(x))
    } else if real_named(name) is Some && n == 1 {
        Some(of_doubles(real_named(name)->0, args[0], made_number(Value::Int(0))))
    } else if name == "atan2"@ && n == 2 {
        Some(of_doubles(RealFunction::Atan2, args[0], args[1]))
    } else if name == "log"@ && n == 1 {
        Some(of_doubles(RealFunction::Log, args[0], made_number(Value::Int(10))))
    } else if name == "log"@ && n == 2 {
        match written_whole(written[1]) {
            Some(base) if base > 1 => Some(
                of_doubles(RealFunction::Log, args[0], made_number(int_value(base))),
            ),
            _ => None,
        }
    } else if name == "pi"@ && n == 0 {
        // Splunk: `pi()` is 3.14159265358.
        Some(made_number(real_value(314159265358, 100_000_000_000)))
    } else if name == "min"@ && n >= 1 {
        Some(extreme_of(candidates(args), false))
    } else if name == "max"@ && n >= 1 {
        Some(extreme_of(candidates(args), true))
    } else if name == "bit_and"@ && n == 2 {
        Some(bitwise(args[0], args[1], |x: i64, y: i64| x & y))
    } else if name == "bit_or"@ && n == 2 {
        Some(bitwise(args[0], args[1], |x: i64, y: i64| x | y))
    } else if name == "bit_xor"@ && n == 2 {
        Some(bitwise(args[0], args[1], |x: i64, y: i64| x ^ y))
    } else {
        None
    }
}

/// `tonumber(x)`: the number a text writes, and nothing where it writes none (Splunk:
/// `.5`, `5.` and `1e1` are numbers, `0x1F`, ` 5` and `inf` are none). A number is
/// itself.
pub open spec fn to_number(of: Made) -> Made {
    match text_given(of) {
        Some(s) => if of.ty is Num {
            made_number(plain(of.v))
        } else {
            match read_number(s) {
                Some(n) => made_number(n),
                None => nothing(Ty::Num),
            }
        },
        None => nothing(Ty::Num),
    }
}

/// A number made of a number; nothing of what is none. A box where the result does not
/// fit 64 bits, which Splunk still has.
pub open spec fn kept(of: Made, f: spec_fn(Value) -> Value) -> Option<Made> {
    match as_number(of) {
        Some(x) => if f(x) is Missing {
            None
        } else {
            Some(made_number(f(x)))
        },
        None => Some(nothing(Ty::Num)),
    }
}

/// `round(x, digits)`: "a half up" (Splunk: `round(-2.5)` is -2).
pub open spec fn rounded_to(of: Made, digits: int) -> Option<Made> {
    kept(of, |x: Value| round(x, Half::Up, digits))
}

/// The greatest whole number at most a number.
pub open spec fn floor_of(x: Value) -> Value {
    let (n, d) = fraction(x);
    cut_ratio(n, d, Fraction::Floor)
}

/// The least whole number at least a number.
pub open spec fn ceiling_of(x: Value) -> Value {
    let (n, d) = fraction(x);
    int_value(-down(-n, d))
}

/// A function of doubles. Nothing where an argument is no number, and where there is no
/// finite result (Splunk: `ln(0)`, `sqrt(-1)`, `acos(2)`).
pub open spec fn of_doubles(f: RealFunction, x: Made, y: Made) -> Made {
    match (as_number(x), as_number(y)) {
        (Some(x), Some(y)) => made_number(real_call(f, x, y)),
        _ => nothing(Ty::Num),
    }
}

// ---- min and max
/// The values that `min` and `max` choose among: every value of every argument. One
/// of several is as a field's is: a number where it reads as one.
pub open spec fn candidates(args: Seq<Made>) -> Seq<Made>
    decreases args.len(),
{
    if args.len() == 0 {
        Seq::empty()
    } else {
        let first = args[0];
        let these = if several(first) {
            items(first).map_values(|v: Value| Made { v, ty: Ty::Field })
        } else if gone(first) {
            Seq::empty()
        } else {
            seq![first]
        };
        these + candidates(args.skip(1))
    }
}

/// The number that `min` and `max` take a value as: a text that the search writes or
/// a function makes is none.
pub open spec fn as_ranked(of: Made) -> Option<Value> {
    if of.ty is Num || of.ty is Field {
        as_number(of)
    } else {
        None
    }
}

/// The order of `min` and `max`: "a number before a text", numbers by their value and
/// texts by their characters.
pub open spec fn ranked(a: Made, b: Made) -> Order {
    match (as_ranked(a), as_ranked(b)) {
        (Some(x), Some(y)) => {
            let ((n, d), (m, e)) = (fraction(x), fraction(y));
            numbers(n * e, m * d)
        },
        (Some(_), None) => Order::Before,
        (None, Some(_)) => Order::After,
        (None, None) => texts(text_in(a.v), text_in(b.v)),
    }
}

/// The first of the greatest or least; `of` is not empty.
pub open spec fn best(of: Seq<Made>, greatest: bool) -> Made
    decreases of.len(),
{
    if of.len() <= 1 {
        of[0]
    } else {
        let before = best(of.drop_last(), greatest);
        let order = ranked(of.last(), before);
        if (greatest && order is After) || (!greatest && order is Before) {
            of.last()
        } else {
            before
        }
    }
}

/// `min` and `max`: the value itself, with its type; a time as its seconds.
pub open spec fn extreme_of(of: Seq<Made>, greatest: bool) -> Made {
    if of.len() == 0 {
        nothing(Ty::Num)
    } else {
        let found = best(of, greatest);
        Made { v: plain(found.v), ty: found.ty }
    }
}

// ---- Bits
/// The whole number from 0 below 2 to the 53rd that a bit function takes.
pub open spec fn bit_operand(of: Made) -> Option<i64> {
    match as_number(of) {
        Some(x) => match whole(x) {
            Some(n) if 0 <= n < 0x20_0000_0000_0000 => Some(n as i64),
            _ => None,
        },
        None => None,
    }
}

/// `bit_and`, `bit_or`, `bit_xor` of two: nothing where one is not such a number
/// (Splunk: of 2.5, of -1 and of 2^53).
pub open spec fn bitwise(a: Made, b: Made, f: spec_fn(i64, i64) -> i64) -> Made {
    match (bit_operand(a), bit_operand(b)) {
        (Some(x), Some(y)) => made_number(Value::Int(f(x, y) as int)),
        _ => nothing(Ty::Num),
    }
}

} // verus!
