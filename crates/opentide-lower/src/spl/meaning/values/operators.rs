//! The operators of `eval` and `where` on values: comparisons, `IN`, the signs and the
//! joins of a chain. Splunk's answers are those of 10.6.1 (#5244).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::plain;
#[cfg(verus_keep_ghost)]
use super::super::plain as as_splunk_has;
#[cfg(verus_keep_ghost)]
use super::{Made, Ty, as_number, as_text_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, cast, divide, fraction, modulo};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Text, Value, key, keys, listed, one, texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Kind as Cast, Quotient, Whole};
use vstd::prelude::*;

verus! {

// ---- Nothing, one value, several
/// Nothing.
pub open spec fn nothing() -> Made {
    Made { v: Value::Missing, ty: Ty::Str }
}

/// Whether there is a value.
pub open spec fn some(v: Value) -> bool {
    !(v is Missing) && v != Value::List(Seq::empty())
}

/// Whether this is one value that a sign or a join takes: something, no list and no
/// condition's. Splunk: `n+l`, `l."a"` and `n+gone` give nothing.
pub open spec fn is_single(of: Made) -> bool {
    some(of.v) && !(one(of.v) is List) && !(of.ty is Bool)
}

/// A condition that is decided.
pub open spec fn decided(holds: bool) -> Made {
    Made { v: Value::Bool(holds), ty: Ty::Bool }
}

/// Whether a condition is true. "An undecided condition is false."
pub open spec fn holds(of: Made) -> bool {
    of.v == Value::Bool(true)
}

// ---- Comparisons
/// Two numbers against each other; none where one is no number.
pub open spec fn as_numbers(a: Made, b: Made) -> Option<Order> {
    match (as_number(a), as_number(b)) {
        (Some(x), Some(y)) => Some(keys(key(x), key(y))),
        _ => None,
    }
}

/// Two texts against each other, in exact case.
pub open spec fn as_texts(a: Made, b: Made) -> Option<Order> {
    match (as_text_of(a), as_text_of(b)) {
        (Some(x), Some(y)) => Some(texts(x, y)),
        _ => None,
    }
}

/// How two single values stand; none where that is undecided. Splunk: a number that is
/// written or computed asks for a number (`(n+0)=s` is undecided), and is never equal to a
/// text that is made (`case(n=1,1,1=1,"5")=5` is undecided for `"5"`). Two fields are
/// numbers where both read as one (`z=n` with 010 and 10), else texts (`_time!=n` with x1).
pub open spec fn standing(a: Made, b: Made) -> Option<Order> {
    if a.ty is Num || b.ty is Num {
        if a.ty is Str || b.ty is Str {
            None
        } else {
            as_numbers(a, b)
        }
    } else if a.ty is Str || b.ty is Str {
        as_texts(a, b)
    } else if as_numbers(a, b) is Some {
        as_numbers(a, b)
    } else {
        as_texts(a, b)
    }
}

/// What a sign says of how two stand.
pub(in crate::spl) open spec fn signed(sign: plain::Sign, o: Order) -> bool {
    match sign {
        plain::Sign::Eq => o is Tied,
        plain::Sign::Ne => !(o is Tied),
        plain::Sign::Lt => o is Before,
        plain::Sign::Le => !(o is After),
        plain::Sign::Gt => o is After,
        plain::Sign::Ge => !(o is Before),
    }
}

/// The text of one value of a list.
pub open spec fn element_text(v: Value) -> Option<Text> {
    as_text(as_splunk_has(v))
}

/// Whether two lists are the same: as many texts, in the same order. Splunk:
/// `l=mvappend("b","a","b")` holds of b, a, b, and `l=mvappend("a","b","b")` does not.
pub open spec fn same_texts(a: Seq<Value>, b: Seq<Value>) -> bool {
    a.len() == b.len() && forall|i: int|
        0 <= i < a.len() ==> element_text(#[trigger] a[i]) == element_text(b[i])
}

/// Whether one value of a list is a text. Splunk: `l="b"` holds of b, a, b.
pub open spec fn has_text(items: Seq<Value>, of: Option<Text>) -> bool {
    exists|i: int| 0 <= i < items.len() && element_text(#[trigger] items[i]) == of
}

/// Whether two values are equal, where one is a list; none where that is undecided, as
/// beside a number that is written or computed (`l=5`, `m=10`).
pub open spec fn lists_equal(a: Made, b: Made) -> Option<bool> {
    let (x, y) = (one(a.v), one(b.v));
    if x is List && y is List {
        Some(same_texts(listed(x), listed(y)))
    } else if x is List {
        if b.ty is Num {
            None
        } else {
            Some(has_text(listed(x), as_text_of(b)))
        }
    } else if a.ty is Num {
        None
    } else {
        Some(has_text(listed(y), as_text_of(a)))
    }
}

/// What a comparison gives: true, false, or nothing where it is undecided.
pub(in crate::spl) open spec fn compared(sign: plain::Sign, a: Made, b: Made) -> Value {
    let equality = sign is Eq || sign is Ne;
    if !some(a.v) || !some(b.v) {
        Value::Missing
    } else if a.ty is Bool || b.ty is Bool {
        // Splunk: `(n=5)=(n=6)` is decided where both are.
        if a.ty is Bool && b.ty is Bool && equality {
            Value::Bool((a.v == b.v) == (sign is Eq))
        } else {
            Value::Missing
        }
    } else if one(a.v) is List || one(b.v) is List {
        // "any order with a list: undecided".
        match lists_equal(a, b) {
            Some(equal) if equality => Value::Bool(equal == (sign is Eq)),
            _ => Value::Missing,
        }
    } else {
        match standing(a, b) {
            Some(o) => Value::Bool(signed(sign, o)),
            None => Value::Missing,
        }
    }
}

/// `x IN (a, b)`: as `=` with each value. Splunk: it is undecided where `x` is nothing,
/// and where no value is equal and one is nothing (`n IN (gone,5)` with n 10).
pub(in crate::spl) open spec fn among(x: Made, items: Seq<Made>) -> Value {
    if !some(x.v) {
        Value::Missing
    } else if exists|i: int|
        0 <= i < items.len() && compared(plain::Sign::Eq, x, #[trigger] items[i]) == Value::Bool(
            true,
        ) {
        Value::Bool(true)
    } else if exists|i: int| 0 <= i < items.len() && !some(#[trigger] items[i].v) {
        Value::Missing
    } else {
        Value::Bool(false)
    }
}

// ---- Numbers
/// A number as a double.
pub open spec fn double(v: Value) -> Value {
    cast(v, Cast::Real, None, Fraction::Cut)
}

/// So many seconds as a duration.
pub open spec fn span(v: Value) -> Value {
    cast(v, Cast::Duration, Some(1_000_000_000int), Fraction::Cut)
}

/// `+`, `-` or `*` of two numbers. Splunk computes in doubles, so whole numbers whose
/// result is beyond 64 bits give a double: `4611686018427387904*4` is 18446744073709552000.
pub open spec fn computed(op: Operation, x: Value, y: Value) -> Value {
    let r = arithmetic(op, x, y);
    if r is Missing && x is Int && y is Int {
        arithmetic(op, double(x), double(y))
    } else {
        r
    }
}

/// A number that is computed.
pub open spec fn number_made(v: Value) -> Made {
    Made { v, ty: Ty::Num }
}

/// `+` or `-` of two that are numbers. A time plus or minus a number stays a time; the
/// difference of two times is a number of seconds.
pub open spec fn summed(op: Operation, a: Made, b: Made, x: Value, y: Value) -> Made {
    if one(a.v) is Time && !(one(b.v) is Time) {
        number_made(arithmetic(op, one(a.v), span(y)))
    } else if one(b.v) is Time && !(one(a.v) is Time) && op is Add {
        number_made(arithmetic(op, span(x), one(b.v)))
    } else {
        number_made(computed(op, x, y))
    }
}

// ---- The joins and the signs
/// `.`: the two texts put together. Splunk: `5 . 6` is 56, `gone."a"` nothing.
pub open spec fn concatenated(a: Made, b: Made) -> Made {
    match (as_text_of(a), as_text_of(b)) {
        (Some(x), Some(y)) if is_single(a) && is_single(b) => Made {
            v: Value::Str(x + y),
            ty: Ty::Str,
        },
        _ => nothing(),
    }
}

/// `+`: two numbers are added. Else, beside a number that is written or computed it
/// gives nothing (`n+1` with x1, `coalesce(gone,"5")+1`), and two texts or fields are
/// put together (`"5"+n` is 510, `n+n` with x1 is x1x1).
pub open spec fn added(a: Made, b: Made) -> Made {
    if !is_single(a) || !is_single(b) {
        nothing()
    } else {
        match (as_number(a), as_number(b)) {
            (Some(x), Some(y)) => summed(Operation::Add, a, b, x, y),
            _ => if a.ty is Num || b.ty is Num {
                nothing()
            } else {
                concatenated(a, b)
            },
        }
    }
}

/// `-`, `*`, `/` and `%`: numbers only, else nothing. "By zero: nothing. `%` by a
/// negative number: nothing. `-5%3` is 1", and `7/2` is 3.5.
pub(in crate::spl) open spec fn worked(join: plain::Join, a: Made, b: Made) -> Made {
    if !is_single(a) || !is_single(b) {
        nothing()
    } else {
        match (as_number(a), as_number(b)) {
            (Some(x), Some(y)) => match join {
                plain::Join::Minus => summed(Operation::Subtract, a, b, x, y),
                plain::Join::Times => number_made(computed(Operation::Multiply, x, y)),
                plain::Join::Over => number_made(divide(x, y, Quotient::Real)),
                plain::Join::Modulo => if fraction(y).0 > 0 {
                    number_made(modulo(x, y, Whole::Floor))
                } else {
                    nothing()
                },
                _ => nothing(),
            },
            _ => nothing(),
        }
    }
}

/// Two values with what stands between them.
pub(in crate::spl) open spec fn joined_by(join: plain::Join, a: Made, b: Made) -> Made {
    match join {
        plain::Join::Plus => added(a, b),
        plain::Join::Point => concatenated(a, b),
        _ => worked(join, a, b),
    }
}

/// `-a`: numbers only. Splunk: `-s` with s of 10 is -10, with aBc nothing.
pub open spec fn negated(a: Made) -> Made {
    match as_number(a) {
        Some(x) if is_single(a) => number_made(computed(Operation::Multiply, x, Value::Int(-1))),
        _ => nothing(),
    }
}

// ---- A chain
// Said of any kind of part, so that the types of a chain go the same way as its values.
/// Whether a join binds tighter than `+`, `-` and `.`. Splunk: `"a" . 2*3` is a6.
pub(in crate::spl) open spec fn binds(join: plain::Join) -> bool {
    join is Times || join is Over || join is Modulo
}

/// How many of the joins at the start bind tighter.
pub(in crate::spl) open spec fn bound<T>(rest: Seq<(plain::Join, T)>) -> nat
    decreases rest.len(),
{
    if rest.len() > 0 && binds(rest[0].0) {
        1 + bound(rest.skip(1))
    } else {
        0
    }
}

/// [`bound`], which is never more than there are.
pub(in crate::spl) open spec fn tight<T>(rest: Seq<(plain::Join, T)>) -> int {
    if bound(rest) <= rest.len() {
        bound(rest) as int
    } else {
        0
    }
}

/// The parts joined from the left, one after the other.
pub(in crate::spl) open spec fn folded<T>(
    so_far: T,
    rest: Seq<(plain::Join, T)>,
    by: spec_fn(plain::Join, T, T) -> T,
) -> T
    decreases rest.len(),
{
    if rest.len() == 0 {
        so_far
    } else {
        folded(by(rest[0].0, so_far, rest[0].1), rest.skip(1), by)
    }
}

/// The terms of `+`, `-` and `.` from the left, each with what binds to it first.
pub(in crate::spl) open spec fn terms_joined<T>(
    so_far: T,
    rest: Seq<(plain::Join, T)>,
    by: spec_fn(plain::Join, T, T) -> T,
) -> T
    decreases rest.len(),
{
    if rest.len() == 0 {
        so_far
    } else {
        let after = rest.skip(1);
        let n = tight(after);
        terms_joined(by(rest[0].0, so_far, folded(rest[0].1, after.take(n), by)), after.skip(n), by)
    }
}

/// A chain: `*`, `/` and `%` first, then the others, each from the left. Splunk:
/// `2+3*4` is 14, `10-2-3` 5, `1+2 . 3` 33.
pub(in crate::spl) open spec fn chained<T>(
    first: T,
    rest: Seq<(plain::Join, T)>,
    by: spec_fn(plain::Join, T, T) -> T,
) -> T {
    let n = tight(rest);
    terms_joined(folded(first, rest.take(n), by), rest.skip(n), by)
}

} // verus!
