//! Numbers and versions in the texts of a query.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::address::place;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{is_finite, ten_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, is_number, leading, read_number, unsigned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};

#[cfg(verus_keep_ghost)]
use super::letter;

verus! {

/// The number a text is: digits with a sign, a point and an exponent, or none of
/// them, as a module reads one. `Infinity`, `NaN` and a hexadecimal number are none
/// here, though a field of fractions reads them, and so is one past every double.
pub closed spec fn number_in(text: Text) -> Option<Value> {
    match read_number(text) {
        Some(Value::Real(bits)) if !is_finite(bits) => None,
        of => of,
    }
}

/// The whole number of 64 bits that a sign and digits write.
pub closed spec fn int_in(text: Text) -> Option<int> {
    match read_number(text) {
        Some(Value::Int(n)) => Some(n),
        _ => None,
    }
}

/// Whether a text is digits, with a `-` before them or not, and one of 64 bits.
pub closed spec fn whole_number(text: Text) -> bool {
    int_in(text) is Some && text[0] != '+'
}

/// The milliseconds a text is: a whole number of five digits or more, for one of
/// four is a year. One that begins with a `0` or a `+` is a text.
pub closed spec fn milliseconds_in(text: Text) -> Option<int> {
    if text.len() > 0 && text[0] != '0' && text[0] != '+' && unsigned(text).len() > 4 {
        int_in(text)
    } else {
        None
    }
}

/// The whole number that a text is whose fraction is only zeros.
pub closed spec fn whole_in(text: Text) -> Option<int> {
    let point = place(text, '.');
    if point + 1 < text.len() && forall|i: int| point < i < text.len() ==> #[trigger] text[i] == '0' {
        int_in(text.take(point as int))
    } else {
        None
    }
}

/// The digits of a number, those behind its point too, how many of them those are,
/// and its exponent.
pub closed spec fn decimal_parts(text: Text) -> (Text, nat, int) {
    let body = unsigned(text);
    let whole = leading(body);
    let rest = body.skip(whole as int);
    let many: nat = if rest.len() > 0 && rest[0] == '.' {
        leading(rest.skip(1))
    } else {
        0
    };
    let power = if rest.len() > 0 && rest[0] == '.' {
        rest.skip(1 + many as int)
    } else {
        rest
    };
    let digits = body.take(whole as int) + rest.subrange(1, 1 + many as int);
    (
        if many == 0 {
            body.take(whole as int)
        } else {
            digits
        },
        many,
        if power.len() == 0 {
            0
        } else if power[1] == '-' {
            -(digits_value(unsigned(power.skip(1))) as int)
        } else {
            digits_value(unsigned(power.skip(1))) as int
        },
    )
}

/// Whether a number is past those of 64 bits, by what its digits write and not by the
/// double nearest to it: measured, `9223372036854775807.5` is "out of range".
pub closed spec fn past_all(text: Text) -> bool {
    is_number(text) && {
        let (digits, many, power) = decimal_parts(text);
        let most: int = if text[0] == '-' {
            0x8000_0000_0000_0000
        } else {
            0x7fff_ffff_ffff_ffff
        };
        let shift = power - many;
        if shift >= 0 {
            digits_value(digits) * ten_to(shift as nat) > most
        } else {
            digits_value(digits) > most * ten_to((-shift) as nat)
        }
    }
}

/// Whether a text begins as no number does. Java reads more as one than digits: `7d`,
/// `.5` and `NaN`.
pub closed spec fn no_number(text: Text) -> bool {
    text.len() > 0 && letter(text[0]) && text != "NaN"@ && text != "Infinity"@
}

/// Whether a text could be a version with more than one part: digits with single points
/// between them.
pub closed spec fn is_version(text: Text) -> bool {
    &&& text.contains('.')
    &&& text[0] != '.' && text.last() != '.'
    &&& forall|i: int| 0 <= i < text.len() ==> '0' <= #[trigger] text[i] <= '9' || text[i] == '.'
    &&& forall|i: int| 0 < i < text.len() ==> !(#[trigger] text[i] == '.' && text[i - 1] == '.')
}

} // verus!
