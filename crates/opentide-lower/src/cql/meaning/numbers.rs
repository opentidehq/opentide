//! The functions of numbers, addresses, places and durations (see
//! [`super::values`] for what `x_given` is). Rows are of `functions.toml`,
//! pages `functions-<name>.html`.
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, arg_written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::address::read_address;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{
    RealFunction, absolute, cast, down, fraction, int_value, modulo, number, real_call, round,
    whole,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    decimal, fits, is_number as writes_number, joined, leading, read_number,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Half, Kind as Cast, Whole};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::answer;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::one;

#[cfg(verus_keep_ghost)]
use super::super::stages::read::fields::held_number;
#[cfg(verus_keep_ghost)]
use super::texts::written_of;
#[cfg(verus_keep_ghost)]
use super::values::{all_items, field_value, literal_or, named_value, written_int};
#[cfg(verus_keep_ghost)]
use super::{
    Asked, argument, field, field_named, is_array, items_of, literal, literal_of, open_name, other,
};

verus! {

// ---- math:*, round
/// The functions `math:*` that are one expression. The others (`math:cosh`,
/// `math:deg2rad`, …) are boxes by their rows.
pub open spec fn is_math(name: Text) -> bool {
    ||| name == "math:abs"@
    ||| name == "math:arccos"@
    ||| name == "math:arcsin"@
    ||| name == "math:arctan"@
    ||| name == "math:arctan2"@
    ||| name == "math:ceil"@
    ||| name == "math:cos"@
    ||| name == "math:exp"@
    ||| name == "math:floor"@
    ||| name == "math:log"@
    ||| name == "math:log10"@
    ||| name == "math:log2"@
    ||| name == "math:mod"@
    ||| name == "math:pow"@
    ||| name == "math:sin"@
    ||| name == "math:sqrt"@
    ||| name == "math:tan"@
}

/// "To a whole number, down": no value of what is no number.
pub open spec fn floor_of(v: Value) -> Value {
    match number(v) {
        Some(n) => int_value(down(fraction(n).0, fraction(n).1)),
        None => Value::Missing,
    }
}

/// And up.
pub open spec fn ceil_of(v: Value) -> Value {
    match number(v) {
        Some(n) => int_value(-down(-fraction(n).0, fraction(n).1)),
        None => Value::Missing,
    }
}

/// A value without the booleans: a field that an event sends as `true` holds the text
/// `true`, which is no number. "Values are basically strings" (syntax-expressions).
pub open spec fn no_bool(v: Value) -> Value {
    if v is Bool {
        Value::Missing
    } else {
        v
    }
}

/// A value as a double (the rows' `cast` to `real`), a boolean as no number.
pub open spec fn double(v: Value) -> Value {
    cast(no_bool(v), Cast::Real, None, Fraction::Floor)
}

/// A `math:` function of one field.
pub open spec fn math_of(name: Text, v: Value) -> Value {
    let c = double(v);
    if name == "math:abs"@ {
        absolute(c)
    } else if name == "math:floor"@ {
        floor_of(c)
    } else if name == "math:ceil"@ {
        ceil_of(c)
    } else if name == "math:sqrt"@ {
        real_call(RealFunction::Sqrt, c, c)
    } else if name == "math:log"@ {
        real_call(RealFunction::Ln, c, c)
    } else if name == "math:log10"@ {
        real_call(RealFunction::Log, c, Value::Int(10))
    } else if name == "math:log2"@ {
        real_call(RealFunction::Log, c, Value::Int(2))
    } else if name == "math:exp"@ {
        real_call(RealFunction::Exp, c, c)
    } else if name == "math:sin"@ {
        real_call(RealFunction::Sin, c, c)
    } else if name == "math:cos"@ {
        real_call(RealFunction::Cos, c, c)
    } else if name == "math:tan"@ {
        real_call(RealFunction::Tan, c, c)
    } else if name == "math:arcsin"@ {
        real_call(RealFunction::Asin, c, c)
    } else if name == "math:arccos"@ {
        real_call(RealFunction::Acos, c, c)
    } else {
        real_call(RealFunction::Atan, c, c)
    }
}

/// `math:mod` (functions-math-mod): "floor modulus", and "Both the field or
/// divisor are floor rounded before the calculation".
pub open spec fn mod_of(v: Value, by: Value) -> Value {
    modulo(floor_of(double(v)), floor_of(double(by)), Whole::Floor)
}

/// `math:pow`: LogScale computes it on doubles, so a power of whole numbers is a double
/// too, `2` to `64` is `1.8446744073709552E19` and not a whole number past 64 bits.
pub open spec fn pow_of(v: Value, by: Value) -> Value {
    real_call(RealFunction::Pow, double(v), double(by))
}

/// What a function of numbers gives, or the vendor's answer where the numbers are there and
/// the answer is no number: "no page says what a function gives past what a double or 64 bits
/// hold" (profile, "conversion"). A number that is no number has no value.
pub open spec fn unless_past(inputs: Seq<Value>, r: Value) -> Option<Value> {
    if (forall|i: int| 0 <= i < inputs.len() ==> !((#[trigger] inputs[i]) is Missing))
        && r is Missing {
        None
    } else {
        Some(r)
    }
}

/// The second number of `math:mod` and `math:pow`: a number that the query
/// writes, taken as the text it is, or the value of the field it names.
pub open spec fn number_or_field(q: Asked, args: Seq<(Text, Arg)>, name: Text) -> Option<Value> {
    match argument(args, name) {
        Some(arg) => match arg_written(arg) {
            Some(s) if writes_number(s) => Some(Value::Str(s)),
            _ => match field_named(q, arg) {
                Some(at) => Some(field(q, at)),
                None => None,
            },
        },
        None => None,
    }
}

/// The `math:` functions.
pub open spec fn math_given(q: Asked, name: Text, args: Seq<(Text, Arg)>) -> Option<Value> {
    if !is_math(name) {
        None
    } else if name == "math:arctan2"@ {
        // "atan2 of y and x" (`math:arctan2`).
        match (named_value(q, args, "x"@), named_value(q, args, "y"@)) {
            (Some(x), Some(y)) => unless_past(
                seq![double(y), double(x)],
                real_call(RealFunction::Atan2, double(y), double(x)),
            ),
            _ => None,
        }
    } else {
        match named_value(q, args, "field"@) {
            Some(v) => if name == "math:mod"@ {
                match number_or_field(q, args, "divisor"@) {
                    Some(by) => unless_past(seq![double(v), double(by)], mod_of(v, by)),
                    None => None,
                }
            } else if name == "math:pow"@ {
                match number_or_field(q, args, "exponent"@) {
                    Some(by) => unless_past(seq![double(v), double(by)], pow_of(v, by)),
                    None => None,
                }
            } else {
                unless_past(seq![double(v)], math_of(name, v))
            },
            None => None,
        }
    }
}

/// Which way a half goes. "Positive numbers are rounded up when the decimal is .5 or
/// greater, and negative numbers follow the \"round half away from zero\" rule" (round), but
/// the page's table rounds -3.5 to -3: a half of a negative number is open, up or away from
/// zero (profile, `round_half`); of a positive one both give the same.
pub open spec fn half_of(q: Asked) -> Half {
    if other(q, "round_half"@) {
        Half::Away
    } else {
        Half::Up
    }
}

/// `round()` (functions-round): `how` is `round`, `floor` or `ceil`, of the field as a
/// double.
pub open spec fn round_of(q: Asked, how: Text, v: Value) -> Option<Value> {
    let c = double(v);
    if how == "round"@ {
        unless_past(seq![c], round(c, half_of(q), 0))
    } else if how == "floor"@ {
        unless_past(seq![c], floor_of(c))
    } else if how == "ceil"@ {
        unless_past(seq![c], ceil_of(c))
    } else {
        None
    }
}

/// The text of a parameter that is written as a literal, or what it is when left out.
pub open spec fn written_or(args: Seq<(Text, Arg)>, name: Text, left_out: Text) -> Option<Text> {
    match argument(args, name) {
        None => Some(left_out),
        Some(arg) => arg_written(arg),
    }
}

/// The `round()` function.
pub open spec fn round_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match (named_value(q, args, "field"@), written_or(args, "how"@, "round"@)) {
        (Some(v), Some(how)) => round_of(q, how, v),
        _ => None,
    }
}

// ---- parseInt
/// What a character writes in a base up to 36; none where it is no digit of it.
pub open spec fn digit_in(c: char, radix: int) -> Option<int> {
    let d = if '0' <= c && c <= '9' {
        c as int - '0' as int
    } else if 'a' <= c && c <= 'z' {
        c as int - 'a' as int + 10
    } else if 'A' <= c && c <= 'Z' {
        c as int - 'A' as int + 10
    } else {
        radix
    };
    if d < radix {
        Some(d)
    } else {
        None
    }
}

/// Whether there are digits and nothing else.
pub open spec fn all_digits(s: Text, radix: int) -> bool {
    s.len() > 0 && forall|i: int| 0 <= i < s.len() ==> digit_in(#[trigger] s[i], radix) is Some
}

/// "The sum of each digit times its weight".
pub open spec fn horner(s: Text, radix: int) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        horner(s.drop_last(), radix) * radix + match digit_in(s.last(), radix) {
            Some(d) => d,
            None => 0,
        }
    }
}

/// The pairs of an even number of digits, the last first
/// (functions-parseint, `endian=little`).
pub open spec fn swapped(s: Text) -> Text
    decreases s.len(),
{
    if s.len() < 2 {
        s
    } else {
        s.subrange(s.len() - 2, s.len() as int) + swapped(s.take(s.len() - 2))
    }
}

/// Without the `0x`, `0X` or `16#` in front of hexadecimal digits.
pub open spec fn unprefixed(s: Text) -> Text {
    if s.len() >= 2 && s[0] == '0' && (s[1] == 'x' || s[1] == 'X') {
        s.skip(2)
    } else if s.len() >= 3 && s[0] == '1' && s[1] == '6' && s[2] == '#' {
        s.skip(3)
    } else {
        s
    }
}

/// An open value that has no candidates: what the environment gives.
pub open spec fn left_open(q: Asked, name: Text) -> Value {
    (q.env.opened)(open_name(name)).value
}

/// What `parseInt()` has where no page says: LogScale's answer for the text, the base
/// and the order of the bytes.
pub open spec fn said_int(e: Env, s: Text, radix: int, little: bool) -> Value {
    one(answer(e, "parseInt()"@, seq![Value::Str(s), Value::Int(radix), Value::Bool(little)]))
}

/// The number that digits write in a base: of base 10 as any number is read,
/// of another "as far as 63 bits hold it" (`parseInt`).
pub open spec fn number_in(s: Text, radix: int, unsaid: Value) -> Value {
    if radix == 10 {
        match read_number(s) {
            Some(v) => v,
            None => Value::Missing,
        }
    } else if horner(s, radix) < 0x8000_0000_0000_0000 {
        Value::Int(horner(s, radix))
    } else {
        unsaid
    }
}

/// `parseInt()` (functions-parseint) of a text. What a minus gives, "the
/// conversion is always unsigned", is asked of the box `parseInt()`, as what is past
/// 63 bits is ([`said_int`]); a text that is no such digits gives no value.
///
/// None, the vendor's answer, for a prefix the page does not settle: it names
/// `0x` and `16#` ("other than 0x and 16#"), so `0X` is not said, nor is what
/// either is before digits of another base.
pub open spec fn parse_int_of(q: Asked, v: Value, radix: int, little: bool) -> Option<Value> {
    match as_text(v) {
        None => Some(Value::Missing),
        Some(s) => if s.len() > 0 && s[0] == '-' {
            Some(said_int(q.env, s, radix, little))
        } else if unprefixed(s) != s && (radix != 16 || s[1] == 'X') {
            None
        } else {
            let digits = unprefixed(s);
            Some(
                if !all_digits(digits, radix) {
                    Value::Missing
                } else if !little {
                    number_in(digits, radix, said_int(q.env, s, radix, little))
                } else if digits.len() % 2 == 1 {
                    said_int(q.env, s, radix, little)
                } else {
                    number_in(swapped(digits), radix, said_int(q.env, s, radix, little))
                },
            )
        },
    }
}

/// The `parseInt()` function: `radix` is 16 when left out, from 2 to 36; the
/// page's `little` is for hexadecimal digits.
pub open spec fn parse_int_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match (
        named_value(q, args, "field"@),
        written_int(written_or(args, "radix"@, "16"@)),
        written_or(args, "endian"@, "big"@),
    ) {
        (Some(v), Some(radix), Some(endian)) => if 2 <= radix <= 36 && (endian == "big"@ || (endian
            == "little"@ && radix == 16)) {
            parse_int_of(q, v, radix, endian == "little"@)
        } else {
            None
        },
        _ => None,
    }
}

// ---- shannonEntropy
/// The Shannon entropy of a text of ASCII characters: the sum, over the
/// different characters, of the share of each times log2 of its inverse
/// (`shannonEntropy`). A double, as its bits.
pub uninterp spec fn entropy_of(text: Text) -> u64;

/// Whether every character is one of ASCII.
pub open spec fn is_ascii(s: Text) -> bool {
    forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i] as u32) < 128
}

/// `shannonEntropy()` of a value. No page says what a character is beyond ASCII, so such
/// a text is asked of the box `shannonEntropy()`, text by text; of an empty one the
/// answer is open.
pub open spec fn entropy_value(q: Asked, v: Value) -> Value {
    match as_text(v) {
        None => Value::Missing,
        Some(s) => if s.len() == 0 {
            left_open(q, "entropy_empty"@)
        } else if is_ascii(s) {
            Value::Real(entropy_of(s))
        } else {
            one(answer(q.env, "shannonEntropy()"@, seq![Value::Str(s)]))
        },
    }
}

/// The `shannonEntropy()` function.
pub open spec fn entropy_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match named_value(q, args, "field"@) {
        Some(v) => Some(entropy_value(q, v)),
        None => None,
    }
}

// ---- duration
/// How many milliseconds a unit of Relative Time Syntax is
/// (syntax-time-relative): months are 30 days, quarters 90, years 365.
pub open spec fn unit_millis(unit: Text) -> Option<int> {
    let day = 86_400_000int;
    if unit == "ms"@ || unit == "millis"@ || unit == "millisecond"@ || unit == "milliseconds"@ {
        Some(1int)
    } else if unit == "s"@ || unit == "sec"@ || unit == "secs"@ || unit == "second"@ || unit
        == "seconds"@ {
        Some(1_000int)
    } else if unit == "m"@ || unit == "min"@ || unit == "minute"@ || unit == "minutes"@ {
        Some(60_000int)
    } else if unit == "h"@ || unit == "hr"@ || unit == "hrs"@ || unit == "hour"@ || unit
        == "hours"@ {
        Some(3_600_000int)
    } else if unit == "d"@ || unit == "day"@ || unit == "days"@ {
        Some(day)
    } else if unit == "w"@ || unit == "week"@ || unit == "weeks"@ {
        Some(7 * day)
    } else if unit == "mon"@ || unit == "month"@ || unit == "months"@ {
        Some(30 * day)
    } else if unit == "q"@ || unit == "qtr"@ || unit == "qtrs"@ || unit == "quarter"@ || unit
        == "quarters"@ {
        Some(90 * day)
    } else if unit == "y"@ || unit == "yr"@ || unit == "yrs"@ || unit == "year"@ || unit
        == "years"@ {
        Some(365 * day)
    } else {
        None
    }
}

/// "A number followed by a word", with or without a space between; none for
/// calendar units, anchors and anything else.
pub open spec fn duration_millis(s: Text) -> Option<int> {
    let digits = leading(s);
    let rest = s.skip(digits as int);
    let unit = if rest.len() > 0 && rest[0] == ' ' {
        rest.skip(1)
    } else {
        rest
    };
    match unit_millis(unit) {
        Some(each) => if digits > 0 {
            Some(opentide_semantics::text::digits_value(s.take(digits as int)) * each)
        } else {
            None
        },
        None => None,
    }
}

/// `duration()` (functions-duration): "the number of milliseconds" of a span
/// that the query writes. No page says what it is of one past what 64 bits hold.
pub open spec fn duration_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match written_of(args, "duration"@) {
        Some(s) => match duration_millis(s) {
            Some(n) => if fits(n) {
                Some(Value::Int(n))
            } else {
                None
            },
            None => None,
        },
        None => None,
    }
}

// ---- subnet
/// 2 to the power `k`.
pub open spec fn two_to_the(k: nat) -> nat
    decreases k,
{
    if k == 0 {
        1
    } else {
        2 * two_to_the((k - 1) as nat)
    }
}

/// An octet of an IPv4 address, the first being 0.
pub open spec fn octet(n: nat, i: int) -> nat {
    if i == 0 {
        n / 16777216 % 256
    } else if i == 1 {
        n / 65536 % 256
    } else if i == 2 {
        n / 256 % 256
    } else {
        n % 256
    }
}

/// An octet with all but its first `bits - 8 * i` bits cleared.
pub open spec fn masked(n: nat, bits: int, i: int) -> nat {
    let kept = bits - 8 * i;
    let unit = two_to_the(
        if kept <= 0 {
            8
        } else if kept >= 8 {
            0
        } else {
            (8 - kept) as nat
        },
    );
    (octet(n, i) / unit) * unit
}

/// The network of an address in CIDR notation: the address with the other bits
/// cleared, and the length (functions-subnet).
pub open spec fn subnet_text(n: nat, bits: int) -> Text {
    decimal(masked(n, bits, 0)) + seq!['.'] + decimal(masked(n, bits, 1)) + seq!['.'] + decimal(
        masked(n, bits, 2),
    ) + seq!['.'] + decimal(masked(n, bits, 3)) + seq!['/'] + decimal(bits as nat)
}

/// `subnet()` of a value: none for a text that is no IPv4 address ("a box",
/// `subnet`), no value for a missing one.
pub open spec fn subnet_of(v: Value, bits: int) -> Option<Value> {
    match as_text(v) {
        None => Some(Value::Missing),
        Some(s) => match read_address(s) {
            Some((false, n)) => Some(Value::Str(subnet_text(n, bits))),
            _ => None,
        },
    }
}

/// The `subnet()` function: `bits` from 0 to 32, as the query writes it.
pub open spec fn subnet_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match (named_value(q, args, "field"@), written_int(written_of(args, "bits"@))) {
        (Some(v), Some(bits)) => if 0 <= bits <= 32 {
            subnet_of(v, bits)
        } else {
            None
        },
        _ => None,
    }
}

// ---- geohash, geography:distance
/// The geohash of a latitude and a longitude with so many letters: the two
/// ranges, [-90, 90] and [-180, 180], halved in turn, the longitude first, a 1
/// bit for the upper half, five bits to a letter of
/// `0123456789bcdefghjkmnpqrstuvwxyz`.
pub uninterp spec fn geohash_of(lat: Value, lon: Value, letters: nat) -> Text;

/// The distance in metres between two places given in degrees: the haversine
/// formula on a sphere of 6371009 metres (`geography:distance`). A double, as
/// its bits.
pub uninterp spec fn distance_of(lat1: Value, lon1: Value, lat2: Value, lon2: Value) -> u64;

/// Whether a number is from `-most` to `most`.
pub open spec fn within(n: Value, most: int) -> bool {
    -most * fraction(n).1 <= fraction(n).0 <= most * fraction(n).1
}

/// `geohash()` of two values: no value where one is missing or no number (the
/// case "geohash of no coordinates"; the row has a box for both), the vendor's
/// answer outside the degrees there are.
pub open spec fn geohash_at(lat: Value, lon: Value, letters: nat) -> Option<Value> {
    match (number(lat), number(lon)) {
        (Some(lat), Some(lon)) => if within(lat, 90) && within(lon, 180) {
            Some(Value::Str(geohash_of(lat, lon, letters)))
        } else {
            None
        },
        _ => Some(Value::Missing),
    }
}

/// The `geohash()` function: `lat` is `ip.lat`, `lon` `ip.lon` and `precision`
/// 12 when left out (functions-geohash).
pub open spec fn geohash_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match (
        field_value(q, args, "lat"@, "ip.lat"@),
        field_value(q, args, "lon"@, "ip.lon"@),
        written_int(literal_or(q, args, "precision"@, "12"@)),
    ) {
        (Some(lat), Some(lon), Some(letters)) => if 1 <= letters <= 12 {
            geohash_at(lat, lon, letters as nat)
        } else {
            None
        },
        _ => None,
    }
}

/// `geography:distance()` of four values, on the same terms as `geohash()`.
pub open spec fn distance_at(lat1: Value, lon1: Value, lat2: Value, lon2: Value) -> Option<Value> {
    match (number(lat1), number(lon1), number(lat2), number(lon2)) {
        (Some(a), Some(b), Some(c), Some(d)) => if within(a, 90) && within(b, 180) && within(c, 90)
            && within(d, 180) {
            Some(Value::Real(distance_of(a, b, c, d)))
        } else {
            None
        },
        _ => Some(Value::Missing),
    }
}

/// The `geography:distance()` function.
pub open spec fn distance_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match (
        named_value(q, args, "lat1"@),
        named_value(q, args, "lon1"@),
        named_value(q, args, "lat2"@),
        named_value(q, args, "lon2"@),
    ) {
        (Some(a), Some(b), Some(c), Some(d)) => distance_at(a, b, c, d),
        _ => None,
    }
}

// ---- bitfield:extractFlagsAsString
/// Whether a bit of a number is set.
pub open spec fn bit_set(n: nat, bit: nat) -> bool {
    n / two_to_the(bit) % 2 == 1
}

/// The name a bit has, if it has one.
pub open spec fn name_of_bit(names: Seq<(int, Text)>, bit: int) -> Seq<Text>
    decreases names.len(),
{
    if names.len() == 0 {
        Seq::empty()
    } else if names[0].0 == bit {
        seq![names[0].1]
    } else {
        name_of_bit(names.skip(1), bit)
    }
}

/// The names of the set bits of 64, from the bit `bit` up.
pub open spec fn set_names(names: Seq<(int, Text)>, n: nat, bit: nat) -> Seq<Text>
    decreases 64 - bit,
{
    if bit >= 64 {
        Seq::empty()
    } else {
        (if bit_set(n, bit) {
            name_of_bit(names, bit as int)
        } else {
            Seq::empty()
        }) + set_names(names, n, bit + 1)
    }
}

/// The bits of a whole number of 64 bits: a negative one has those of its
/// two's complement.
pub open spec fn bits_of(n: int) -> nat {
    if n < 0 {
        (n + 0x1_0000_0000_0000_0000) as nat
    } else {
        n as nat
    }
}

/// The flags of a value as one text: no value for a missing one, the vendor's
/// answer for any other that is no whole number of 64 bits written as digits
/// after a `-` or nothing (`held_number`, as for `bitfield:extractFlags()`).
pub open spec fn flags_of(names: Seq<(int, Text)>, separator: Text, v: Value) -> Option<Value> {
    if as_text(v) is None {
        Some(Value::Missing)
    } else {
        match held_number(v) {
            Some(n) => Some(Value::Str(joined(set_names(names, bits_of(n), 0), separator))),
            None => None,
        }
    }
}

/// The same as an array, "from the lowest bit".
pub open spec fn flags_array_of(names: Seq<(int, Text)>, v: Value) -> Option<Value> {
    if as_text(v) is None {
        Some(Value::Missing)
    } else {
        match whole(v) {
            Some(n) => Some(
                Value::List(set_names(names, bits_of(n), 0).map_values(|at: Text| Value::Str(at))),
            ),
            None => None,
        }
    }
}

/// The pairs `[bit, name]` of `flagNames`; none where one is not such a pair,
/// or two have a bit or a name.
pub open spec fn flag_pairs(q: Asked, of: Seq<Arg>) -> Option<Seq<(int, Text)>> {
    let pairs = of.map_values(
        |arg: Arg|
            {
                let items = items_of(arg);
                (written_int(literal(q, items[0])), literal(q, items[1]))
            },
    );
    if (forall|i: int|
        0 <= i < of.len() ==> is_array(#[trigger] of[i]) && items_of(of[i]).len() == 2) && (forall|
        i: int,
    |
        0 <= i < pairs.len() ==> ((#[trigger] pairs[i]).0 matches Some(bit) && 0 <= bit < 64)
            && pairs[i].1 is Some) && (forall|i: int, j: int|
        0 <= i < j < pairs.len() ==> (#[trigger] pairs[i]).0 != (#[trigger] pairs[j]).0
            && pairs[i].1 != pairs[j].1) {
        Some(pairs.map_values(|p: (Option<int>, Option<Text>)| (p.0->0, p.1->0)))
    } else {
        None
    }
}

/// The `bitfield:extractFlagsAsString()` function: `separator` is a space when
/// left out, and the names stand in the order of their bits, the lowest first.
pub open spec fn bitfield_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    let of = all_items(args, "flagNames"@);
    match (
        named_value(q, args, "field"@),
        flag_pairs(q, of),
        literal_or(q, args, "separator"@, " "@),
    ) {
        (Some(v), Some(names), Some(separator)) => if of.len() > 0 {
            flags_of(names, separator, v)
        } else {
            None
        },
        _ => None,
    }
}

/// The `bitfield:extractFlagsAsArray()` function. Where it writes the array,
/// `asArray`, is not said here.
pub open spec fn bitfield_array_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    let of = all_items(args, "flagNames"@);
    match (named_value(q, args, "field"@), flag_pairs(q, of)) {
        (Some(v), Some(names)) => if of.len() > 0 {
            flags_array_of(names, v)
        } else {
            None
        },
        _ => None,
    }
}

// ---- Facts from the cases and the pages
/// "the set flags of a number as an array": no field, no array.
proof fn fact_a_missing_field_has_no_flags(names: Seq<(int, Text)>, separator: Text)
    ensures
        flags_of(names, separator, Value::Missing) == Some(Value::Missing),
        flags_array_of(names, Value::Missing) == Some(Value::Missing),
{
}

/// "math arctan2 takes x then y": each `math:` name says its own function.
proof fn fact_each_math_name_says_its_function(v: Value)
    ensures
        math_of("math:abs"@, v) == absolute(double(v)),
        math_of("math:floor"@, v) == floor_of(double(v)),
        math_of("math:ceil"@, v) == ceil_of(double(v)),
        math_of("math:sqrt"@, v) == real_call(RealFunction::Sqrt, double(v), double(v)),
        math_of("math:log"@, v) == real_call(RealFunction::Ln, double(v), double(v)),
        math_of("math:log10"@, v) == real_call(RealFunction::Log, double(v), Value::Int(10)),
        math_of("math:log2"@, v) == real_call(RealFunction::Log, double(v), Value::Int(2)),
        math_of("math:exp"@, v) == real_call(RealFunction::Exp, double(v), double(v)),
        math_of("math:sin"@, v) == real_call(RealFunction::Sin, double(v), double(v)),
        math_of("math:cos"@, v) == real_call(RealFunction::Cos, double(v), double(v)),
        math_of("math:tan"@, v) == real_call(RealFunction::Tan, double(v), double(v)),
        math_of("math:arcsin"@, v) == real_call(RealFunction::Asin, double(v), double(v)),
        math_of("math:arccos"@, v) == real_call(RealFunction::Acos, double(v), double(v)),
        math_of("math:arctan"@, v) == real_call(RealFunction::Atan, double(v), double(v)),
{
    reveal_strlit("math:abs");
    reveal_strlit("math:floor");
    reveal_strlit("math:ceil");
    reveal_strlit("math:sqrt");
    reveal_strlit("math:log");
    reveal_strlit("math:log10");
    reveal_strlit("math:log2");
    reveal_strlit("math:exp");
    reveal_strlit("math:sin");
    reveal_strlit("math:cos");
    reveal_strlit("math:tan");
    reveal_strlit("math:arcsin");
    reveal_strlit("math:arccos");
    reveal_strlit("math:arctan");
    assert("math:abs"@[5] == 'a' && "math:floor"@[5] == 'f' && "math:ceil"@[5] == 'c');
    assert("math:sqrt"@[6] == 'q' && "math:log"@[5] == 'l' && "math:exp"@[5] == 'e');
    assert("math:sin"@[5] == 's' && "math:cos"@[6] == 'o' && "math:tan"@[5] == 't');
    assert("math:ceil"@[6] == 'e' && "math:log10"@[8] == '1' && "math:log2"@[8] == '2');
    assert("math:arcsin"@[8] == 's' && "math:arccos"@[8] == 'c' && "math:arctan"@[8] == 't');
}

/// "a duration in milliseconds": `1m` is 60000; a space may stand before the
/// unit.
proof fn fact_a_minute_is_in_milliseconds()
    ensures
        duration_millis(seq!['1', 'm']) == Some(60_000int),
        duration_millis(seq!['2', ' ', 'h']) == Some(7_200_000int),
{
    reveal_strlit("ms");
    reveal_strlit("millis");
    reveal_strlit("millisecond");
    reveal_strlit("milliseconds");
    reveal_strlit("s");
    reveal_strlit("sec");
    reveal_strlit("secs");
    reveal_strlit("second");
    reveal_strlit("seconds");
    reveal_strlit("m");
    reveal_strlit("h");
    reveal_strlit("hr");
    reveal_strlit("hrs");
    reveal_strlit("hour");
    reveal_strlit("hours");
    reveal_strlit("min");
    reveal_strlit("minute");
    reveal_strlit("minutes");
    reveal_with_fuel(leading, 2);
    reveal_with_fuel(opentide_semantics::text::digits_value, 2);
    let one_ = seq!['1', 'm'];
    assert(one_.skip(1) =~= seq!['m']);
    assert(one_.skip(1).skip(1) =~= Seq::<char>::empty());
    assert(leading(one_.skip(1)) == 0);
    assert(leading(one_) == 1);
    assert(one_.take(1) =~= seq!['1']);
    assert(one_.take(1).drop_last() =~= Seq::<char>::empty());
    assert("m"@ =~= seq!['m']);
    let two = seq!['2', ' ', 'h'];
    assert(two.skip(1) =~= seq![' ', 'h']);
    assert(leading(two.skip(1)) == 0);
    assert(leading(two) == 1);
    assert(two.skip(1).skip(1) =~= seq!['h']);
    assert(two.take(1) =~= seq!['2']);
    assert(two.take(1).drop_last() =~= Seq::<char>::empty());
    assert("h"@ =~= seq!['h']);
}

/// "parseInt reads pairs of digits, the last first": `8001` is read as `0180`,
/// `0f` as it is.
proof fn fact_little_endian_swaps_pairs()
    ensures
        swapped(seq!['8', '0', '0', '1']) == seq!['0', '1', '8', '0'],
        swapped(seq!['0', 'f']) == seq!['0', 'f'],
{
    reveal_with_fuel(swapped, 3);
    let s = seq!['8', '0', '0', '1'];
    assert(s.take(2) =~= seq!['8', '0']);
    assert(s.take(2).take(0) =~= Seq::<char>::empty());
    assert(s.subrange(2, 4) =~= seq!['0', '1']);
    assert(s.take(2).subrange(0, 2) =~= seq!['8', '0']);
    assert(swapped(s) =~= seq!['0', '1', '8', '0']);
    let t = seq!['0', 'f'];
    assert(t.take(0) =~= Seq::<char>::empty());
    assert(t.subrange(0, 2) =~= t);
    assert(swapped(t) =~= t);
}

/// "parseInt reads hexadecimal digits": `16#ff` and `0xFF` are 255.
proof fn fact_a_prefix_is_no_digit()
    ensures
        unprefixed(seq!['0', 'x', 'F', 'F']) == seq!['F', 'F'],
        unprefixed(seq!['1', '6', '#', 'f', 'f']) == seq!['f', 'f'],
        horner(seq!['F', 'F'], 16) == 255,
        horner(seq!['f', 'f'], 16) == 255,
{
    assert(seq!['0', 'x', 'F', 'F'].skip(2) =~= seq!['F', 'F']);
    assert(seq!['1', '6', '#', 'f', 'f'].skip(3) =~= seq!['f', 'f']);
    reveal_with_fuel(horner, 3);
    assert(seq!['F', 'F'].drop_last() =~= seq!['F']);
    assert(seq!['F'].drop_last() =~= Seq::<char>::empty());
    assert(seq!['f', 'f'].drop_last() =~= seq!['f']);
    assert(seq!['f'].drop_last() =~= Seq::<char>::empty());
}

/// "parseInt", of prefixes the page does not settle: `0XF` in base 16 and
/// `0xF` in base 10 are the vendor's.
proof fn fact_another_prefix_is_the_vendors(q: Asked)
    ensures
        parse_int_of(q, Value::Str(seq!['0', 'X', 'F']), 16, false) is None,
        parse_int_of(q, Value::Str(seq!['0', 'x', 'F']), 10, false) is None,
{
    let upper = seq!['0', 'X', 'F'];
    let lower = seq!['0', 'x', 'F'];
    assert(upper.skip(2).len() == 1);
    assert(lower.skip(2).len() == 1);
    assert(unprefixed(upper) != upper);
    assert(unprefixed(lower) != lower);
}

/// "parseInt reads binary digits": `00011001` is 25.
proof fn fact_binary_digits_add_up()
    ensures
        horner(seq!['0', '0', '0', '1', '1', '0', '0', '1'], 2) == 25,
{
    reveal_with_fuel(horner, 9);
    let s = seq!['0', '0', '0', '1', '1', '0', '0', '1'];
    assert(s.drop_last() =~= seq!['0', '0', '0', '1', '1', '0', '0']);
    assert(s.drop_last().drop_last() =~= seq!['0', '0', '0', '1', '1', '0']);
    assert(s.drop_last().drop_last().drop_last() =~= seq!['0', '0', '0', '1', '1']);
    assert(seq!['0', '0', '0', '1', '1'].drop_last() =~= seq!['0', '0', '0', '1']);
    assert(seq!['0', '0', '0', '1'].drop_last() =~= seq!['0', '0', '0']);
    assert(seq!['0', '0', '0'].drop_last() =~= seq!['0', '0']);
    assert(seq!['0', '0'].drop_last() =~= seq!['0']);
    assert(seq!['0'].drop_last() =~= Seq::<char>::empty());
}

/// "parseInt reads octal digits and those of base 36": `77` of base 8 is 63,
/// `Zz` of base 36 is 1295, and `8` is no octal digit.
proof fn fact_other_bases()
    ensures
        horner(seq!['7', '7'], 8) == 63,
        horner(seq!['Z', 'z'], 36) == 1295,
        !all_digits(seq!['7', '8'], 8),
        !all_digits(seq!['!'], 36),
{
    reveal_with_fuel(horner, 3);
    assert(seq!['7', '7'].drop_last() =~= seq!['7']);
    assert(seq!['7'].drop_last() =~= Seq::<char>::empty());
    assert(seq!['Z', 'z'].drop_last() =~= seq!['Z']);
    assert(seq!['Z'].drop_last() =~= Seq::<char>::empty());
    assert(digit_in(seq!['7', '8'][1], 8) is None);
    assert(digit_in(seq!['!'][0], 36) is None);
}

/// "subnet of the sample addresses": 192.168.10.45 in a /23 is 192.168.10.0,
/// 10.0.15.200 is 10.0.14.0.
proof fn fact_a_subnet_clears_the_rest()
    ensures
        masked(0xC0A8_0A2D, 23, 0) == 192,
        masked(0xC0A8_0A2D, 23, 1) == 168,
        masked(0xC0A8_0A2D, 23, 2) == 10,
        masked(0xC0A8_0A2D, 23, 3) == 0,
        masked(0x0A00_0FC8, 23, 2) == 14,
        // "subnet at the ends of the prefix": /9 of 255.255.255.255 is
        // 255.128.0.0.
        masked(0xFFFF_FFFF, 9, 0) == 255,
        masked(0xFFFF_FFFF, 9, 1) == 128,
        masked(0xFFFF_FFFF, 9, 2) == 0,
        masked(0xFFFF_FFFF, 0, 0) == 0,
        masked(0xFFFF_FFFF, 32, 3) == 255,
{
    assert(masked(0xC0A8_0A2D, 23, 0) == 192) by (compute_only);
    assert(masked(0xC0A8_0A2D, 23, 1) == 168) by (compute_only);
    assert(masked(0xC0A8_0A2D, 23, 2) == 10) by (compute_only);
    assert(masked(0xC0A8_0A2D, 23, 3) == 0) by (compute_only);
    assert(masked(0x0A00_0FC8, 23, 2) == 14) by (compute_only);
    assert(masked(0xFFFF_FFFF, 9, 0) == 255) by (compute_only);
    assert(masked(0xFFFF_FFFF, 9, 1) == 128) by (compute_only);
    assert(masked(0xFFFF_FFFF, 9, 2) == 0) by (compute_only);
    assert(masked(0xFFFF_FFFF, 0, 0) == 0) by (compute_only);
    assert(masked(0xFFFF_FFFF, 32, 3) == 255) by (compute_only);
}

/// A missing address has no network.
proof fn fact_a_missing_address_has_no_subnet()
    ensures
        subnet_of(Value::Missing, 23) == Some(Value::Missing),
{
}

/// "the flags of the sample": 1234 has the bits 1, 4, 6, 7 and 10 of 11.
proof fn fact_the_bits_of_1234()
    ensures
        bit_set(1234, 1),
        bit_set(1234, 4),
        bit_set(1234, 6),
        bit_set(1234, 7),
        bit_set(1234, 10),
        !bit_set(1234, 0),
        !bit_set(1234, 2),
        !bit_set(1234, 11),
{
    assert(two_to_the(0) == 1 && two_to_the(1) == 2 && two_to_the(2) == 4 && two_to_the(4) == 16)
        by (compute_only);
    assert(two_to_the(6) == 64 && two_to_the(7) == 128 && two_to_the(10) == 1024 && two_to_the(11)
        == 2048) by (compute_only);
}

/// "math mod rounds both numbers down first", and the floor of a negative
/// number is below it: `-7` by `2` is 1.
proof fn fact_a_floored_remainder_is_not_negative()
    ensures
        modulo(floor_of(Value::Int(-7)), floor_of(Value::Int(2)), Whole::Floor) == Value::Int(1),
        modulo(floor_of(Value::Int(7)), floor_of(Value::Int(2)), Whole::Floor) == Value::Int(1),
        modulo(floor_of(Value::Int(7)), floor_of(Value::Missing), Whole::Floor) == Value::Missing,
{
    reveal_with_fuel(opentide_semantics::value::one, 2);
    assert(down(-7, 1) == -7) by (nonlinear_arith);
    assert(down(2, 1) == 2) by (nonlinear_arith);
    assert(down(7, 1) == 7) by (nonlinear_arith);
    assert(down(-7, 2) == -4) by (nonlinear_arith);
    assert(down(7, 2) == 3) by (nonlinear_arith);
}

/// "round up": `ceil` of 7.1 is 8 and of -1.5 is -1, as the fractions 71/10 and
/// -3/2 say; "round down" goes the other way.
proof fn fact_ceil_goes_up_and_floor_down()
    ensures
        -down(-71, 10) == 8,
        -down(3, 2) == -1,
        down(-3, 2) == -2,
        down(76, 10) == 7,
{
}

/// A missing number gives none.
proof fn fact_no_number_of_a_missing_field(q: Asked)
    ensures
        floor_of(Value::Missing) == Value::Missing,
        ceil_of(Value::Missing) == Value::Missing,
        round_of(q, "floor"@, Value::Missing) == Some(Value::Missing),
        entropy_value(q, Value::Missing) == Value::Missing,
        parse_int_of(q, Value::Missing, 16, false) == Some(Value::Missing),
        geohash_at(Value::Missing, Value::Int(0), 12) == Some(Value::Missing),
        distance_at(Value::Int(0), Value::Int(0), Value::Int(0), Value::Missing) == Some(
            Value::Missing,
        ),
{
    reveal_strlit("round");
    reveal_strlit("floor");
    reveal_with_fuel(opentide_semantics::value::one, 2);
    assert(number(Value::Missing) is None);
    assert(double(Value::Missing) == Value::Missing);
    assert(seq![Value::Missing][0] is Missing);
}

/// "geohash of no coordinates": a latitude of 91 is the vendor's answer, one of
/// 90 has a cell.
proof fn fact_a_latitude_past_the_pole_is_the_vendors()
    ensures
        geohash_at(Value::Int(91), Value::Int(0), 12) is None,
        geohash_at(Value::Int(90), Value::Int(180), 7) == Some(
            Value::Str(geohash_of(Value::Int(90), Value::Int(180), 7)),
        ),
        distance_at(Value::Int(91), Value::Int(0), Value::Int(0), Value::Int(0)) is None,
        distance_at(Value::Int(0), Value::Int(0), Value::Int(0), Value::Int(90)) == Some(
            Value::Real(distance_of(Value::Int(0), Value::Int(0), Value::Int(0), Value::Int(90))),
        ),
{
}

/// "shannonEntropy of the page's example" is of ASCII, so it is the entropy of
/// its characters.
proof fn fact_an_ascii_text_has_the_entropy_of_its_characters(q: Asked)
    ensures
        entropy_value(q, Value::Str(seq!['a', 'b', 'a', 'b'])) == Value::Real(
            entropy_of(seq!['a', 'b', 'a', 'b']),
        ),
{
}

} // verus!
