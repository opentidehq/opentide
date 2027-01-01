//! JSON: the values it has, and their canonical text (specs/mir.md, "JSON
//! form").
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::address::ip_text;
#[cfg(verus_keep_ghost)]
use crate::text::{duration_text, int_text, time_text};
use crate::value::{Record, Text, Value};

verus! {

/// A JSON value.
pub ghost enum Json {
    /// `null`.
    Null,
    /// `true` or `false`.
    Bool(bool),
    /// A number "written without a fraction or exponent".
    Int(int),
    /// Any other number.
    Real(u64),
    /// A string.
    Str(Text),
    /// An array.
    List(Seq<Json>),
    /// An object, its members as they stand.
    Object(Seq<(Text, Json)>),
}

/// The digits of the shortest decimal number that is nearest to a double
/// above 0 and to no other, without a 0 at either end; `0` for 0.
/// For an infinity or no number at all, nothing is said of them.
pub uninterp spec fn shortest_digits(bits: u64) -> Text;

/// Where its decimal point stands, counted from the start of those digits: 1
/// for `1.5`, -2 for `0.0015`; 1 for 0.
pub uninterp spec fn shortest_point(bits: u64) -> int;

/// So many zeros.
pub open spec fn zeros(many: int) -> Text {
    Seq::new(many as nat, |i: int| '0')
}

/// Some digits with a point among them, as RFC 8785 lays them out: "a `real`
/// always with a fraction or an exponent (`1.0`)".
pub open spec fn laid_out(digits: Text, point: int) -> Text {
    let many = digits.len() as int;
    if many <= point <= 21 {
        digits + zeros(point - many) + seq!['.', '0']
    } else if 0 < point <= 21 {
        digits.take(point) + seq!['.'] + digits.skip(point)
    } else if -6 < point <= 0 {
        seq!['0', '.'] + zeros(-point) + digits
    } else {
        let first = if many > 1 {
            digits.take(1) + seq!['.'] + digits.skip(1)
        } else {
            digits
        };
        let sign = if point > 0 {
            '+'
        } else {
            '-'
        };
        let power = if point > 0 {
            point - 1
        } else {
            1 - point
        };
        first + seq!['e', sign] + crate::text::decimal(power as nat)
    }
}

/// A `real` in the canonical form. It "keeps its type and its value", so 0
/// keeps its sign too.
pub open spec fn real_json(bits: u64) -> Text {
    let digits = laid_out(shortest_digits(bits), shortest_point(bits));
    if bits >= 0x8000_0000_0000_0000 {
        seq!['-'] + digits
    } else {
        digits
    }
}

/// What makes the text of a double read back as that double: the digits are
/// digits, and the nearest double to the number is the one they are of.
pub open spec fn reads_back(bits: u64) -> bool {
    &&& shortest_digits(bits).len() > 0
    &&& forall|i: int|
        0 <= i < shortest_digits(bits).len() ==> '0' <= #[trigger] shortest_digits(bits)[i]
            && shortest_digits(bits)[i] <= '9'
    &&& shortest_digits(bits)[0] == '0' ==> shortest_digits(bits).len() == 1 && shortest_point(bits)
        == 1
    &&& crate::text::read_real(real_json(bits)) == bits
}

/// The hexadecimal digit of a number below 16.
pub open spec fn hex(n: int) -> char {
    if n < 10 {
        (48 + n) as u8 as char
    } else {
        (87 + n) as u8 as char
    }
}

/// A character inside a string, as RFC 8785 writes it.
pub open spec fn escaped(c: char) -> Text {
    if c == '"' {
        seq!['\\', '"']
    } else if c == '\\' {
        seq!['\\', '\\']
    } else if c == '\u{8}' {
        seq!['\\', 'b']
    } else if c == '\t' {
        seq!['\\', 't']
    } else if c == '\n' {
        seq!['\\', 'n']
    } else if c == '\u{c}' {
        seq!['\\', 'f']
    } else if c == '\r' {
        seq!['\\', 'r']
    } else if (c as u32) < 0x20 {
        seq!['\\', 'u', '0', '0', hex(c as int / 16), hex(c as int % 16)]
    } else {
        seq![c]
    }
}

/// A string.
pub open spec fn quoted(s: Text) -> Text {
    seq!['"'] + s.map_values(|c: char| escaped(c)).flatten() + seq!['"']
}

/// A JSON value's text, without white space, its members as they stand.
pub open spec fn json_text(j: Json) -> Text
    decreases j,
{
    match j {
        Json::Null => "null"@,
        Json::Bool(b) => if b {
            "true"@
        } else {
            "false"@
        },
        Json::Int(n) => int_text(n),
        Json::Real(r) => real_json(r),
        Json::Str(s) => quoted(s),
        Json::List(items) => seq!['['] + crate::text::joined(item_texts(items), seq![',']) + seq![
            ']',
        ],
        Json::Object(items) => seq!['{'] + crate::text::joined(member_texts(items), seq![','])
            + seq!['}'],
    }
}

/// The texts of some values.
pub open spec fn item_texts(items: Seq<Json>) -> Seq<Text>
    decreases items,
{
    Seq::new(
        items.len(),
        |i: int|
            if 0 <= i < items.len() {
                json_text(items[i])
            } else {
                Seq::empty()
            },
    )
}

/// The texts of some members, each a name, a `:` and a value.
pub open spec fn member_texts(items: Seq<(Text, Json)>) -> Seq<Text>
    decreases items,
{
    Seq::new(
        items.len(),
        |i: int|
            if 0 <= i < items.len() {
                quoted(items[i].0) + seq![':'] + json_text(items[i].1)
            } else {
                Seq::empty()
            },
    )
}

/// A value as JSON: a time, a duration and an address as their text.
pub open spec fn shown(v: Value) -> Json
    decreases v,
{
    match v {
        Value::Missing => Json::Null,
        Value::Bool(b) => Json::Bool(b),
        Value::Int(n) => Json::Int(n),
        Value::Real(r) => Json::Real(r),
        Value::Str(s) => Json::Str(s),
        Value::Time(n) => Json::Str(time_text(n)),
        Value::Duration(n) => Json::Str(duration_text(n)),
        Value::Ip(six, n) => Json::Str(ip_text(six, n)),
        Value::List(items) => Json::List(
            Seq::new(
                items.len(),
                |i: int|
                    if 0 <= i < items.len() {
                        shown(items[i])
                    } else {
                        Json::Null
                    },
            ),
        ),
        Value::Map(items) => Json::Object(
            Seq::new(
                items.len(),
                |i: int|
                    if 0 <= i < items.len() {
                        (items[i].0, shown(items[i].1))
                    } else {
                        (Seq::empty(), Json::Null)
                    },
            ),
        ),
    }
}

/// A whole number as a value: a `real` when it does not fit an `int`, as in a
/// text ([`crate::text::read_number`]).
pub open spec fn whole_value(n: int) -> Value {
    if crate::text::fits(n) {
        Value::Int(n)
    } else {
        match crate::number::nearest(n, 1) {
            Some(bits) => Value::Real(bits),
            None => Value::Missing,
        }
    }
}

/// A JSON value read as a value: `null` is `missing`, and the last of two
/// members with one name counts.
pub open spec fn value_of(j: Json) -> Value
    decreases j,
{
    match j {
        Json::Null => Value::Missing,
        Json::Bool(b) => Value::Bool(b),
        Json::Int(n) => whole_value(n),
        Json::Real(r) => Value::Real(r),
        Json::Str(s) => Value::Str(s),
        Json::List(items) => Value::List(
            Seq::new(
                items.len(),
                |i: int|
                    if 0 <= i < items.len() {
                        value_of(items[i])
                    } else {
                        Value::Missing
                    },
            ),
        ),
        Json::Object(items) => Value::Map(crate::value::over(Seq::empty(), entries(items))),
    }
}

/// Whether a JSON value is one that `parse_json` gives. It "fails on what […]
/// names a key twice in one object, or holds a number beyond the greatest
/// double"; a text writes no other `real` than a number
/// ([`crate::grammar::number`]).
#[verifier::opaque]
pub open spec fn parses(j: Json) -> bool
    decreases j,
{
    match j {
        Json::Int(n) => !(whole_value(n) is Missing),
        Json::List(of) => forall|i: int| 0 <= i < of.len() ==> parses(#[trigger] of[i]),
        Json::Object(of) => {
            &&& forall|i: int, k: int|
                0 <= i < k < of.len() ==> (#[trigger] of[i]).0 != (#[trigger] of[k]).0
            &&& forall|i: int| 0 <= i < of.len() ==> parses((#[trigger] of[i]).1)
        },
        _ => true,
    }
}

/// The members of an object as values with names.
pub open spec fn entries(items: Seq<(Text, Json)>) -> Record
    decreases items,
{
    Seq::new(
        items.len(),
        |i: int|
            if 0 <= i < items.len() {
                (items[i].0, value_of(items[i].1))
            } else {
                (Seq::empty(), Value::Missing)
            },
    )
}

/// "A `real` as the canonical form writes it, […] without a trailing `.0` […],
/// and a zero of either sign `0`."
pub open spec fn real_text(bits: u64) -> Text {
    let all = real_json(bits);
    let many = all.len() as int;
    if bits == 0x8000_0000_0000_0000 {
        "0"@
    } else if many > 2 && all[many - 2] == '.' && all[many - 1] == '0' {
        all.take(many - 2)
    } else {
        all
    }
}

/// A `real` in all its digits, without an exponent: those before the point of
/// its shortest decimal form, and those after it.
pub open spec fn real_halves(bits: u64) -> (Text, Text) {
    let (digits, point) = (shortest_digits(bits), shortest_point(bits));
    if point <= 0 {
        (seq!['0'], zeros(-point) + digits)
    } else if point < digits.len() {
        (digits.take(point), digits.skip(point))
    } else {
        (digits + zeros(point - digits.len()), Seq::empty())
    }
}

/// "**As text**, a `bool` is `true` or `false`; […] a map its JSON. A list of
/// several has no text." Nor has `missing`.
pub open spec fn as_text(v: Value) -> Option<Text> {
    match crate::value::one(v) {
        Value::Missing => None,
        Value::Bool(b) => Some(
            if b {
                "true"@
            } else {
                "false"@
            },
        ),
        Value::Int(n) => Some(int_text(n)),
        Value::Real(r) => Some(real_text(r)),
        Value::Str(s) => Some(s),
        Value::Time(n) => Some(time_text(n)),
        Value::Duration(n) => Some(duration_text(n)),
        Value::Ip(six, n) => Some(ip_text(six, n)),
        Value::List(_) => None,
        Value::Map(r) => Some(json_text(shown(Value::Map(r)))),
    }
}

} // verus!
