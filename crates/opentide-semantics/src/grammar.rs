//! The JSON a text writes (RFC 8259), read from its start.
//!
//! Two things RFC 8259 leaves to a reader are settled: an object may name a
//! member twice, and both are kept here, for a module's form ([`crate::form`])
//! and `parse_json` ([`crate::json::parses`]) refuse it by them; and a `\u` escape that is half
//! of a surrogate pair writes no character, so its text is not JSON.

use vstd::prelude::*;

use crate::json::Json;
#[cfg(verus_keep_ghost)]
use crate::number::is_finite;
#[cfg(verus_keep_ghost)]
use crate::text::{digits_value, leading, read_real};
use crate::value::Text;

verus! {

/// What was read, and the text after it.
pub type Read<T> = Option<(T, Text)>;

/// The text from its first character that is not white space.
pub open spec fn unspaced(s: Text) -> Text
    decreases s.len(),
{
    if s.len() > 0 && (s[0] == ' ' || s[0] == '\t' || s[0] == '\n' || s[0] == '\r') {
        unspaced(s.skip(1))
    } else {
        s
    }
}

/// Whether a text starts with another.
pub open spec fn starts(s: Text, with: Text) -> bool {
    with.len() <= s.len() && s.take(with.len() as int) == with
}

/// A hexadecimal digit's number.
pub open spec fn hex_value(c: char) -> Option<nat> {
    if '0' <= c && c <= '9' {
        Some((c as nat - 48) as nat)
    } else if 'a' <= c && c <= 'f' {
        Some((c as nat - 87) as nat)
    } else if 'A' <= c && c <= 'F' {
        Some((c as nat - 55) as nat)
    } else {
        None
    }
}

/// The number four hexadecimal digits at the start of a text write.
pub open spec fn four(s: Text) -> Option<nat> {
    if s.len() < 4 {
        None
    } else {
        match (hex_value(s[0]), hex_value(s[1]), hex_value(s[2]), hex_value(s[3])) {
            (Some(a), Some(b), Some(c), Some(d)) => Some(4096 * a + 256 * b + 16 * c + d),
            _ => None,
        }
    }
}

/// The character an escape writes, and how long it is; `s` starts after the
/// `\`.
pub open spec fn escape(s: Text) -> Option<(char, nat)> {
    if s.len() == 0 {
        None
    } else if s[0] == '"' || s[0] == '\\' || s[0] == '/' {
        Some((s[0], 1))
    } else if s[0] == 'b' {
        Some(('\u{8}', 1))
    } else if s[0] == 'f' {
        Some(('\u{c}', 1))
    } else if s[0] == 'n' {
        Some(('\n', 1))
    } else if s[0] == 'r' {
        Some(('\r', 1))
    } else if s[0] == 't' {
        Some(('\t', 1))
    } else if s[0] == 'u' {
        match four(s.skip(1)) {
            None => None,
            Some(high) => if 0xd800 <= high < 0xdc00 {
                if starts(s.skip(5), seq!['\\', 'u']) {
                    match four(s.skip(7)) {
                        Some(low) if 0xdc00 <= low < 0xe000 => Some(
                            (
                                (0x10000 + 0x400 * (high - 0xd800) + (low - 0xdc00)) as u32 as char,
                                11,
                            ),
                        ),
                        _ => None,
                    }
                } else {
                    None
                }
            } else if 0xdc00 <= high < 0xe000 {
                None
            } else {
                Some((high as u32 as char, 5))
            },
        }
    } else {
        None
    }
}

/// The rest of a string, after its first `"`, up to and with its last.
pub open spec fn string_rest(s: Text) -> Read<Text>
    decreases s.len(),
{
    if s.len() == 0 || (s[0] as u32) < 0x20 {
        None
    } else if s[0] == '"' {
        Some((Seq::empty(), s.skip(1)))
    } else {
        let (c, long) = if s[0] == '\\' {
            match escape(s.skip(1)) {
                Some((c, long)) => (c, long + 1),
                None => (s[0], 0),
            }
        } else {
            (s[0], 1)
        };
        if long == 0 || long > s.len() {
            None
        } else {
            match string_rest(s.skip(long as int)) {
                Some((after, rest)) => Some((seq![c] + after, rest)),
                None => None,
            }
        }
    }
}

/// How long the exponent at the start of a text is; 0 for none.
pub open spec fn exponent(s: Text) -> nat {
    if s.len() > 0 && (s[0] == 'e' || s[0] == 'E') {
        let sign: nat = if s.len() > 1 && (s[1] == '+' || s[1] == '-') {
            2
        } else {
            1
        };
        let digits = leading(s.skip(sign as int));
        if digits > 0 {
            sign + digits
        } else {
            0
        }
    } else {
        0
    }
}

/// The number at the start of a text: "an `int` is written without a fraction
/// or exponent". One past every double is no number.
pub open spec fn number(s: Text) -> Read<Json> {
    let sign: nat = if s.len() > 0 && s[0] == '-' {
        1
    } else {
        0
    };
    let whole = leading(s.skip(sign as int));
    let point = (sign + whole) as nat;
    if whole == 0 || (whole > 1 && s[sign as int] == '0') {
        None
    } else {
        let decimals = if point < s.len() && s[point as int] == '.' {
            leading(s.skip(point as int + 1))
        } else {
            0
        };
        let after = if decimals > 0 {
            point + 1 + decimals
        } else {
            point
        };
        let long = after + exponent(s.skip(after as int));
        if long == point {
            let n = digits_value(s.subrange(sign as int, point as int)) as int;
            Some(
                (
                    Json::Int(
                        if sign == 1 {
                            -n
                        } else {
                            n
                        },
                    ),
                    s.skip(point as int),
                ),
            )
        } else {
            let bits = read_real(s.take(long as int));
            if is_finite(bits) {
                Some((Json::Real(bits), s.skip(long as int)))
            } else {
                None
            }
        }
    }
}

/// The value at the start of a text.
pub open spec fn value(s: Text) -> Read<Json>
    decreases s.len(), 2nat,
    via value_ends
{
    let s = unspaced(s);
    if s.len() == 0 {
        None
    } else if s[0] == '"' {
        match string_rest(s.skip(1)) {
            Some((text, rest)) => Some((Json::Str(text), rest)),
            None => None,
        }
    } else if s[0] == '[' {
        let inner = unspaced(s.skip(1));
        if starts(inner, seq![']']) {
            Some((Json::List(Seq::empty()), inner.skip(1)))
        } else if inner.len() < s.len() {
            match items(inner) {
                Some((all, rest)) => Some((Json::List(all), rest)),
                None => None,
            }
        } else {
            None
        }
    } else if s[0] == '{' {
        let inner = unspaced(s.skip(1));
        if starts(inner, seq!['}']) {
            Some((Json::Object(Seq::empty()), inner.skip(1)))
        } else if inner.len() < s.len() {
            match members(inner) {
                Some((all, rest)) => Some((Json::Object(all), rest)),
                None => None,
            }
        } else {
            None
        }
    } else if starts(s, "null"@) {
        Some((Json::Null, s.skip(4)))
    } else if starts(s, "true"@) {
        Some((Json::Bool(true), s.skip(4)))
    } else if starts(s, "false"@) {
        Some((Json::Bool(false), s.skip(5)))
    } else {
        number(s)
    }
}

/// What the end of a list needs.
#[via_fn]
proof fn value_ends(s: Text) {
    lemma_unspaced(s);
    if unspaced(s).len() > 0 {
        lemma_unspaced(unspaced(s).skip(1));
    }
}

/// Skipping white space makes a text no longer.
pub proof fn lemma_unspaced(s: Text)
    ensures
        unspaced(s).len() <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 && (s[0] == ' ' || s[0] == '\t' || s[0] == '\n' || s[0] == '\r') {
        lemma_unspaced(s.skip(1));
    }
}

/// One or more values with a `,` between them, and the `]`.
pub open spec fn items(s: Text) -> Read<Seq<Json>>
    decreases s.len(), 3nat,
{
    match value(s) {
        None => None,
        Some((first, rest)) => {
            let rest = unspaced(rest);
            if starts(rest, seq![']']) {
                Some((seq![first], rest.skip(1)))
            } else if starts(rest, seq![',']) && rest.len() <= s.len() {
                match items(rest.skip(1)) {
                    Some((others, rest)) => Some((seq![first] + others, rest)),
                    None => None,
                }
            } else {
                None
            }
        },
    }
}

/// One or more members with a `,` between them, and the `}`.
pub open spec fn members(s: Text) -> Read<Seq<(Text, Json)>>
    decreases s.len(), 3nat,
{
    let s1 = unspaced(s);
    if !starts(s1, seq!['"']) {
        None
    } else {
        match string_rest(s1.skip(1)) {
            None => None,
            Some((name, rest)) => {
                let rest = unspaced(rest);
                if !starts(rest, seq![':']) || rest.len() > s.len() {
                    None
                } else {
                    match value(rest.skip(1)) {
                        None => None,
                        Some((first, rest)) => {
                            let rest = unspaced(rest);
                            if starts(rest, seq!['}']) {
                                Some((seq![(name, first)], rest.skip(1)))
                            } else if starts(rest, seq![',']) && rest.len() <= s.len() {
                                match members(rest.skip(1)) {
                                    Some((others, rest)) => Some(
                                        (seq![(name, first)] + others, rest),
                                    ),
                                    None => None,
                                }
                            } else {
                                None
                            }
                        },
                    }
                }
            },
        }
    }
}

/// The JSON value a text writes, and nothing but white space after it; `None`
/// when it writes none.
pub open spec fn read_json(s: Text) -> Option<Json> {
    match value(s) {
        Some((j, rest)) if unspaced(rest).len() == 0 => Some(j),
        _ => None,
    }
}

/// The digits at the start of a text are within it.
proof fn lemma_leading(s: Text)
    ensures
        leading(s) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_leading(s.skip(1));
    }
}

/// A string ends after it starts.
proof fn lemma_string_rest(s: Text)
    ensures
        string_rest(s) matches Some((_, rest)) ==> rest.len() < s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        if s[0] == '\\' {
            if let Some((_, long)) = escape(s.skip(1)) {
                if long + 1 <= s.len() {
                    lemma_string_rest(s.skip(long as int + 1));
                }
            }
        } else {
            lemma_string_rest(s.skip(1));
        }
    }
}

/// An exponent is within its text.
proof fn lemma_exponent(s: Text)
    ensures
        exponent(s) <= s.len(),
{
    if s.len() > 0 {
        lemma_leading(s.skip(1));
        if s.len() > 1 {
            lemma_leading(s.skip(2));
        }
    }
}

/// A number ends after it starts.
proof fn lemma_number(s: Text)
    ensures
        number(s) matches Some((_, rest)) ==> rest.len() < s.len(),
{
    if s.len() > 0 {
        let sign: nat = if s[0] == '-' {
            1
        } else {
            0
        };
        lemma_leading(s.skip(sign as int));
        let point = (sign + leading(s.skip(sign as int))) as nat;
        assert(point <= s.len());
        let decimals = if point < s.len() && s[point as int] == '.' {
            leading(s.skip(point as int + 1))
        } else {
            0
        };
        if point < s.len() {
            lemma_leading(s.skip(point as int + 1));
        }
        let after = if decimals > 0 {
            point + 1 + decimals
        } else {
            point
        };
        assert(after <= s.len());
        lemma_exponent(s.skip(after as int));
    }
}

/// What is read is taken from the text: the rest is always shorter. So the
/// lengths that [`items`] and [`members`] compare to end refuse no text.
pub proof fn lemma_value(s: Text)
    ensures
        value(s) matches Some((_, rest)) ==> rest.len() < s.len(),
    decreases s.len(), 2nat,
{
    lemma_unspaced(s);
    let t = unspaced(s);
    if t.len() > 0 {
        lemma_unspaced(t.skip(1));
        lemma_string_rest(t.skip(1));
        lemma_number(t);
        lemma_items(unspaced(t.skip(1)));
        lemma_members(unspaced(t.skip(1)));
        reveal_strlit("null");
        reveal_strlit("true");
        reveal_strlit("false");
    }
}

/// The same for the values of a list.
pub proof fn lemma_items(s: Text)
    ensures
        items(s) matches Some((_, rest)) ==> rest.len() < s.len(),
    decreases s.len(), 3nat,
{
    lemma_value(s);
    if let Some((_, rest)) = value(s) {
        lemma_unspaced(rest);
        if unspaced(rest).len() > 0 {
            lemma_items(unspaced(rest).skip(1));
        }
    }
}

/// And for the members of an object.
pub proof fn lemma_members(s: Text)
    ensures
        members(s) matches Some((_, rest)) ==> rest.len() < s.len(),
    decreases s.len(), 3nat,
{
    lemma_unspaced(s);
    let t = unspaced(s);
    if t.len() > 0 {
        lemma_string_rest(t.skip(1));
        if let Some((_, rest)) = string_rest(t.skip(1)) {
            lemma_unspaced(rest);
            if unspaced(rest).len() > 0 {
                let after = unspaced(rest).skip(1);
                lemma_value(after);
                if let Some((_, rest)) = value(after) {
                    lemma_unspaced(rest);
                    if unspaced(rest).len() > 0 {
                        lemma_members(unspaced(rest).skip(1));
                    }
                }
            }
        }
    }
}

} // verus!
