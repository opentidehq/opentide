//! The functions that are conditions: `isnum`, `isstr`, `isint`, `match`, `like`,
//! `cidrmatch` and `in`. Each gives `true`, `false`, or nothing where it is undecided.
//!
//! `searchmatch` and `lookup` are boxes.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::plain as parts;
#[cfg(verus_keep_ghost)]
use super::super::plain;
#[cfg(verus_keep_ghost)]
use super::super::values::{Made, Ty, as_number, as_text_of, written_text};
#[cfg(verus_keep_ghost)]
use super::lists::{beyond_ascii_case, finds, reads};
#[cfg(verus_keep_ghost)]
use super::{gone, items, made_bool, several, text_given, text_in};
#[cfg(verus_keep_ghost)]
use opentide_semantics::address::read_network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::fraction;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::in_network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Piece, digits_value, glob, leading, split};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

verus! {

/// Whether a name is one of this file's.
pub open spec fn is_one(name: Text) -> bool {
    ||| name == "isnum"@
    ||| name == "isstr"@
    ||| name == "isint"@
    ||| name == "match"@
    ||| name == "like"@
    ||| name == "cidrmatch"@
    ||| name == "in"@
}

/// A call of one of them.
pub(in crate::spl) open spec fn given(
    name: Text,
    args: Seq<Made>,
    written: Seq<parts::Expr>,
) -> Option<Made> {
    let n = args.len();
    if name == "isnum"@ && n == 1 {
        Some(is_number(args[0]))
    } else if name == "isstr"@ && n == 1 {
        Some(is_string(args[0]))
    } else if name == "isint"@ && n == 1 {
        is_whole(args[0])
    } else if name == "match"@ && n == 2 {
        match written_text(written[1]) {
            Some(pattern) => matched(args[0], pattern),
            None => None,
        }
    } else if name == "like"@ && n == 2 {
        match written_text(written[1]) {
            Some(pattern) => Some(like_holds(args[0], pattern)),
            None => None,
        }
    } else if name == "cidrmatch"@ && n == 2 {
        match written_text(written[0]) {
            Some(network) => in_net(network, args[1]),
            None => None,
        }
    } else if name == "in"@ && n >= 2 {
        Some(one_of(args[0], args.skip(1)))
    } else {
        None
    }
}

/// The three outcomes of a condition: nothing is "undecided".
pub open spec fn outcome(holds: bool) -> Made {
    made_bool(Value::Bool(holds))
}

/// A condition that is undecided.
pub open spec fn undecided() -> Made {
    made_bool(Value::Missing)
}

/// `isnum(x)`: "whether a field reads as a number; no text that a function made is
/// one, and no list". A field whose text is `Infinity`, `-Infinity` or `NaN` is one
/// too (Splunk).
pub open spec fn is_number(of: Made) -> Made {
    outcome(
        !gone(of) && !several(of) && (of.ty is Num || of.ty is Field && (as_number(of) is Some
            || as_text_of(of) == Some("Infinity"@) || as_text_of(of) == Some("-Infinity"@)
            || as_text_of(of) == Some("NaN"@))),
    )
}

/// `isstr(x)`: "whether a field has one value: a field that reads as a number is a
/// text too". No number that the search computes is one.
pub open spec fn is_string(of: Made) -> Made {
    outcome(!gone(of) && !several(of) && (of.ty is Str || of.ty is Field))
}

/// Digits with a sign or none.
pub open spec fn whole_written(s: Text) -> bool {
    let body = if s.len() > 0 && (s[0] == '+' || s[0] == '-') {
        s.skip(1)
    } else {
        s
    };
    body.len() > 0 && leading(body) == body.len()
}

/// `isint(x)`: "true for a field's text of digits with a sign or none, and for a whole
/// number the search computes; of another computed number it is a box". (A field of
/// `Infinity` or `-Infinity` is one too, Splunk.)
pub open spec fn is_whole(of: Made) -> Option<Made> {
    if gone(of) || several(of) || !(of.ty is Num || of.ty is Field) {
        Some(outcome(false))
    } else if of.ty is Num {
        if plain(of.v) is Int {
            Some(outcome(true))
        } else {
            None
        }
    } else {
        Some(
            outcome(
                match as_text_of(of) {
                    Some(s) => whole_written(s) || s == "Infinity"@ || s == "-Infinity"@,
                    None => false,
                },
            ),
        )
    }
}

/// Whether a test holds of the text of one of the values.
pub open spec fn one_holds(of: Made, holds: spec_fn(Text) -> bool) -> bool {
    exists|i: int| 0 <= i < items(of).len() && #[trigger] holds(text_in(items(of)[i]))
}

/// `match(x, pattern)`: whether the pattern is found in the value, "true for a list
/// when one value matches". Nothing is undecided.
pub open spec fn matched(of: Made, pattern: Text) -> Option<Made> {
    if !reads(pattern) || exists|i: int|
        0 <= i < items(of).len() && beyond_ascii_case(pattern, text_in(#[trigger] items(of)[i])) {
        None
    } else if gone(of) {
        Some(undecided())
    } else {
        Some(outcome(one_holds(of, |s: Text| finds(pattern, s))))
    }
}

/// The pieces of `like`'s pattern: `%` is any run, `_` one character, and every other
/// character, a backslash too, is itself. Splunk: `like("a_b","a\_b")` and
/// `like("a%b","a\%b")` are false, `like("aéc","a_c")` and `like("a\nc","a_c")` true.
/// So no pattern of `like` is left to a box.
pub open spec fn like_pieces(pattern: Text) -> Seq<Piece> {
    pattern.map_values(
        |c: char|
            if c == '%' {
                Piece::Run
            } else if c == '_' {
                Piece::One
            } else {
                Piece::Is(seq![c])
            },
    )
}

/// `like(x, pattern)`, and `x LIKE pattern`: the whole value, in exact case, "of any
/// value". Nothing is undecided.
pub(in crate::spl) open spec fn like_holds(of: Made, pattern: Text) -> Made {
    if gone(of) {
        undecided()
    } else {
        outcome(one_holds(of, |s: Text| glob(s, like_pieces(pattern))))
    }
}

// ---- Addresses
/// A part of an IPv4 address: one to three digits of at most 255, with zeros in front
/// or not (Splunk: `010.1.2.3`).
pub open spec fn octet(s: Text) -> bool {
    1 <= s.len() <= 3 && leading(s) == s.len() && digits_value(s) <= 255
}

/// The address a text writes, if it writes one; none where it is a box. An IPv6
/// address that ends in an IPv4 one is a box where the module does not read it.
pub open spec fn address(s: Text) -> Option<Option<(bool, nat)>> {
    if s.contains(':') {
        match read_network(s) {
            Some((six, n, None)) => Some(Some((six, n))),
            _ => if s.contains('.') {
                None
            } else {
                Some(None)
            },
        }
    } else {
        let p = split(s, "."@);
        if p.len() == 4 && octet(p[0]) && octet(p[1]) && octet(p[2]) && octet(p[3]) {
            Some(
                Some(
                    (
                        false,
                        digits_value(p[0]) * 0x100_0000 + digits_value(p[1]) * 0x1_0000
                            + digits_value(p[2]) * 0x100 + digits_value(p[3]),
                    ),
                ),
            )
        } else {
            Some(None)
        }
    }
}

/// `cidrmatch(network, ip)`. "A pattern without `/` matches nothing, and neither does
/// a field of several values", which is undecided, as nothing is (Splunk:
/// `isnull(cidrmatch("10.1.1.1", l))` is true). A network that the module does not
/// read is a box.
pub open spec fn in_net(network: Text, ip: Made) -> Option<Made> {
    if gone(ip) || several(ip) {
        Some(undecided())
    } else if !network.contains('/') {
        Some(outcome(false))
    } else if read_network(network) is None {
        None
    } else {
        match text_given(ip) {
            Some(s) => match address(s) {
                Some(Some((six, n))) => Some(
                    outcome(in_network(Value::Ip(six, n), Value::Str(network)) is True),
                ),
                Some(None) => Some(outcome(false)),
                None => None,
            },
            None => Some(outcome(false)),
        }
    }
}

// ---- in
/// Whether two numbers are one.
pub open spec fn same_number(a: Value, b: Value) -> bool {
    let ((n, d), (m, e)) = (fraction(a), fraction(b));
    n * e == m * d
}

/// Whether a value of the list has the text of `other`. It is a function of its own: where
/// `list` is bound by an `if`, the trigger would hold that `if`, and Z3 drops such a trigger.
pub open spec fn has_text_of(list: Made, other: Made) -> bool {
    exists|i: int|
        0 <= i < items(list).len() && as_text_of(other) == Some(text_in(#[trigger] items(list)[i]))
}

/// Whether `x` is the value `v` in `in`; none where one of them is nothing. A number
/// that the search computes or a field that reads as one is never a text that the
/// search writes (Splunk: `in("5", 5)` is false); two that read as numbers are
/// compared as numbers, else as texts.
pub open spec fn is_value(x: Made, v: Made) -> Option<bool> {
    if gone(x) || gone(v) {
        None
    } else if several(x) && several(v) {
        Some(
            items(x).map_values(|a: Value| text_in(a)) == items(v).map_values(
                |a: Value| text_in(a),
            ),
        )
    } else if several(x) || several(v) {
        let (list, other) = if several(x) {
            (x, v)
        } else {
            (v, x)
        };
        Some(!(other.ty is Num) && has_text_of(list, other))
    } else if x.ty is Num && v.ty is Str || x.ty is Str && v.ty is Num {
        Some(false)
    } else {
        match (as_number(x), as_number(v)) {
            (Some(a), Some(b)) => Some(same_number(a, b)),
            _ => match (as_text_of(x), as_text_of(v)) {
                (Some(a), Some(b)) => Some(a == b),
                _ => None,
            },
        }
    }
}

/// `in(x, v, ...)`: true where `x` is one of the values, undecided where it is none of
/// them and one comparison is undecided, else false.
///
/// Where a list is tested it answers as `x IN (v, ...)` does
/// ([`among`](super::super::values::operators::among)). Splunk, with `l` of b, a, b and
/// `m` of 1, 2, 3: `in(l,"b")` and `l IN ("b")` are true, `in(m,1)` and `m IN (1)` false,
/// `in(m,"1")` and `m IN ("1")` true, `in(l,l)` and `l IN (l)` true, `in(1,m)` and
/// `1 IN (m)` false, `in(l,"x",gone)` and `l IN ("x",gone)` undecided.
pub(in crate::spl) open spec fn one_of(x: Made, values: Seq<Made>) -> Made {
    if exists|i: int| 0 <= i < values.len() && is_value(x, #[trigger] values[i]) == Some(true) {
        outcome(true)
    } else if exists|i: int| 0 <= i < values.len() && is_value(x, #[trigger] values[i]) is None {
        undecided()
    } else {
        outcome(false)
    }
}

} // verus!
