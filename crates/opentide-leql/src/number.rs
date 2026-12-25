//! Numbers, `timeslice` and `IP()` blocks, read from their text (leql-1.0, L4 to L6).
//!
//! Every digit run is read by `opentide_core::duration`'s proved reader (`decimal_u64`), and a
//! duration by its `elastic_seconds`, which refuses past `i64::MAX` seconds (Java's `long`).
//!
//! Proved with Verus, for every text:
//!
//! - [`integer`] is the number the text writes exactly when that fits an `i64`, else `None`: it
//!   never wraps.
//! - [`cidr`] is `Some` exactly for `a.b.c.d/n` with each octet at most 255 and `n` from 1 to
//!   32, whatever the digits, and then those numbers.
//! - [`timeslice`] is `Some` exactly for 1 to 200 intervals, or digits and one of `s`, `m`,
//!   `h`, `d` that the durations kernel reads as a positive duration within its bound, and then
//!   its seconds.

#[cfg(verus_keep_ghost)]
use opentide_core::duration::{dec, elastic_spec, is_digits};
use opentide_core::duration::{decimal_u64, elastic_seconds};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

/// What `timeslice(…)` asks for.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Timeslice {
    /// This many equal intervals.
    Intervals(u64),
    /// Intervals of this many seconds.
    Seconds(u128),
}

/// The most intervals `timeslice` takes (Rapid7: 1 to 200).
#[verus_verify]
pub const MAX_INTERVALS: u64 = 200;

/// The number the ASCII digits of `digits` write: no sign, `None` past `u64::MAX`.
#[verus_spec(r => ensures r == digits_spec(digits@))]
fn unsigned(digits: &str) -> Option<u64> {
    let mut probe = digits.chars();
    if let Some('+') = probe.next() {
        return None;
    }
    decimal_u64(digits)
}

/// The text before the first `separator` of `text`, and the text after it.
#[verus_spec(r =>
    ensures
        match r {
            Some((head, tail)) => split_spec(text@, separator) == Some((head@, tail@)),
            None => split_spec(text@, separator) is None,
        },
)]
fn split_first(text: &str, separator: char) -> Option<(String, &str)> {
    let mut chars = text.chars();
    let mut head = String::new();
    proof_decl! { let ghost t = text@; let ghost mut i: int = 0; }
    proof! {
        assert(t.skip(0) =~= t);
        assert(t.take(0) =~= Seq::<char>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == text@,
            0 <= i <= t.len(),
            chars.remaining() == t.skip(i),
            head@ == t.take(i),
            split_spec(t, separator) == prepend(t.take(i), split_spec(t.skip(i), separator)),
        decreases t.len() - i,
    ))]
    loop {
        let found = chars.next();
        #[expect(clippy::question_mark, reason = "the `else` arm carries a proof")]
        let Some(c) = found else {
            proof! { assert(t.skip(i).len() == 0); }
            return None;
        };
        proof! {
            assert(c == t[i]);
            assert(t.skip(i).drop_first() =~= t.skip(i + 1));
        }
        if c == separator {
            let tail = chars.as_str();
            proof! {
                assert(tail@ =~= t.skip(i + 1));
                assert(t.take(i) + Seq::<char>::empty() =~= t.take(i));
            }
            return Some((head, tail));
        }
        head.push(c);
        proof! {
            assert(t.take(i + 1) =~= t.take(i).push(c));
            lemma_prepend(t.take(i), c, split_spec(t.skip(i + 1), separator));
            i = i + 1;
        }
    }
}

/// The signed integer `text` writes, when it fits an `i64` (Java's `long`).
#[must_use]
#[expect(clippy::cast_possible_wrap, reason = "the value is at most i64::MAX")]
#[verus_spec(r => ensures r == integer_spec(text@))]
pub fn integer(text: &str) -> Option<i64> {
    let mut chars = text.chars();
    let first = chars.next();
    let (negative, rest) = match first {
        Some('-') => (true, chars.as_str()),
        Some('+') => (false, chars.as_str()),
        _ => (false, text),
    };
    proof! {
        assert(rest@ =~= if text@.len() > 0 && (text@[0] == '-' || text@[0] == '+') {
            text@.drop_first()
        } else {
            text@
        });
    }
    let value = unsigned(rest)?;
    if negative {
        if value <= 0x8000_0000_0000_0000 {
            #[expect(
                clippy::cast_possible_truncation,
                reason = "at most 2^63 in size, so the negation fits an i64"
            )]
            let negated = (-i128::from(value)) as i64;
            Some(negated)
        } else {
            None
        }
    } else if value <= 0x7fff_ffff_ffff_ffff {
        Some(value as i64)
    } else {
        None
    }
}

/// The number `text` writes when it is digits and at most `max`.
#[expect(
    clippy::cast_possible_truncation,
    reason = "the value is at most `max`, a u8"
)]
#[verus_spec(r => ensures r == at_most(text@, max))]
fn bounded(text: &str, max: u8) -> Option<u8> {
    let value = unsigned(text)?;
    if value <= u64::from(max) {
        Some(value as u8)
    } else {
        None
    }
}

/// The block `IP(a.b.c.d/n)` names: its four octets and its prefix.
#[must_use]
#[verus_spec(r =>
    ensures
        match r {
            Some((octets, prefix)) => cidr_spec(text@) == Some((octets@, prefix)),
            None => cidr_spec(text@) is None,
        },
)]
pub fn cidr(text: &str) -> Option<([u8; 4], u8)> {
    let (address, prefix) = split_first(text, '/')?;
    let (a, rest) = split_first(address.as_str(), '.')?;
    let (b, rest) = split_first(rest, '.')?;
    let (c, d) = split_first(rest, '.')?;
    let a = bounded(a.as_str(), 255)?;
    let b = bounded(b.as_str(), 255)?;
    let c = bounded(c.as_str(), 255)?;
    let d = bounded(d, 255)?;
    let prefix = bounded(prefix, 32)?;
    if prefix == 0 {
        return None;
    }
    let octets = [a, b, c, d];
    proof! { assert(octets@ =~= seq![a, b, c, d]); }
    Some((octets, prefix))
}

/// What `timeslice(…)` reads from `text`.
#[must_use]
#[expect(
    clippy::manual_range_contains,
    reason = "Verus has no specification of `RangeInclusive::contains`"
)]
#[verus_spec(r => ensures r == timeslice_spec(text@))]
pub fn timeslice(text: &str) -> Option<Timeslice> {
    let mut chars = text.chars();
    let mut last = '0';
    let mut others = 0u8;
    let mut any = false;
    proof_decl! { let ghost t = text@; let ghost mut i: int = 0; }
    proof! { assert(t.skip(0) =~= t); }
    // One pass: how many chars are not digits (counted to two), and the last char.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == text@,
            0 <= i <= t.len(),
            chars.remaining() == t.skip(i),
            any <==> i > 0,
            i > 0 ==> last == t[i - 1],
            others <= 2,
            others == 0 <==> forall|k: int| 0 <= k < i ==> is_digit(#[trigger] t[k]),
            others == 1 && i > 0 && !is_digit(t[i - 1]) <==> i > 0 && !is_digit(t[i - 1])
                && forall|k: int| 0 <= k < i - 1 ==> is_digit(#[trigger] t[k]),
        ensures
            i == t.len(),
        decreases t.len() - i,
    ))]
    loop {
        let found = chars.next();
        let Some(c) = found else {
            break;
        };
        proof! { assert(c == t[i]); }
        let other = c < '0' || c > '9';
        if other && others < 2 {
            others += 1;
        }
        last = c;
        any = true;
        proof! { i = i + 1; }
    }
    if !any {
        return None;
    }
    if others == 0 {
        proof! { assert(is_digits(t)); }
        let count = decimal_u64(text)?;
        return if count >= 1 && count <= MAX_INTERVALS {
            Some(Timeslice::Intervals(count))
        } else {
            None
        };
    }
    proof! { assert(!is_digits(t)); }
    let unit = last == 's' || last == 'm' || last == 'h' || last == 'd';
    let ends_other = last < '0' || last > '9';
    // Digits, then the unit: the one char that is not a digit is the last.
    proof! {
        if is_counted(t) {
            assert(t.drop_last().len() == t.len() - 1);
            assert forall|k: int| 0 <= k < t.len() - 1 implies is_digit(#[trigger] t[k]) by {
                assert(t[k] == t.drop_last()[k]);
            }
        }
    }
    if !unit || !ends_other || others != 1 || !counted(text) {
        return None;
    }
    let read = elastic_seconds(text, false);
    match read {
        Ok(seconds) => Some(Timeslice::Seconds(seconds)),
        Err(_) => None,
    }
}

/// Whether `text` is one or more digits and then one more char.
#[verus_spec(r => ensures r == is_counted(text@))]
fn counted(text: &str) -> bool {
    let mut chars = text.chars();
    let mut previous_digit = true;
    let mut all = true;
    let mut seen = 0u8;
    proof_decl! { let ghost t = text@; let ghost mut i: int = 0; }
    proof! { assert(t.skip(0) =~= t); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == text@,
            0 <= i <= t.len(),
            chars.remaining() == t.skip(i),
            seen == if i < 2 { i } else { 2 },
            i > 0 ==> previous_digit == is_digit(t[i - 1]),
            i == 0 ==> previous_digit,
            i == 0 ==> all,
            i > 0 ==> all == forall|k: int| 0 <= k < i - 1 ==> is_digit(#[trigger] t[k]),
        ensures
            i == t.len(),
        decreases t.len() - i,
    ))]
    loop {
        let found = chars.next();
        let Some(c) = found else {
            break;
        };
        proof! { assert(c == t[i]); }
        proof_decl! { let ghost was = all; }
        all = all && previous_digit;
        #[expect(
            clippy::manual_range_contains,
            reason = "Verus has no specification of `RangeInclusive::contains`"
        )]
        let digit = !(c < '0' || c > '9');
        previous_digit = digit;
        if seen < 2 {
            seen += 1;
        }
        proof! {
            assert(all == forall|k: int| 0 <= k < i ==> is_digit(#[trigger] t[k])) by {
                if i > 0 {
                    if all {
                        assert forall|k: int| 0 <= k < i implies is_digit(#[trigger] t[k]) by {
                            if k < i - 1 {
                                assert(was);
                            }
                        }
                    }
                    if forall|k: int| 0 <= k < i ==> is_digit(#[trigger] t[k]) {
                        assert(is_digit(t[i - 1]));
                    }
                }
            }
            i = i + 1;
        }
    }
    let r = seen == 2 && all;
    proof! {
        if t.len() >= 2 {
            let head = t.drop_last();
            assert forall|k: int| 0 <= k < t.len() - 1 implies #[trigger] head[k] == t[k] by {}
            if r {
                assert(is_digits(head)) by {
                    assert forall|k: int| 0 <= k < head.len() implies '0' <= #[trigger] head[k]
                        <= '9' by {
                        assert(is_digit(t[k]));
                    }
                }
            }
            if is_digits(head) {
                assert forall|k: int| 0 <= k < t.len() - 1 implies is_digit(#[trigger] t[k]) by {
                    assert(head[k] == t[k]);
                }
            }
        }
    }
    r
}

// The plain readers the code is proved against. Ghost only, erased from a normal build.
verus! {

/// An ASCII digit.
pub open spec fn is_digit(c: char) -> bool {
    '0' <= c <= '9'
}

/// The number a run of digits writes, when it fits a `u64`.
pub open spec fn digits_spec(s: Seq<char>) -> Option<u64> {
    if is_digits(s) && dec(s) <= u64::MAX {
        Some(dec(s) as u64)
    } else {
        None
    }
}

/// The signed integer `s` writes, when it fits an `i64`.
pub open spec fn integer_spec(s: Seq<char>) -> Option<i64> {
    let signed = s.len() > 0 && (s[0] == '-' || s[0] == '+');
    let digits = if signed {
        s.drop_first()
    } else {
        s
    };
    let negative = s.len() > 0 && s[0] == '-';
    match digits_spec(digits) {
        Some(v) => {
            let value = if negative {
                -(v as int)
            } else {
                v as int
            };
            if i64::MIN <= value <= i64::MAX {
                Some(value as i64)
            } else {
                None
            }
        },
        None => None,
    }
}

/// `s` before and after its first `c`.
pub open spec fn split_spec(s: Seq<char>, c: char) -> Option<(Seq<char>, Seq<char>)>
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else if s[0] == c {
        Some((Seq::empty(), s.drop_first()))
    } else {
        prepend(seq![s[0]], split_spec(s.drop_first(), c))
    }
}

/// `head` put before the first half of a split.
pub open spec fn prepend(head: Seq<char>, split: Option<(Seq<char>, Seq<char>)>) -> Option<
    (Seq<char>, Seq<char>),
> {
    match split {
        Some((a, b)) => Some((head + a, b)),
        None => None,
    }
}

/// The number `s` writes, when it is digits and at most `max`.
pub open spec fn at_most(s: Seq<char>, max: u8) -> Option<u8> {
    match digits_spec(s) {
        Some(v) => if v <= max as u64 {
            Some(v as u8)
        } else {
            None
        },
        None => None,
    }
}

/// `a.b.c.d/n`, read by its separators: the first `/`, then the three first `.` before it.
pub open spec fn cidr_spec(s: Seq<char>) -> Option<(Seq<u8>, u8)> {
    match split_spec(s, '/') {
        Some((address, prefix)) => match split_spec(address, '.') {
            Some((a, r1)) => match split_spec(r1, '.') {
                Some((b, r2)) => match split_spec(r2, '.') {
                    Some((c, d)) => match (
                        at_most(a, 255),
                        at_most(b, 255),
                        at_most(c, 255),
                        at_most(d, 255),
                        at_most(prefix, 32),
                    ) {
                        (Some(a), Some(b), Some(c), Some(d), Some(n)) => if n >= 1 {
                            Some((seq![a, b, c, d], n))
                        } else {
                            None
                        },
                        _ => None,
                    },
                    None => None,
                },
                None => None,
            },
            None => None,
        },
        None => None,
    }
}

/// Digits and then one more char.
pub open spec fn is_counted(s: Seq<char>) -> bool {
    s.len() >= 2 && is_digits(s.drop_last())
}

/// What `timeslice` reads.
pub open spec fn timeslice_spec(s: Seq<char>) -> Option<Timeslice> {
    if is_digits(s) {
        if 1 <= dec(s) <= MAX_INTERVALS {
            Some(Timeslice::Intervals(dec(s) as u64))
        } else {
            None
        }
    } else if is_counted(s) && (s.last() == 's' || s.last() == 'm' || s.last() == 'h' || s.last()
        == 'd') {
        match elastic_spec(s, false) {
            Ok(seconds) => Some(Timeslice::Seconds(seconds)),
            Err(_) => None,
        }
    } else {
        None
    }
}

proof fn lemma_prepend(head: Seq<char>, c: char, split: Option<(Seq<char>, Seq<char>)>)
    ensures
        prepend(head, prepend(seq![c], split)) == prepend(head.push(c), split),
{
    if let Some((a, b)) = split {
        assert(head + (seq![c] + a) =~= head.push(c) + a);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{Timeslice, cidr, integer, timeslice};

    #[test]
    fn integers_are_refused_past_a_long() {
        assert_eq!(integer("-9223372036854775808"), Some(i64::MIN));
        assert_eq!(integer("9223372036854775807"), Some(i64::MAX));
        assert_eq!(integer("+12"), Some(12));
        for text in [
            "9223372036854775808",
            "-9223372036854775809",
            "99999999999999999999999999",
            "",
            "-",
            "+-1",
            "-+1",
            "1.5",
            "1e3",
        ] {
            assert_eq!(integer(text), None, "{text}");
        }
    }

    #[test]
    fn blocks() {
        assert_eq!(cidr("10.0.0.0/8"), Some(([10, 0, 0, 0], 8)));
        assert_eq!(cidr("255.255.255.255/32"), Some(([255; 4], 32)));
        assert_eq!(cidr("001.2.3.4/01"), Some(([1, 2, 3, 4], 1)));
        for text in [
            "10.0.0.0/0",
            "10.0.0.0/33",
            "10.0.0.0",
            "10.0.0/8",
            "10.0.0.0.0/8",
            "256.0.0.0/8",
            "99999999999999999999999.0.0.0/8",
            "10.0.0.0/+8",
            "+1.0.0.0/8",
            "10.0.0.0/8/8",
            "fc00::/7",
            "",
        ] {
            assert_eq!(cidr(text), None, "{text}");
        }
    }

    #[test]
    fn timeslices() {
        assert_eq!(timeslice("1"), Some(Timeslice::Intervals(1)));
        assert_eq!(timeslice("200"), Some(Timeslice::Intervals(200)));
        assert_eq!(timeslice("30s"), Some(Timeslice::Seconds(30)));
        assert_eq!(timeslice("30m"), Some(Timeslice::Seconds(1_800)));
        assert_eq!(timeslice("2h"), Some(Timeslice::Seconds(7_200)));
        assert_eq!(timeslice("1d"), Some(Timeslice::Seconds(86_400)));
        assert_eq!(
            timeslice("9223372036854775807s"),
            Some(Timeslice::Seconds(9_223_372_036_854_775_807))
        );
        for text in [
            "0",
            "201",
            "0m",
            "30M",
            "5w",
            "1h30m",
            "m",
            "",
            "1.5h",
            "9223372036854775808s",
            "99999999999999999999999999d",
            "+5",
            "PT1H",
        ] {
            assert_eq!(timeslice(text), None, "{text}");
        }
    }
}
