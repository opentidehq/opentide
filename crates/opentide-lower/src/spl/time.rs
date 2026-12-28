//! Splunk's words for times: `-1d@d`, `now`, `1h`.

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::meaning::terms;
#[cfg(verus_keep_ghost)]
use super::times::{
    a_unit, counted, lemma_leading_is, lemma_one_digit, lemma_past, small, step_of,
};
use crate::form::{Constant, Duration, Term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, leading};
use vstd::prelude::*;

#[verus_verify]
const DAY: i64 = 86_400;

/// A unit, as a length where it always has one.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Unit {
    Seconds(i64),
    /// A day of the calendar, or seven.
    Days(i64),
    Month,
    Year,
}

#[verus_spec(r =>
    ensures
        match r {
            Some(by) => terms::unit(of@) == Some(step_of(by)) && a_unit(by),
            None => terms::unit(of@) is None,
        },
)]
fn unit(of: &str) -> Option<Unit> {
    if of == "s" || of == "sec" || of == "secs" || of == "second" || of == "seconds" {
        Some(Unit::Seconds(1))
    } else if of == "m" || of == "min" || of == "mins" || of == "minute" || of == "minutes" {
        Some(Unit::Seconds(60))
    } else if of == "h" || of == "hr" || of == "hrs" || of == "hour" || of == "hours" {
        Some(Unit::Seconds(3600))
    } else if of == "d" || of == "day" || of == "days" {
        Some(Unit::Days(1))
    } else if of == "w" || of == "week" || of == "weeks" {
        Some(Unit::Days(7))
    } else if of == "mon" || of == "month" || of == "months" {
        Some(Unit::Month)
    } else if of == "y" || of == "yr" || of == "yrs" || of == "year" || of == "years" {
        Some(Unit::Year)
    } else {
        None
    }
}

/// The characters of a text.
#[verus_spec(r =>
    ensures
        r@ == of@,
)]
fn characters(of: &str) -> Vec<char> {
    let mut out = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            out@ == of@.take(iter.index() as int),
    ))]
    for c in of.chars() {
        out.push(c);
        proof! { assert(out@ =~= of@.take(iter.index() as int + 1)); }
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    out
}

/// Some characters as a text, with `A` to `Z` small. A unit is of small ASCII letters, and no
/// other letter has one of those as its small letter but the Kelvin sign, `k`, which no unit
/// has: so this names the unit that all of Unicode's small letters would.
#[verus_spec(r =>
    requires
        from <= to <= of@.len(),
    ensures
        r@ == small(of@.subrange(from as int, to as int)),
)]
fn lowered(of: &[char], from: usize, to: usize) -> String {
    let mut out = String::new();
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= of@.len(),
            out@ == small(of@.subrange(from as int, i as int)),
        decreases to - i,
    ))]
    while i < to {
        out.push(of[i].to_ascii_lowercase());
        i += 1;
        proof! { assert(out@ =~= small(of@.subrange(from as int, i as int))); }
    }
    out
}

/// `15m`: how many, and of what.
#[verus_spec(r =>
    ensures
        match r {
            Some((many, by)) => {
                &&& many == counted(of@)
                &&& terms::unit(small(of@.skip(leading(of@) as int))) == Some(step_of(by))
                &&& a_unit(by)
            },
            None => counted(of@) > i64::MAX || terms::unit(
                small(of@.skip(leading(of@) as int)),
            ) is None,
        },
)]
fn amount(of: &str) -> Option<(i64, Unit)> {
    let of_chars = characters(of);
    let mut digits = 0;
    let mut many: i64 = 0;
    proof! { assert(of@.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            of_chars@ == of@,
            digits <= of@.len(),
            forall|i: int| 0 <= i < digits ==> vstd::std_specs::char::is_ascii_digit(#[trigger] of@[i]),
            many == digits_value(of@.take(digits as int)),
        decreases of@.len() - digits,
    ))]
    while digits < of_chars.len() && of_chars[digits].is_ascii_digit() {
        proof! { lemma_one_digit(of@, digits as int); }
        let digit = i64::from(of_chars[digits] as u32 - 48);
        let Some(shifted) = many.checked_mul(10) else {
            proof! { lemma_past(of@, digits as int); }
            return None;
        };
        let Some(next) = shifted.checked_add(digit) else {
            proof! { lemma_past(of@, digits as int); }
            return None;
        };
        many = next;
        digits += 1;
    }
    proof! { lemma_leading_is(of@, digits as int); }
    if digits == 0 {
        many = 1;
    }
    let rest = lowered(&of_chars, digits, of_chars.len());
    proof! { assert(of@.subrange(digits as int, of@.len() as int) =~= of@.skip(digits as int)); }
    Some((many, unit(&rest)?))
}

/// A length of time: `15m`, `1d`, or a number of seconds. A day is of the
/// calendar, which the second value says.
// unproved(pending #5244)
pub(super) fn span(of: &str) -> Option<(Duration, bool)> {
    if let Ok(seconds) = of.parse::<i64>() {
        return (seconds > 0).then(|| (Duration::seconds(seconds), false));
    }
    if !of.starts_with(|c: char| c.is_ascii_digit()) {
        return None;
    }
    match amount(of)? {
        (n @ 1.., Unit::Seconds(each)) => Some((Duration::seconds(n.checked_mul(each)?), false)),
        (n @ 1.., Unit::Days(each)) => Some((
            Duration::seconds(n.checked_mul(each)?.checked_mul(DAY)?),
            true,
        )),
        _ => None,
    }
}

impl Lowering<'_> {
    /// The start of the day, the month or the year a time is in, where the user
    /// is.
    // unproved(pending #5244)
    pub(super) fn day(&self, of: Term, format: &str) -> Term {
        let text = self.zoned(Term::call("format_time", vec![of]).with("format", format));
        self.zoned(Term::call("parse_time", vec![text]).with("format", "%Y-%m-%d"))
    }

    /// A time so many away, and cut down: `-1d@d`. `None` for what this does
    /// not read.
    // unproved(pending #5244)
    pub(super) fn relative(&mut self, from: Term, modifier: &str) -> Option<Term> {
        let mut at = from;
        let mut rest = modifier.trim();
        if rest.is_empty() {
            return None;
        }
        while !rest.is_empty() {
            let (sign, after) = rest.split_at_checked(1)?;
            let end = after.find(['+', '-', '@']).unwrap_or(after.len());
            let (part, next) = after.split_at(end);
            rest = next;
            at = match sign {
                "@" => match unit(&part.to_lowercase())? {
                    Unit::Seconds(each) => {
                        Term::call("bin", vec![at]).with("width", Duration::seconds(each))
                    }
                    Unit::Days(1) => self.day(at, "%Y-%m-%d"),
                    Unit::Month => self.day(at, "%Y-%m-01"),
                    Unit::Year => self.day(at, "%Y-01-01"),
                    Unit::Days(_) => return None,
                },
                "+" | "-" => {
                    let length = match amount(part)? {
                        (n, Unit::Seconds(each)) => n.checked_mul(each)?,
                        (n, Unit::Days(each)) => {
                            if self.zone.as_deref() != Some("UTC") {
                                self.clocks();
                            }
                            n.checked_mul(each)?.checked_mul(DAY)?
                        }
                        _ => return None,
                    };
                    let length = Term::constant(Constant::Duration(Duration::seconds(length)));
                    let way = if sign == "-" { "subtract" } else { "add" };
                    Term::call(way, vec![at, length])
                }
                _ => return None,
            };
        }
        Some(at)
    }

    fn clocks(&mut self) {
        self.note(
            "clock changes",
            0,
            "A day of `-1d` is one of the calendar where the user is: 23 or 25 hours when the \
             clocks change in it (measured over New York's change of November 2026). The module \
             has 24.",
        );
    }

    /// The time `earliest=` or `latest=` gives.
    // unproved(pending #5244)
    pub(super) fn moment(&mut self, of: &str) -> Option<Term> {
        // With a sign and no unit, it is so many seconds from now.
        let signed = of.strip_prefix(['+', '-']);
        if signed.is_some_and(|n| !n.is_empty() && n.bytes().all(|c| c.is_ascii_digit())) {
            return self.relative(Term::now(), &format!("{of}s"));
        }
        if let Ok(seconds) = of.parse::<i64>() {
            // `earliest=1` is the usual way to write "from the start".
            return seconds
                .checked_mul(1_000_000_000)
                .map(|at| Term::constant(Constant::Time(at)));
        }
        match of {
            "now" | "now()" => Some(Term::now()),
            _ => self.relative(Term::now(), of),
        }
    }
}

/// So many seconds.
pub(super) fn length(seconds: i64) -> Term {
    Term::constant(Constant::Duration(Duration::seconds(seconds)))
}

/// A number of seconds as a length of time.
pub(super) fn lasting(of: Term) -> Term {
    Term::call("cast", vec![of])
        .with("to", "duration")
        .with("unit", "1s")
}

/// `strftime`'s format in the module's letters: `None` where it has a letter
/// the module does not, or one Splunk was not asked about.
// unproved(pending #5244)
pub(super) fn format(of: &str) -> Option<String> {
    let mut out = String::new();
    let mut rest = of;
    while let Some(at) = rest.find('%') {
        out.push_str(rest.get(..at)?);
        let after = rest.get(at + 1..)?;
        let (letters, taken) = [
            ("3N", "%3f"),
            ("6N", "%6f"),
            ("9N", "%9f"),
            ("3Q", "%3f"),
            ("6Q", "%6f"),
            ("9Q", "%9f"),
            ("N", "%9f"),
            ("Q", "%3f"),
            ("f", "%6f"),
            ("F", "%Y-%m-%d"),
            ("T", "%H:%M:%S"),
            ("Y", "%Y"),
            ("m", "%m"),
            ("d", "%d"),
            ("H", "%H"),
            ("I", "%I"),
            ("M", "%M"),
            ("S", "%S"),
            ("p", "%p"),
            ("y", "%y"),
            ("j", "%j"),
            ("a", "%a"),
            ("A", "%A"),
            ("b", "%b"),
            ("B", "%B"),
            ("z", "%z"),
            ("%", "%%"),
        ]
        .into_iter()
        .find(|(letters, _)| after.starts_with(letters))?;
        out.push_str(taken);
        rest = after.get(letters.len()..)?;
    }
    out.push_str(rest);
    // A format of no letters has no word in a module.
    if out.is_empty() {
        return None;
    }
    Some(out)
}
