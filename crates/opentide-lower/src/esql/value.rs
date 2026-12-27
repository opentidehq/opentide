//! What the lowering knows of a value beside its term, and how ES|QL reads the
//! texts and spans a query writes.
//!
//! What is proved is the name a column is stored under (`stored`). The rest is
//! tables of the vendor's words, and the texts it takes are the narrow ones
//! `opentide_mir` reads too.

use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};

use opentide_mir::{Kind as Is, Value as Known, as_text};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::fits::{int_of, number_says, refused, text_of, with_type};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Term, under};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::read_number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;

/// A type of the language, as far as a meaning depends on it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ty {
    /// The index mapping has it, and nobody gave that.
    Unknown,
    /// `null`.
    Null,
    /// `boolean`.
    Bool,
    /// `integer`, of 32 bits.
    Int,
    /// `long`, and `unsigned_long`.
    Long,
    /// `double`.
    Double,
    /// `keyword` and `text`.
    Text,
    /// `date` and `date_nanos`.
    Time,
    /// `time_duration`, and a period of days or weeks.
    Span,
    /// `ip`.
    Ip,
    /// `version`.
    Version,
    /// `dense_vector`: numbers that are compared as one value.
    Vector,
    /// `aggregate_metric_double`, `exponential_histogram` and `tdigest`: one
    /// value that stands for many, which the aggregates read.
    Summary,
    /// Any other.
    Other,
}

#[verus_verify]
impl Ty {
    /// The type a profile's row names.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn read(word: &str) -> Self {
        if word == "boolean" {
            Self::Bool
        } else if word == "integer" {
            Self::Int
        } else if word == "long" || word == "unsigned_long" {
            Self::Long
        } else if word == "double" {
            Self::Double
        } else if word == "keyword" {
            Self::Text
        } else if word == "date" {
            Self::Time
        } else if word == "duration" {
            Self::Span
        } else if word == "ip" {
            Self::Ip
        } else if word == "version" {
            Self::Version
        } else if word == "dense_vector" {
            Self::Vector
        } else if word == "summary" {
            Self::Summary
        } else {
            Self::Unknown
        }
    }

    /// The type a mapping gives a field.
    // unproved(pending #5242)
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn mapped(type_name: &str) -> Self {
        let is = type_name;
        if is == "boolean" {
            Self::Bool
        } else if is == "integer" || is == "short" || is == "byte" {
            Self::Int
        } else if is == "long" || is == "unsigned_long" {
            Self::Long
        } else if is == "double" || is == "float" || is == "half_float" || is == "scaled_float" {
            Self::Double
        } else if is == "keyword"
            || is == "constant_keyword"
            || is == "wildcard"
            || is == "text"
            || is == "match_only_text"
        {
            Self::Text
        } else if is == "date" {
            Self::Time
        } else if is == "date_nanos" {
            // It reads as another number than a date does.
            Self::Unknown
        } else if is == "ip" {
            Self::Ip
        } else if is == "version" {
            Self::Version
        } else if is == "dense_vector" {
            Self::Vector
        } else if is == "aggregate_metric_double"
            || is == "exponential_histogram"
            || is == "tdigest"
        {
            Self::Summary
        } else {
            Self::Other
        }
    }

    /// The type of a sum of two.
    #[verus_spec(r =>
        ensures
            r == with_type(self, other),
    )]
    pub const fn with(self, other: Self) -> Self {
        match (self, other) {
            (Self::Null, of) | (of, Self::Null) => of,
            (Self::Time, _) | (_, Self::Time) => Self::Time,
            (Self::Span, Self::Span) => Self::Span,
            (Self::Double, _) | (_, Self::Double) => Self::Double,
            (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
            (Self::Long, _) | (_, Self::Long) => Self::Long,
            _ => Self::Int,
        }
    }
}

/// A term, its type, and whether it is never a list.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub struct Val {
    /// The term.
    pub term: Term,
    /// Its type.
    pub ty: Ty,
    /// Whether it has one value at most, for certain.
    pub one: bool,
}

#[verus_verify]
impl Val {
    /// One of one value.
    #[verus_verify]
    #[verus_spec(r =>
        ensures
            r.term == term && r.ty == ty && r.one,
    )]
    pub fn one(term: Term, ty: Ty) -> Self {
        Self {
            term,
            ty,
            one: true,
        }
    }

    /// The same once more.
    #[verus_verify]
    #[verus_spec(r =>
        ensures
            r.ty == self.ty && r.one == self.one,
            r.term.formal() == self.term.formal(),
    )]
    pub fn again(&self) -> Self {
        Self {
            term: self.term.again(),
            ty: self.ty,
            one: self.one,
        }
    }

    /// The text it is, where the query writes one.
    #[verus_verify]
    #[verus_spec(r =>
        ensures
            r matches Some(s) ==> text_of(*self) == Some(s@),
            r is None ==> text_of(*self) is None,
    )]
    pub(super) fn text(&self) -> Option<&str> {
        match (self.ty, self.term.as_constant()?.0) {
            (Ty::Text, json) => match &json.kind {
                Is::Str(s) => Some(s.as_str()),
                _ => None,
            },
            _ => None,
        }
    }

    /// The whole number it is, where the query writes one.
    #[verus_verify]
    #[verus_spec(r =>
        ensures
            r matches Some(n) ==> int_of(*self) == Some(n as int),
            r is None ==> int_of(*self) is None,
    )]
    pub(super) fn int(&self) -> Option<i64> {
        match self.term.as_constant()?.0.kind {
            Is::Int(n) => Some(n),
            _ => None,
        }
    }

    /// The number it is, where the query writes one.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn number(&self) -> Option<f64> {
        match self.term.as_constant()?.0.kind {
            #[expect(clippy::cast_precision_loss, reason = "a base or a percentage")]
            Is::Int(n) => Some(n as f64),
            Is::Real(bits) => Some(f64::from_bits(bits)),
            _ => None,
        }
    }

    /// Whether the query writes it out.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn literal(&self) -> bool {
        self.term.as_constant().is_some()
    }

    /// The column it is.
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    pub fn column(&self) -> Option<&str> {
        match &under(self.term.draft(), "field")?.kind {
            Is::Str(name) => Some(name),
            _ => None,
        }
    }
}

verus! {

/// A name whose `$` is doubled, where it begins with one.
pub open spec fn doubled(name: Seq<char>) -> Seq<char> {
    if name.len() > 0 && name[0] == '$' {
        seq!['$'] + name
    } else {
        name
    }
}

} // verus!
/// The name a module has for a column of the query's: `$` is doubled.
#[verus_spec(r =>
    ensures
        r@ == doubled(name@),
)]
pub fn stored(name: &str) -> String {
    let mut out = String::new();
    if let Some('$') = name.chars().next() {
        out.push('$');
    }
    out.push_str(name);
    proof! { assert(out@ =~= doubled(name@)); }
    out
}

/// The number a query writes.
// unproved(library): `str::parse` reads the digits.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Some((of, ty)) => number_says(raw@, of, ty),
            None => refused(raw@) && !(read_number(raw@) matches Some(Value::Int(_))),
        },
)]
pub fn number(raw: &str) -> Option<(Constant, Ty)> {
    if let Ok(n) = raw.parse::<i64>() {
        let ty = if i32::try_from(n).is_ok() {
            Ty::Int
        } else {
            Ty::Long
        };
        return Some((Constant::Int(n), ty));
    }
    // An `unsigned_long`, which a module has no number for.
    if raw.bytes().all(|b| b.is_ascii_digit() || b == b'-') {
        return None;
    }
    let x: f64 = raw.parse().ok()?;
    x.is_finite().then_some((Constant::Real(x), Ty::Double))
}

/// The nanoseconds of a day.
pub const DAY: i64 = 86_400_000_000_000;

/// How long a span a query writes is.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Length {
    /// So many nanoseconds.
    Fixed(i64),
    /// So many days, which a calendar counts.
    Days(i64),
    /// So many months.
    Months(i64),
}

impl Length {
    /// Its nanoseconds, where it always has as many.
    pub const fn fixed(self) -> Option<i64> {
        match self {
            Self::Fixed(of) => Some(of),
            Self::Days(n) => n.checked_mul(DAY),
            Self::Months(_) => None,
        }
    }
}

/// A number and a unit: `5 minutes`.
pub fn length(count: &str, unit: &str) -> Option<Length> {
    let n: i64 = count.trim().parse().ok()?;
    let fixed = |each: i64| n.checked_mul(each).map(Length::Fixed);
    match unit.trim().to_ascii_lowercase().as_str() {
        "millisecond" | "milliseconds" | "ms" => fixed(1_000_000),
        "second" | "seconds" | "sec" | "s" => fixed(1_000_000_000),
        "minute" | "minutes" | "min" | "m" => fixed(60_000_000_000),
        "hour" | "hours" | "h" => fixed(3_600_000_000_000),
        "day" | "days" | "d" => Some(Length::Days(n)),
        "week" | "weeks" | "w" => n.checked_mul(7).map(Length::Days),
        "month" | "months" | "mo" => Some(Length::Months(n)),
        "quarter" | "quarters" | "q" => n.checked_mul(3).map(Length::Months),
        "year" | "years" | "yr" | "y" => n.checked_mul(12).map(Length::Months),
        _ => None,
    }
}

/// A span in a text: `"5 minutes"`.
pub fn length_of(text: &str) -> Option<Length> {
    let text = text.trim();
    let cut = text.find(|c: char| !c.is_ascii_digit())?;
    let (count, unit) = text.split_at(cut);
    length(count, unit)
}

/// The instant a text is by `strict_date_optional_time`: a date, or a part of
/// one, with or without a time and an offset.
pub fn instant(text: &str) -> Option<i64> {
    let (date, time) = match text.split_once('T') {
        Some((date, time)) => (date, Some(time)),
        None => (text, None),
    };
    let digits = |part: &str, width: usize| -> Option<i64> {
        (part.len() == width && part.bytes().all(|b| b.is_ascii_digit()))
            .then(|| part.parse().ok())
            .flatten()
    };
    let mut parts = date.split('-');
    let year = digits(parts.next()?, 4)?;
    let month = parts.next().map_or(Some(1), |p| digits(p, 2))?;
    let day = parts.next().map_or(Some(1), |p| digits(p, 2))?;
    let leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
    let last = match month {
        2 if leap => 29,
        2 => 28,
        4 | 6 | 9 | 11 => 30,
        1..=12 => 31,
        _ => return None,
    };
    if parts.next().is_some() || !(1..=last).contains(&day) {
        return None;
    }
    let mut at = days(year, month, day).checked_mul(DAY)?;
    let Some(time) = time.filter(|time| !time.is_empty()) else {
        return Some(at);
    };
    let (clock, offset) = match time.find(['Z', '+', '-']) {
        Some(cut) => time.split_at(cut),
        None => (time, ""),
    };
    let (clock, fraction) = clock.split_once(['.', ',']).unwrap_or((clock, "0"));
    let mut parts = clock.split(':');
    let hour = digits(parts.next()?, 2)?;
    let minute = parts.next().map_or(Some(0), |p| digits(p, 2))?;
    let second = parts.next().map_or(Some(0), |p| digits(p, 2))?;
    if parts.next().is_some() || hour > 23 || minute > 59 || second > 59 {
        return None;
    }
    if fraction.is_empty() || fraction.len() > 9 || !fraction.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let nanos: i64 = format!("{fraction:0<9}").parse().ok()?;
    at = at.checked_add((hour * 3600 + minute * 60 + second) * 1_000_000_000 + nanos)?;
    let away = match offset {
        "" | "Z" => 0,
        _ => {
            let away = offset.split_at(1).1;
            let mut seconds = 0;
            let (hours, minutes) = match away.split_once(':') {
                Some((h, rest)) => {
                    let (m, s) = rest.split_once(':').unwrap_or((rest, "0"));
                    seconds = if s == "0" { 0 } else { digits(s, 2)? };
                    (digits(h, 2)?, digits(m, 2)?)
                }
                None if away.len() == 4 => {
                    let away = digits(away, 4)?;
                    (away / 100, away % 100)
                }
                None => (digits(away, 2)?, 0),
            };
            let away = (hours * 3600 + minutes * 60 + seconds) * 1_000_000_000;
            if offset.starts_with('-') { -away } else { away }
        }
    };
    let at = at.checked_sub(away)?;
    // What a module cannot write as a time is no constant of one.
    as_text(&Known::Time(at)).map(|_| at)
}

/// The days from the epoch to a date of the Gregorian calendar.
const fn days(year: i64, month: i64, day: i64) -> i64 {
    let year = if month <= 2 { year - 1 } else { year };
    let era = year.div_euclid(400);
    let of_era = year - era * 400;
    let of_year = (153 * ((month + 9) % 12) + 2) / 5 + day - 1;
    era * 146_097 + of_era * 365 + of_era / 4 - of_era / 100 + of_year - 719_468
}

/// The address a text is.
pub fn address(text: &str) -> Option<String> {
    let found = text.parse::<IpAddr>().ok()?;
    Some(match found.to_canonical() {
        // An IPv4 address and the IPv6 one it maps to are one to the engine.
        own @ IpAddr::V4(_) if found.is_ipv6() => own.to_string(),
        _ => text.to_owned(),
    })
}

/// Whether a text is a network: `10.0.0.0/8`.
pub fn network(text: &str) -> bool {
    text.split_once('/').is_some_and(|(at, bits)| {
        address(at).is_some() && bits.parse::<u8>().is_ok_and(|bits| bits <= 128)
    })
}

/// Whether a network of IPv6 has every address of IPv4, each as the one it maps
/// to.
pub fn has_every_ipv4(text: &str) -> bool {
    let Some((at, bits)) = text.split_once('/') else {
        return false;
    };
    let (Ok(at), Ok(bits)) = (at.parse::<Ipv6Addr>(), bits.parse::<u32>()) else {
        return false;
    };
    let mapped = Ipv4Addr::UNSPECIFIED.to_ipv6_mapped().to_bits();
    bits <= 96 && (at.to_bits() ^ mapped).checked_shr(128 - bits).unwrap_or(0) == 0
}

/// Whether a text could be a version: `10`, `1.2.3`.
pub fn versioned(text: &str) -> bool {
    text.split('.')
        .all(|part| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit()))
}

/// A Java date format as the MIR writes one, where every letter has one.
pub fn java_format(of: &str) -> Option<String> {
    let mut out = String::new();
    let mut rest = of;
    while let Some(c) = rest.chars().next() {
        let run = rest.len() - rest.trim_start_matches(c).len();
        let (word, after_word) = rest.split_at(run);
        match word {
            "yyyy" => out.push_str("%Y"),
            "MM" => out.push_str("%m"),
            "dd" => out.push_str("%d"),
            "HH" => out.push_str("%H"),
            "mm" => out.push_str("%M"),
            "ss" => out.push_str("%S"),
            "SSS" => out.push_str("%3f"),
            _ if c == '\'' => {
                let (literal, after) = rest.strip_prefix(c)?.split_once('\'')?;
                if literal.is_empty() || literal.contains('%') {
                    return None;
                }
                out.push_str(literal);
                rest = after;
                continue;
            }
            _ if c.is_ascii_alphabetic() || "%[]{}#".contains(c) => return None,
            _ => out.push_str(word),
        }
        rest = after_word;
    }
    Some(out)
}

/// The texts a format of [`java_format`] reads, as a regular expression.
pub fn digits_of(format: &str) -> String {
    let mut out = String::new();
    let mut rest = format.chars();
    while let Some(c) = rest.next() {
        if c == '%' {
            out.push_str(match rest.next() {
                Some('Y') => "[0-9]{4}",
                Some('3') => {
                    rest.next();
                    "[0-9]{3}"
                }
                _ => "[0-9]{2}",
            });
        } else if c.is_alphanumeric() || " _\"',;:<>=@!~`&/-".contains(c) {
            out.push(c);
        } else {
            out.push('[');
            if "\\^".contains(c) {
                out.push('\\');
            }
            out.push(c);
            out.push(']');
        }
    }
    out
}

/// The text of a `GROK` pattern that needs no other, from Elasticsearch's own
/// library (`GET _ingest/processor/grok`).
fn library(name: &str) -> Option<&'static str> {
    const NUMBER: &str = r"(?<![0-9.+-])(?>[+-]?(?:(?:[0-9]+(?:\.[0-9]+)?)|(?:\.[0-9]+)))";
    Some(match name {
        "DATA" => ".*?",
        "GREEDYDATA" => ".*",
        "NOTSPACE" => r"\S+",
        "SPACE" => r"\s*",
        "WORD" => r"\b\w+\b",
        "INT" => r"(?:[+-]?(?:[0-9]+))",
        "NUMBER" | "BASE10NUM" => NUMBER,
        "POSINT" => r"\b(?:[1-9][0-9]*)\b",
        "NONNEGINT" => r"\b(?:[0-9]+)\b",
        "USERNAME" | "USER" => "[a-zA-Z0-9._-]+",
        _ => return None,
    })
}

/// A name a `GROK` pattern sets, the group that has it, and its type.
pub struct Group {
    /// The column.
    pub column: String,
    /// The group's name in [`Grok::pattern`].
    pub inner: String,
    /// What it is converted to.
    pub to: Option<&'static str>,
}

/// A `GROK` pattern with its library's written out.
pub struct Grok {
    /// The regular expression, whose groups have plain names.
    pub pattern: String,
    /// What each sets.
    pub groups: Vec<Group>,
}

/// A pattern with its `\w`, `\d` and `\s` written out: `GROK`'s have only ASCII,
/// though its `\b` knows every letter. `None` where it has another class by a
/// letter.
fn ascii(of: &str) -> Option<String> {
    const SPACE: &str = r" \t\n\x0b\f\r";
    let mut out = String::new();
    let mut inside = 0_usize;
    let mut rest = of.chars().peekable();
    while let Some(c) = rest.next() {
        match c {
            '\\' => match (rest.next()?, inside > 0) {
                ('w', false) => out.push_str("[0-9A-Za-z_]"),
                ('w', true) => out.push_str("0-9A-Za-z_"),
                ('W', false) => out.push_str("[^0-9A-Za-z_]"),
                ('d', false) => out.push_str("[0-9]"),
                ('d', true) => out.push_str("0-9"),
                ('D', false) => out.push_str("[^0-9]"),
                ('s', false) => out.push_str(&format!("[{SPACE}]")),
                ('s', true) => out.push_str(SPACE),
                ('S', false) => out.push_str(&format!("[^{SPACE}]")),
                (edge @ ('b' | 'B'), false) => {
                    out.push('\\');
                    out.push(edge);
                }
                (escaped, _) if !escaped.is_ascii_alphabetic() || "tnrfx".contains(escaped) => {
                    out.push('\\');
                    out.push(escaped);
                }
                _ => return None,
            },
            '[' => {
                inside += 1;
                out.push(c);
            }
            ']' => {
                inside = inside.saturating_sub(1);
                out.push(c);
            }
            _ => out.push(c),
        }
    }
    Some(out)
}

/// A `GROK` pattern as one regular expression. `None` where it uses a pattern
/// that [`library`] does not have, one name twice, or a group by its name.
pub fn grok(of: &str) -> Option<Grok> {
    let mut out = Grok {
        pattern: String::new(),
        groups: Vec::new(),
    };
    if of.contains("\\k<") || of.contains("\\g<") {
        return None;
    }
    let mut rest = of;
    loop {
        let library_at = rest.find("%{");
        let group_at = rest
            .match_indices("(?<")
            .map(|(at, _)| at)
            .find(|at| !rest.split_at(at + 3).1.starts_with(['=', '!']));
        let (at, own) = match (library_at, group_at) {
            (Some(a), Some(b)) if b < a => (b, true),
            (Some(a), _) => (a, false),
            (None, Some(b)) => (b, true),
            (None, None) => break,
        };
        // An escaped bracket opens nothing.
        let (before, found) = rest.split_at(at);
        if before.ends_with('\\') {
            return None;
        }
        out.pattern.push_str(&ascii(before)?);
        let mut name = |column: &str, to: Option<&'static str>| -> Option<String> {
            if out.groups.iter().any(|g| g.column == column) || column.is_empty() {
                return None;
            }
            let group = format!("g{}", out.groups.len() + 1);
            out.groups.push(Group {
                column: column.to_owned(),
                inner: group.clone(),
                to,
            });
            Some(group)
        };
        if own {
            let (column, after) = found.strip_prefix("(?<")?.split_once('>')?;
            let group = name(column, None)?;
            out.pattern.push_str(&format!("(?<{group}>"));
            rest = after;
        } else {
            let (inner, after) = found.strip_prefix("%{")?.split_once('}')?;
            let mut parts = inner.split(':');
            let text = ascii(library(parts.next()?)?)?;
            let column = parts.next();
            let to = match parts.next() {
                None => None,
                Some("int") => Some("int"),
                Some("float") => Some("real"),
                Some(_) => return None,
            };
            if parts.next().is_some() {
                return None;
            }
            match column {
                None => out.pattern.push_str(&format!("(?:{text})")),
                Some(column) => {
                    let group = name(column, to)?;
                    out.pattern.push_str(&format!("(?<{group}>{text})"));
                }
            }
            rest = after;
        }
    }
    out.pattern.push_str(&ascii(rest)?);
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_instant_is_read_as_elasticsearch_reads_it() {
        let second = 1_000_000_000;
        assert_eq!(instant("1970"), Some(0));
        assert_eq!(instant("1970-02"), Some(31 * DAY));
        assert_eq!(instant("2024-03-06"), Some(1_709_683_200 * second));
        assert_eq!(
            instant("2024-03-06T10:17:36.123+01:00"),
            Some(1_709_716_656_123_000_000)
        );
        let hour = instant("2024-03-06T09:00:00.5Z");
        assert_eq!(instant("2024-03-06T10:00:00,5+0100"), hour);
        assert_eq!(instant("2024-03-06T"), instant("2024-03-06"));
        assert_eq!(instant("2024-02-29"), Some(1_709_164_800 * second));
        for no in [
            "2024-03-06 10:17:36",
            "now-1d",
            "24-03-06",
            "2023-02-29",
            "2024-13",
            "2024-03-06T24:00",
            "1709720256",
            "",
        ] {
            assert_eq!(instant(no), None, "{no}");
        }
    }

    #[test]
    fn a_grok_pattern_is_one_expression_with_plain_groups() {
        let it = grok("%{WORD:user.name}: (?<n>[0-9]+) %{INT:x:int}%{SPACE}$").unwrap();
        assert_eq!(
            it.pattern,
            r"(?<g1>\b[0-9A-Za-z_]+\b): (?<g2>[0-9]+) (?<g3>(?:[+-]?(?:[0-9]+)))(?:[ \t\n\x0b\f\r]*)$"
        );
        let names: Vec<_> = it.groups.iter().map(|g| g.column.as_str()).collect();
        assert_eq!(names, ["user.name", "n", "x"]);
        assert!(grok("%{IP:a}").is_none(), "its text needs others");
        assert!(grok("%{WORD:a} %{WORD:a}").is_none(), "a list of both");
        assert_eq!(grok("(?<=a)b(?<!c)").unwrap().pattern, "(?<=a)b(?<!c)");
    }

    #[test]
    fn a_network_has_ipv4_where_it_has_the_addresses_it_maps_to() {
        for (network, all) in [
            ("::/0", true),
            ("::/80", true),
            ("::/81", false),
            ("::/90", false),
            ("::ffff:0:0/96", true),
            ("fe80::/10", false),
            ("10.0.0.0/8", false),
        ] {
            assert_eq!(has_every_ipv4(network), all, "{network}");
        }
    }

    #[test]
    fn a_format_of_other_letters_has_no_translation() {
        assert_eq!(
            java_format("yyyy-MM-dd'T'HH:mm:ss.SSS").as_deref(),
            Some("%Y-%m-%dT%H:%M:%S.%3f")
        );
        assert_eq!(java_format("E d MMM"), None);
        assert_eq!(java_format("yy"), None);
    }

    #[test]
    fn spans_have_every_spelling_of_their_units() {
        assert_eq!(length_of("5 minutes"), Some(Length::Fixed(300_000_000_000)));
        assert_eq!(length_of("5m"), length_of("5 min"));
        assert_eq!(length_of("1 week"), Some(Length::Days(7)));
        assert_eq!(length("1", "QUARTER"), Some(Length::Months(3)));
        assert_eq!(length("1", "fortnight"), None);
    }
}
