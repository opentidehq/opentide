//! What the lowering knows of a value beside its term, and how ES|QL reads the
//! texts and spans a query writes.
//!
//! What is proved is the name a column is stored under (`stored`). The rest is
//! tables of the vendor's words, and the texts it takes are the narrow ones
//! `opentide_mir` reads too.

use std::net::IpAddr;

use opentide_mir::spelled::{characters, part};
use opentide_mir::{Kind as Is, Value as Read, read_number};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::call_proof::read_ty;
#[cfg(verus_keep_ghost)]
use super::dates_proof::{
    format_piece, lemma_format_step, lemma_run_is, lemma_span_text_signed, quoted, signed_count,
};
#[cfg(verus_keep_ghost)]
use super::expr_proof::{lemma_read_digits, lemma_span_text_ends};
#[cfg(verus_keep_ghost)]
use super::fits::{
    calendar, column_in, const_of, digits_only, fits_64, int_of, number_says, refused,
    representable, signed_digits, text_of, with_type,
};
#[cfg(verus_keep_ghost)]
use super::meaning;
use super::same::lowered;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Term, under};
use crate::texts::number::{double, finite};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::trimmed_end;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, read_number as formal_read};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_space;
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
    #[verus_spec(r =>
        ensures
            r == read_ty(word@),
    )]
    pub fn read(word: &str) -> Self {
        proof! {
            reveal_strlit("boolean");
            reveal_strlit("integer");
            reveal_strlit("long");
            reveal_strlit("unsigned_long");
            reveal_strlit("double");
            reveal_strlit("keyword");
            reveal_strlit("date");
            reveal_strlit("duration");
            reveal_strlit("ip");
            reveal_strlit("version");
            reveal_strlit("dense_vector");
            reveal_strlit("summary");
        }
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
    )]
    pub(super) fn int(&self) -> Option<i64> {
        match self.term.as_constant()?.0.kind {
            Is::Int(n) => Some(n),
            _ => None,
        }
    }

    /// The number it is, where the query writes one.
    // unproved(library): the doubles that Verus has no arithmetic of.
    #[verus_verify(external_body)]
    pub fn number(&self) -> Option<f64> {
        match self.term.as_constant()?.0.kind {
            #[expect(clippy::cast_precision_loss, reason = "a base or a percentage")]
            Is::Int(n) => Some(n as f64),
            Is::Real(bits) => Some(f64::from_bits(bits)),
            _ => None,
        }
    }

    /// Whether the query writes it out.
    #[verus_verify]
    #[verus_spec(r =>
        ensures
            r == (const_of(self.term) is Some),
    )]
    pub(super) fn literal(&self) -> bool {
        self.term.as_constant().is_some()
    }

    /// The column it is.
    #[verus_spec(r =>
        ensures
            match r {
                Some(name) => column_in(self.term) == Some(name@),
                None => column_in(self.term) is None,
            },
    )]
    pub(super) fn column(&self) -> Option<&str> {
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

/// The number a query writes. An `unsigned_long` has none: a module has no
/// number for it.
#[verus_spec(r =>
    ensures
        match r {
            Some((of, ty)) => number_says(raw@, of, ty) && !refused(raw@),
            None => refused(raw@) && !(formal_read(raw@) matches Some(Value::Int(_))),
        },
)]
#[expect(clippy::manual_range_contains, reason = "the form the proof reads")]
pub fn number(raw: &str) -> Option<(Constant, Ty)> {
    match read_number(raw)? {
        Read::Int(n) => {
            let ty = if -0x8000_0000 <= n && n <= 0x7fff_ffff {
                Ty::Int
            } else {
                Ty::Long
            };
            Some((Constant::Int(n), ty))
        }
        Read::Real(bits) if !digits_and_signs(raw) && finite(bits) => {
            Some((Constant::Real(double(bits)), Ty::Double))
        }
        _ => None,
    }
}

/// Whether a text is digits, a `-` among them or not.
#[verus_spec(r =>
    ensures
        r == signed_digits(raw@),
)]
fn digits_and_signs(raw: &str) -> bool {
    let of = characters(raw);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            of@ == raw@,
            i <= of.len(),
            forall|j: int| 0 <= j < i ==> of@[j] == '-' || '0' <= #[trigger] of@[j] <= '9',
        decreases of.len() - i,
    ))]
    while i < of.len() {
        if !matches!(of[i], '0'..='9' | '-') {
            return false;
        }
        i += 1;
    }
    true
}

verus! {

/// The nanoseconds of a day.
pub exec const DAY: i64
    ensures
        DAY == 86_400_000_000_000,
{
    86_400_000_000_000
}

} // verus!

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

#[verus_verify]
impl Length {
    /// Its nanoseconds, where it always has as many.
    #[verus_spec(r =>
        ensures
            r == match self {
                Self::Fixed(of) => Some(of),
                Self::Days(n) => if fits_64(n * 86_400_000_000_000) {
                    Some((n * 86_400_000_000_000) as i64)
                } else {
                    None
                },
                Self::Months(_) => None,
            },
    )]
    pub(super) const fn fixed(self) -> Option<i64> {
        match self {
            Self::Fixed(of) => Some(of),
            Self::Days(n) => n.checked_mul(DAY),
            Self::Months(_) => None,
        }
    }
}

/// A number and a unit: `5 minutes`. The number is digits alone, and neither
/// has a blank around it; `negative` says that a `-` stood before it.
#[verus_spec(r =>
    ensures
        r matches Some(Length::Months(_)) ==> forall|many: int|
            calendar(#[trigger] meaning::span_parts(many, unit@)),
        r matches Some(Length::Fixed(n)) ==> meaning::span_parts(
            signed_count(negative, count@),
            unit@,
        ) == Some(meaning::Span::Clock(n as int)),
        r matches Some(Length::Days(n)) ==> meaning::span_parts(
            signed_count(negative, count@),
            unit@,
        ) == Some(meaning::Span::Days(n as int)),
        r is None && count@.len() > 0 && digits_only(count@) && representable(
            meaning::span_parts(signed_count(negative, count@), unit@),
        ) ==> meaning::span_parts(signed_count(negative, count@), unit@) is None,
        count@.len() > 0 && digits_only(count@) && representable(
            meaning::span_parts(signed_count(negative, count@), unit@),
        ) && calendar(meaning::span_parts(signed_count(negative, count@), unit@))
            ==> r matches Some(Length::Months(_)),
)]
#[expect(clippy::manual_let_else, reason = "the form the proof reads")]
#[expect(clippy::manual_map, reason = "the form the proof reads")]
pub(super) fn length(count: &str, unit: &str, negative: bool) -> Option<Length> {
    proof! {
        if count@.len() > 0 && digits_only(count@) {
            lemma_read_digits(count@);
        }
    }
    if !digits(count) {
        return None;
    }
    let n = match read_number(count) {
        Some(Read::Int(n)) => n,
        _ => return None,
    };
    proof! { assert(0 <= n); }
    let n = if negative { -n } else { n };
    let unit = lowered(unit);
    let unit = unit.as_str();
    if unit == "millisecond" || unit == "milliseconds" || unit == "ms" {
        times(n, 1_000_000)
    } else if unit == "second" || unit == "seconds" || unit == "sec" || unit == "s" {
        times(n, 1_000_000_000)
    } else if unit == "minute" || unit == "minutes" || unit == "min" || unit == "m" {
        times(n, 60_000_000_000)
    } else if unit == "hour" || unit == "hours" || unit == "h" {
        times(n, 3_600_000_000_000)
    } else if unit == "day" || unit == "days" || unit == "d" {
        Some(Length::Days(n))
    } else if unit == "week" || unit == "weeks" || unit == "w" {
        match n.checked_mul(7) {
            Some(of) => Some(Length::Days(of)),
            None => None,
        }
    } else if unit == "month" || unit == "months" || unit == "mo" {
        Some(Length::Months(n))
    } else if unit == "quarter" || unit == "quarters" || unit == "q" {
        match n.checked_mul(3) {
            Some(of) => Some(Length::Months(of)),
            None => None,
        }
    } else if unit == "year" || unit == "years" || unit == "yr" || unit == "y" {
        match n.checked_mul(12) {
            Some(of) => Some(Length::Months(of)),
            None => None,
        }
    } else {
        None
    }
}

/// So many of a unit, where the nanoseconds fit.
#[verus_spec(r =>
    ensures
        r == (if fits_64(n * each) {
            Some(Length::Fixed((n * each) as i64))
        } else {
            None
        }),
)]
#[expect(clippy::manual_map, reason = "the form the proof reads")]
fn times(n: i64, each: i64) -> Option<Length> {
    match n.checked_mul(each) {
        Some(of) => Some(Length::Fixed(of)),
        None => None,
    }
}

/// Whether a text is digits.
#[verus_spec(r =>
    ensures
        r == digits_only(raw@),
)]
#[expect(clippy::manual_is_ascii_check, reason = "the form the proof reads")]
fn digits(raw: &str) -> bool {
    let of = characters(raw);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            of@ == raw@,
            i <= of.len(),
            forall|j: int| 0 <= j < i ==> '0' <= #[trigger] of@[j] <= '9',
        decreases of.len() - i,
    ))]
    while i < of.len() {
        if !matches!(of[i], '0'..='9') {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether a character is white space.
// unproved(library): Unicode's `White_Space`.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == unicode_space(c),
)]
fn is_space(c: char) -> bool {
    c.is_whitespace()
}

/// A span in a text: `"5 minutes"`, `"-3 days"`, blanks around the number and
/// the unit, a `-` or a `+` before the number.
#[verus_spec(r =>
    ensures
        ({
            let of = meaning::span_text(text@);
            &&& r matches Some(Length::Months(_)) ==> calendar(of)
            &&& r matches Some(Length::Fixed(n)) ==> of == Some(meaning::Span::Clock(n as int))
            &&& r matches Some(Length::Days(n)) ==> of == Some(meaning::Span::Days(n as int))
            &&& representable(of) && r is None ==> of is None
            &&& representable(of) && calendar(of) ==> r matches Some(Length::Months(_))
        }),
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[expect(clippy::manual_is_ascii_check, reason = "the form the proof reads")]
pub(super) fn length_of(text: &str) -> Option<Length> {
    let of = characters(text);
    let mut end = of.len();
    proof! { assert(of@.take(end as int) =~= text@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            of@ == text@,
            end <= of.len(),
            trimmed_end(text@, |c: char| unicode_space(c)) == trimmed_end(
                of@.take(end as int),
                |c: char| unicode_space(c),
            ),
        decreases end,
    ))]
    while end > 0 && is_space(of[end - 1]) {
        proof! { assert(of@.take(end as int).drop_last() =~= of@.take(end - 1)); }
        end -= 1;
    }
    let mut start = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= end <= of.len(),
            forall|j: int| 0 <= j < start ==> unicode_space(#[trigger] of@[j]),
        decreases end - start,
    ))]
    while start < end && is_space(of[start]) {
        start += 1;
    }
    // A sign before the number.
    let negative = start < end && of[start] == '-';
    let from = if start < end && (of[start] == '-' || of[start] == '+') {
        start + 1
    } else {
        start
    };
    let mut cut = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= cut <= end <= of.len(),
            forall|j: int| from <= j < cut ==> '0' <= #[trigger] of@[j] <= '9',
        decreases end - cut,
    ))]
    while cut < end && matches!(of[cut], '0'..='9') {
        cut += 1;
    }
    let mut unit = cut;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            cut <= unit <= end <= of.len(),
            forall|j: int| cut <= j < unit ==> unicode_space(#[trigger] of@[j]),
        decreases end - unit,
    ))]
    while unit < end && is_space(of[unit]) {
        unit += 1;
    }
    let count = part(&of, from, cut);
    let unit_text = part(&of, unit, end);
    proof! {
        let s = of@.take(end as int);
        assert(forall|i: int| 0 <= i < start ==> unicode_space(#[trigger] s[i]));
        assert(forall|i: int| from <= i < cut ==> '0' <= #[trigger] s[i] <= '9');
        assert(forall|i: int| cut <= i < unit ==> unicode_space(#[trigger] s[i]));
        assert(start < s.len() ==> s[start as int] == of@[start as int]);
        assert(cut < s.len() ==> s[cut as int] == of@[cut as int]);
        assert(unit < s.len() ==> s[unit as int] == of@[unit as int]);
        lemma_span_text_signed(s, start as int, from as int, cut as int, unit as int);
        lemma_span_text_ends(text@);
        assert(trimmed_end(of@.take(end as int), |c: char| unicode_space(c)) == of@.take(end as int));
        assert(of@.take(end as int).len() > 0 ==> of@.take(end as int).last() == of@[end - 1]);
        assert(of@.take(end as int).subrange(from as int, cut as int) =~= count@);
        assert(of@.take(end as int).skip(unit as int) =~= unit_text@);
    }
    // No number is no span, and no unit is one that `length` does not know.
    if cut == from {
        return None;
    }
    length(&count, &unit_text, negative)
}

#[cfg(verus_keep_ghost)]
verus! {

/// The address that [`address`] makes of a text.
pub uninterp spec fn address_of(text: opentide_semantics::value::Text) -> Option<
    opentide_semantics::value::Text,
>;

} // verus!
/// The address a text is.
// unproved(library): std's parser and writer of addresses.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Some(own) => address_of(text@) == Some(own@),
            None => address_of(text@) is None,
        },
)]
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

/// Whether a text could be a version: `10`, `1.2.3`, and after `-` or `+`
/// anything. `2024-01-01` is one too, which a `version` orders by its numbers.
#[verus_spec(r =>
    ensures
        r == meaning::version_like(text@),
)]
pub fn version_like(text: &str) -> bool {
    let s = characters(text);
    let mut n: usize = 0;
    let mut doubled = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s@ == text@,
            n <= s.len(),
            forall|i: int| 0 <= i < n ==> (#[trigger] s@[i]) == '.' || ('0' <= s@[i] && s@[i] <= '9'),
            doubled == exists|i: int| 0 <= i && i + 2 <= n && #[trigger] s@.subrange(i, i + 2) == ".."@,
        decreases s.len() - n,
    ))]
    while n < s.len() && (s[n] == '.' || s[n].is_ascii_digit()) {
        proof_decl! { let ghost before = doubled; }
        if n > 0 && s[n] == '.' && s[n - 1] == '.' {
            doubled = true;
        }
        proof! {
            reveal_strlit("..");
            if n > 0 {
                let two = s@.subrange(n - 1, n + 1);
                assert(two == s@.subrange(n - 1, (n - 1) + 2));
                if s@[n as int] == '.' && s@[n - 1] == '.' {
                    assert(two =~= ".."@);
                } else {
                    assert(two[0] == s@[n - 1] && two[1] == s@[n as int]);
                }
            }
        }
        n += 1;
    }
    let r = n > 0
        && (n == s.len() || s[n] == '-' || s[n] == '+')
        && s[0] != '.'
        && s[n - 1] != '.'
        && !doubled;
    proof! { lemma_version_like(s@, n as int, r); }
    r
}

verus! {

/// The numbers of a version end at the first character that is neither a digit
/// nor a dot.
proof fn lemma_version_like(s: Seq<char>, n: int, r: bool)
    requires
        0 <= n <= s.len(),
        forall|i: int| 0 <= i < n ==> (#[trigger] s[i]) == '.' || ('0' <= s[i] && s[i] <= '9'),
        n < s.len() ==> !(s[n] == '.' || ('0' <= s[n] && s[n] <= '9')),
        r == (n > 0 && (n == s.len() || s[n] == '-' || s[n] == '+') && s[0] != '.' && s[n - 1]
            != '.' && !exists|i: int|
            0 <= i && i + 2 <= n && #[trigger] s.subrange(i, i + 2) == ".."@),
    ensures
        r == meaning::version_like(s),
{
    let own = s.take(n);
    assert forall|i: int| 0 <= i && i + 2 <= n implies #[trigger] own.subrange(i, i + 2)
        == s.subrange(i, i + 2) by {
        assert(own.subrange(i, i + 2) =~= s.subrange(i, i + 2));
    }
    if n > 0 {
        assert(meaning::dotted_numbers(own) == (s[0] != '.' && s[n - 1] != '.' && !exists|i: int|
            0 <= i && i + 2 <= n && #[trigger] s.subrange(i, i + 2) == ".."@)) by {
            if exists|i: int| 0 <= i && i + 2 <= n && #[trigger] s.subrange(i, i + 2) == ".."@ {
                let i = choose|i: int|
                    0 <= i && i + 2 <= n && #[trigger] s.subrange(i, i + 2) == ".."@;
                assert(own.subrange(i, i + 2) == ".."@);
            }
        }
    }
    if meaning::version_like(s) {
        let m = choose|m: int|
            0 < m <= s.len() && (m == s.len() || s[m] == '-' || s[m] == '+')
                && #[trigger] meaning::dotted_numbers(s.take(m));
        if m < n {
            assert(s[m] == '-' || s[m] == '+');
        }
        if m > n {
            assert(s.take(m)[n] == s[n]);
        }
        assert(m == n);
    }
}

} // verus!
/// A Java date format as the MIR writes one, where every letter has one.
/// Where the format has no quote, it is `meaning::module_format`'s, or none:
/// `meaning` has no word for what stands between quotes, and the lowering
/// reads it as the text it is. A `%` is no format here, where `meaning` says
/// it stands for itself.
#[verus_spec(r =>
    ensures
        r matches Some(g) ==> (!quoted(of@) ==> meaning::module_format(of@) == Some(g@)),
)]
#[expect(
    clippy::too_many_lines,
    clippy::many_single_char_names,
    reason = "one loop over the characters, with the names the proof reads"
)]
pub fn java_format(of: &str) -> Option<String> {
    let f = characters(of);
    let mut out = String::new();
    let mut i: usize = 0;
    proof! {
        assert(f@.skip(0) =~= f@);
        assert(Seq::<char>::empty() + meaning::module_format(f@)->0 =~= meaning::module_format(f@)->0);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= f.len(),
            f@ == of@,
            !quoted(of@) ==> meaning::module_format(of@) == match meaning::module_format(
                f@.skip(i as int),
            ) {
                Some(rest) => Some(out@ + rest),
                None => None,
            },
        decreases f.len() - i,
    ))]
    while i < f.len() {
        let c = f[i];
        if c == '\'' {
            proof! { assert(f@[i as int] == '\'' && quoted(of@)); }
            // A quoted text stands for itself.
            let mut j = i + 1;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i + 1 <= j <= f.len(),
                decreases f.len() - j,
            ))]
            while j < f.len() && f[j] != '\'' {
                j += 1;
            }
            if j >= f.len() || j == i + 1 {
                return None;
            }
            let mut k = i + 1;
            let mut literal = String::new();
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i + 1 <= k <= j < f.len(),
                    f@ == of@,
                decreases j - k,
            ))]
            while k < j {
                if f[k] == '%' {
                    return None;
                }
                literal.push(f[k]);
                k += 1;
            }
            out.push_str(literal.as_str());
            i = j + 1;
            proof! { assert(quoted(of@)); }
            continue;
        }
        let mut n: usize = 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= n,
                i + n <= f.len(),
                f@ == of@,
                f@[i as int] == c,
                forall|k: int| 0 <= k < n ==> #[trigger] f@[i + k] == c,
            decreases f.len() - i - n,
        ))]
        while i + n < f.len() && f[i + n] == c {
            n += 1;
        }
        proof! {
            let s = f@.skip(i as int);
            assert forall|k: int| 0 <= k < n implies #[trigger] s[k] == c by {
                assert(s[k] == f@[i + k]);
            }
            if (n as int) < s.len() {
                assert(s[n as int] == f@[i + n]);
            }
            lemma_run_is(s, c, n as nat);
            lemma_format_step(s);
            assert(s[0] == c);
            assert(s.skip(n as int) =~= f@.skip((i + n) as int));
        }
        proof_decl! {
            let ghost old_out = out@;
            let ghost s0 = f@.skip(i as int);
            let ghost old_i = i;
            let ghost mut piece: Seq<char> = Seq::empty();
        }
        proof! {
            reveal_strlit("%Y");
            reveal_strlit("%m");
            reveal_strlit("%d");
            reveal_strlit("%H");
            reveal_strlit("%M");
            reveal_strlit("%S");
            reveal_strlit("%3f");
        }
        if c == 'y' && n == 4 {
            out.push_str("%Y");
            proof! { piece = "%Y"@; }
        } else if c == 'M' && n == 2 {
            out.push_str("%m");
            proof! { piece = "%m"@; }
        } else if c == 'd' && n == 2 {
            out.push_str("%d");
            proof! { piece = "%d"@; }
        } else if c == 'H' && n == 2 {
            out.push_str("%H");
            proof! { piece = "%H"@; }
        } else if c == 'm' && n == 2 {
            out.push_str("%M");
            proof! { piece = "%M"@; }
        } else if c == 's' && n == 2 {
            out.push_str("%S");
            proof! { piece = "%S"@; }
        } else if c == 'S' && n == 3 {
            out.push_str("%3f");
            proof! { piece = "%3f"@; }
        } else if matches!(c, 'a'..='z' | 'A'..='Z' | '%' | '[' | ']' | '{' | '}' | '#') {
            return None;
        } else {
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    k <= n,
                    out@ == old_out + Seq::new(k as nat, |_i: int| c),
                decreases n - k,
            ))]
            while k < n {
                out.push(c);
                proof! {
                    assert(Seq::new((k + 1) as nat, |_i: int| c) =~= Seq::new(k as nat, |_i: int| c).push(c));
                }
                k += 1;
            }
            proof! {
                assert(Seq::new(n as nat, |_i: int| c) =~= s0.take(n as int)) by {
                    assert forall|k: int| 0 <= k < n implies Seq::new(n as nat, |_i: int| c)[k] == s0.take(n as int)[k] by {
                        assert(s0[k] == f@[old_i as int + k]);
                    }
                }
                piece = s0.take(n as int);
            }
        }
        proof! {
            assert(format_piece(s0, c, n as nat) == Some(piece));
            assert(out@ == old_out + piece);
        }
        i += n;
        proof! {
            match meaning::module_format(f@.skip(i as int)) {
                Some(rest) => {
                    assert(out@ + rest =~= old_out + (piece + rest));
                },
                None => {},
            }
        }
    }
    proof! {
        assert(f@.skip(f.len() as int) =~= Seq::<char>::empty());
        reveal_with_fuel(meaning::module_format, 2);
        assert(out@ + Seq::<char>::empty() =~= out@);
    }
    Some(out)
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
    use super::{is_space, *};

    #[test]
    fn a_constant_that_is_a_number_is_that_number() {
        let of = |is| crate::esql::expr::constant(is, Ty::Long).number();
        assert_eq!(of(crate::form::Constant::Int(3)), Some(3.0));
        assert_eq!(of(crate::form::Constant::Text("3".to_owned())), None);
    }

    #[test]
    fn a_blank_is_what_unicode_calls_white_space() {
        assert!(is_space(' ') && is_space('\u{a0}') && is_space('\u{3000}'));
        assert!(!is_space('\u{200b}') && !is_space('_'));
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
    fn a_format_of_other_letters_has_no_translation() {
        assert_eq!(
            java_format("yyyy-MM-dd'T'HH:mm:ss.SSS").as_deref(),
            Some("%Y-%m-%dT%H:%M:%S.%3f")
        );
        assert_eq!(java_format("E d MMM"), None);
        assert_eq!(java_format("yy"), None);
    }

    #[test]
    fn a_format_is_its_letters_in_runs_and_its_marks_as_they_are() {
        assert_eq!(java_format("").as_deref(), Some(""));
        assert_eq!(
            java_format("yyyy-MM-dd HH:mm:ss.SSS").as_deref(),
            Some("%Y-%m-%d %H:%M:%S.%3f")
        );
        assert_eq!(java_format("dd//MM__").as_deref(), Some("%d//%m__"));
        // A run of another length is no letter of the language.
        for no in [
            "yyy", "yyyyy", "M", "MMM", "ddd", "H", "mmm", "s", "SS", "SSSS",
        ] {
            assert_eq!(java_format(no), None, "{no}");
        }
        // The marks that a module reads differently, and a quote that is not closed.
        for no in [
            "%", "a%", "[", "]", "{", "}", "#", "'", "''", "'a", "'a%b'", "a",
        ] {
            assert_eq!(java_format(no), None, "{no}");
        }
        assert_eq!(java_format("'yyyy'MM").as_deref(), Some("yyyy%m"));
    }

    #[test]
    fn spans_have_every_spelling_of_their_units() {
        assert_eq!(length_of("5 minutes"), Some(Length::Fixed(300_000_000_000)));
        assert_eq!(length_of("5m"), length_of("5 min"));
        assert_eq!(length_of("1 week"), Some(Length::Days(7)));
        assert_eq!(length("1", "QUARTER", false), Some(Length::Months(3)));
        assert_eq!(length("1", "fortnight", false), None);
    }

    #[test]
    fn a_sign_before_the_number_of_a_span_in_a_text_is_its_sign() {
        assert_eq!(length_of("-3 days"), Some(Length::Days(-3)));
        assert_eq!(length_of("+3 days"), Some(Length::Days(3)));
        assert_eq!(
            length_of(" -2 hours "),
            Some(Length::Fixed(-7_200_000_000_000))
        );
        assert_eq!(
            length_of("+3 hours "),
            Some(Length::Fixed(10_800_000_000_000))
        );
        assert_eq!(length_of("-1 month"), Some(Length::Months(-1)));
        assert_eq!(length("3", "days", true), Some(Length::Days(-3)));
        assert_eq!(length_of("-0 days"), Some(Length::Days(0)));
        // A sign is no span without a number right after it.
        assert_eq!(length_of("-"), None);
        assert_eq!(length_of("- 3 days"), None);
        assert_eq!(length_of("--3 days"), None);
        assert_eq!(length_of("+-3 days"), None);
        assert_eq!(length_of("-3"), None);
    }
}
