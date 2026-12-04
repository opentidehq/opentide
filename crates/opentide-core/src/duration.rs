//! Elastic Security durations: what the Elastic block's `duration`
//! constraint accepts, in seconds ([`duration_seconds`]).
//!
//! One grammar for both engines: opentide-schema's `elastic_rule_shape` (the
//! CLI's model) and opentide-analysis's `tide::duration_millis` (the language server's
//! maxspan advisories) call [`duration_seconds`].
//!
//! A duration is shorthand, one or more of `<n>d`, `<n>h`, `<n>m`, `<n>s` in
//! that order (`5m`, `1h10m`, `1d2h`), or ISO 8601 with days and a time part
//! (`PT1H`, `P14D`, `P1DT2H`). Digits are ASCII only: Kibana refuses others.
//! Zero is refused unless the caller allows it (`lookback: 0m`).
//!
//! [`Iso8601`] is the other grammar: ISO 8601 durations with the options a
//! platform takes (weeks, any case, the shorthand, a longest value).
//! [`SENTINEL`] is Sentinel's, the one `validate` (opentide-schema's
//! `check_duration`) and deploy (opentide-compile's `sentinel_seconds`) both
//! read (#1934).
//!
//! Proved with Verus (#2607, `.agents/skills/verus/SKILL.md`), for every text:
//! [`duration_seconds`] is the saturating fold of the parts the pattern
//! captures (`duration_spec`), which equals `((d·24+h)·60+m)·60+s` whenever
//! that fits a `u128` (`lemma_fold_exact`) and is monotone in each part
//! (`lemma_fold_monotone`); [`elastic_seconds`] never returns more than
//! [`ELASTIC_MAX_SECONDS`] and refuses what is longer, and [`elastic_window`]
//! is their exact sum below it; [`Iso8601::seconds`] never returns more than
//! the grammar's `max_seconds`, and none of them can overflow or panic
//! (`cargo xtask verify`). The pattern's captures are trusted (`captures`,
//! docs/internal/proofs.md). A normal build erases the specs and proofs.

use std::sync::OnceLock;

use regex::Regex;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

#[expect(
    clippy::expect_used,
    reason = "regex literals, tested by `shorthand_and_iso`"
)]
fn patterns() -> &'static (Regex, Regex) {
    static PATTERNS: OnceLock<(Regex, Regex)> = OnceLock::new();
    PATTERNS.get_or_init(|| {
        (
            Regex::new(r"^(?:([0-9]+)d)?(?:([0-9]+)h)?(?:([0-9]+)m)?(?:([0-9]+)s)?$")
                .expect("a valid pattern"),
            // A `T` must be followed by a digit (`PT` alone is not a
            // duration): checked by `iso_time_part_ok`, as the regex crate
            // has no look-ahead.
            Regex::new(r"^P(?:([0-9]+)D)?(?:T(?:([0-9]+)H)?(?:([0-9]+)M)?(?:([0-9]+)S)?)?$")
                .expect("a valid pattern"),
        )
    })
}

/// Whether a `T` (the time part) is followed by a digit: `PT` and `P1DT`
/// are not durations.
fn iso_time_part_ok(value: &str) -> bool {
    value
        .split_once('T')
        .is_none_or(|(_, time)| time.starts_with(|ch: char| ch.is_ascii_digit()))
}

/// The digits of the days, hours, minutes and seconds a duration writes
/// (`None` for a part it leaves out).
type Captured<'a> = (
    Option<&'a str>,
    Option<&'a str>,
    Option<&'a str>,
    Option<&'a str>,
);

verus! {

/// Why a value is not a duration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DurationError {
    /// Not one of the two forms.
    Format,
    /// Zero, where zero is not allowed.
    NotPositive,
    /// Longer than [`ELASTIC_MAX_SECONDS`]: only [`elastic_seconds`] refuses
    /// it.
    TooLong,
}

/// The longest Elastic duration opentide sends, in seconds: `i64::MAX`, the
/// largest JSON integer the payload writes (`suppression.duration.value`;
/// Elasticsearch's `long`). [`duration_seconds`] reads any number of digits
/// and saturates at `u128::MAX`; past this bound a value is refused, by
/// `validate` (the block's `duration` code) and by deploy's compiler
/// ([`elastic_seconds`]), rather than written into the payload as a saturated
/// number (#1982). Within it, every number deploy writes (`from` is `interval`
/// plus `lookback`, [`elastic_window`]) is exact.
pub const ELASTIC_MAX_SECONDS: u128 = 0x7fff_ffff_ffff_ffff;

/// The parts the duration patterns capture from `value` (days, hours, minutes,
/// seconds: each the digits it writes, or `None` for a part left out), or
/// `None` when it is in neither form. What the regular expressions match is
/// not modelled: `captures` is trusted to give it.
pub uninterp spec fn captured(value: Seq<char>) -> Option<
    (Option<Seq<char>>, Option<Seq<char>>, Option<Seq<char>>, Option<Seq<char>>),
>;

/// A run of one or more ASCII digits.
pub open spec fn is_digits(s: Seq<char>) -> bool {
    s.len() > 0 && forall|i: int| 0 <= i < s.len() ==> '0' <= #[trigger] s[i] <= '9'
}

/// A part the pattern captures: left out, or a run of digits.
pub open spec fn digit_part(part: Option<Seq<char>>) -> bool {
    part matches Some(s) ==> is_digits(s)
}

/// The number the digits `s` write.
pub open spec fn dec(s: Seq<char>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        dec(s.drop_last()) * 10 + (s.last() as nat - '0' as nat) as nat
    }
}

/// `x`, or `u128::MAX` past it: a saturated number.
pub open spec fn clamp(x: int) -> u128 {
    if x > u128::MAX {
        u128::MAX
    } else if x < 0 {
        0
    } else {
        x as u128
    }
}

/// A part's value: its digits' number, saturated (`0` when left out).
pub open spec fn part_value(part: Option<Seq<char>>) -> u128 {
    match part {
        Some(s) => clamp(dec(s) as int),
        None => 0,
    }
}

/// The saturating fold of days, hours, minutes and seconds into seconds:
/// each product and sum saturates at `u128::MAX`.
pub open spec fn fold(d: u128, h: u128, m: u128, s: u128) -> u128 {
    clamp(
        clamp(clamp(clamp(clamp(clamp(d * 24) + h) * 60) + m) * 60) + s,
    )
}

/// What [`duration_seconds`] returns for `value`.
pub open spec fn duration_spec(value: Seq<char>, allow_zero: bool) -> Result<u128, DurationError> {
    match captured(value) {
        None => Err(DurationError::Format),
        Some((d, h, m, s)) => {
            let total = fold(part_value(d), part_value(h), part_value(m), part_value(s));
            if total == 0 && !allow_zero {
                Err(DurationError::NotPositive)
            } else {
                Ok(total)
            }
        },
    }
}

/// The fold is the exact number of seconds whenever that fits a `u128`.
pub proof fn lemma_fold_exact(d: u128, h: u128, m: u128, s: u128)
    requires
        ((d * 24 + h) * 60 + m) * 60 + s <= u128::MAX,
    ensures
        fold(d, h, m, s) == ((d * 24 + h) * 60 + m) * 60 + s,
{
}

/// The fold is monotone in each part.
pub proof fn lemma_fold_monotone(
    d: u128,
    h: u128,
    m: u128,
    s: u128,
    d2: u128,
    h2: u128,
    m2: u128,
    s2: u128,
)
    requires
        d <= d2,
        h <= h2,
        m <= m2,
        s <= s2,
    ensures
        fold(d, h, m, s) <= fold(d2, h2, m2, s2),
{
    assert(clamp(d * 24) <= clamp(d2 * 24));
    assert(clamp(clamp(d * 24) + h) <= clamp(clamp(d2 * 24) + h2));
    assert(clamp(clamp(clamp(d * 24) + h) * 60) <= clamp(clamp(clamp(d2 * 24) + h2) * 60));
    assert(clamp(clamp(clamp(clamp(d * 24) + h) * 60) + m) <= clamp(
        clamp(clamp(clamp(d2 * 24) + h2) * 60) + m2,
    ));
    assert(clamp(clamp(clamp(clamp(clamp(d * 24) + h) * 60) + m) * 60) <= clamp(
        clamp(clamp(clamp(clamp(d2 * 24) + h2) * 60) + m2) * 60,
    ));
}

/// One more digit on a saturated number is the saturated number with that
/// digit.
proof fn lemma_digit_step(v: nat, digit: nat)
    requires
        digit <= 9,
    ensures
        clamp(clamp(clamp(v as int) * 10) + digit) == clamp((v * 10 + digit) as int),
{
}

/// The parts the duration patterns capture from `value`: the shorthand
/// (`<n>d<n>h<n>m<n>s`, at least one part), else ISO 8601 (`P<n>DT<n>H<n>M<n>S`,
/// at least one part, a `T` only before a time part). Trusted adapter
/// (docs/internal/proofs.md): the `regex` crate matches the two patterns, and
/// each group a match captures is `[0-9]+`.
#[verifier::external_body]
fn captures(value: &str) -> (r: Option<Captured<'_>>)
    ensures
        r is Some == captured(value@) is Some,
        r matches Some((d, h, m, s)) ==> {
            let p = captured(value@)->0;
            &&& viewed(d) == p.0 && viewed(h) == p.1 && viewed(m) == p.2 && viewed(s) == p.3
            &&& digit_part(p.0) && digit_part(p.1) && digit_part(p.2) && digit_part(p.3)
        },
{
    let (short, iso) = patterns();
    let found = if value.is_empty() {
        None
    } else if let Some(found) = short.captures(value) {
        Some(found)
    } else if value != "P"
        && value != "PT"
        && iso_time_part_ok(value)
        && let Some(found) = iso.captures(value)
    {
        Some(found)
    } else {
        None
    }?;
    let part = |index: usize| found.get(index).map(|digits| digits.as_str());
    Some((part(1), part(2), part(3), part(4)))
}

/// A captured part's text.
pub open spec fn viewed(part: Option<&str>) -> Option<Seq<char>> {
    match part {
        Some(s) => Some(s@),
        None => None,
    }
}

/// The number `digits` writes, saturated at `u128::MAX`: what
/// `str::parse::<u128>` gives for a run of digits, `u128::MAX` where it
/// overflows.
#[expect(clippy::while_let_loop, reason = "Verus has no `while let`: the loop carries its invariants")]
fn decimal(digits: &str) -> (r: u128)
    requires
        is_digits(digits@),
    ensures
        r == clamp(dec(digits@) as int),
{
    let ghost t = digits@;
    let mut value: u128 = 0;
    let mut chars = digits.chars();
    let ghost mut i: int = 0;
    assert(t.take(0) =~= Seq::<char>::empty());
    loop
        invariant
            0 <= i <= t.len(),
            is_digits(t),
            chars.remaining() == t.skip(i),
            value == clamp(dec(t.take(i)) as int),
        ensures
            i == t.len(),
        decreases t.len() - i,
    {
        let Some(c) = chars.next() else {
            break;
        };
        proof {
            assert(c == t[i]);
            assert(t.take(i + 1).drop_last() =~= t.take(i));
            lemma_digit_step(dec(t.take(i)), (c as nat - '0' as nat) as nat);
        }
        value = value.saturating_mul(10).saturating_add(u128::from(c as u32 - '0' as u32));
        proof {
            i = i + 1;
        };
    }
    assert(t.take(i) =~= t);
    value
}

/// A captured part's value: `0` when left out.
fn part(digits: Option<&str>) -> (r: u128)
    requires
        digit_part(viewed(digits)),
    ensures
        r == part_value(viewed(digits)),
{
    match digits {
        Some(digits) => decimal(digits),
        None => 0,
    }
}

/// The duration in seconds, saturated at `u128::MAX` (any number of digits
/// is a duration, however large; only zero matters). Elastic's callers bound
/// it at [`ELASTIC_MAX_SECONDS`] ([`elastic_seconds`]).
///
/// Proved: the saturating fold of the parts the pattern captures
/// (`((d·24+h)·60+m)·60+s` whenever that fits), refused when it is zero and
/// zero is not allowed.
///
/// # Errors
///
/// [`DurationError::Format`] for a value in neither form,
/// [`DurationError::NotPositive`] for zero where it is not allowed.
pub fn duration_seconds(value: &str, allow_zero: bool) -> (r: Result<u128, DurationError>)
    ensures
        r == duration_spec(value@, allow_zero),
{
    let Some((d, h, m, s)) = captures(value) else {
        return Err(DurationError::Format);
    };
    let total = part(d)
        .saturating_mul(24)
        .saturating_add(part(h))
        .saturating_mul(60)
        .saturating_add(part(m))
        .saturating_mul(60)
        .saturating_add(part(s));
    if total == 0 && !allow_zero {
        return Err(DurationError::NotPositive);
    }
    Ok(total)
}

/// An Elastic duration opentide writes, in seconds: [`duration_seconds`],
/// refused past [`ELASTIC_MAX_SECONDS`] rather than written as a saturated
/// number (#1982).
///
/// Proved: `Ok` exactly when [`duration_seconds`] is `Ok` with at most
/// [`ELASTIC_MAX_SECONDS`], and then that number.
///
/// # Errors
///
/// As [`duration_seconds`], or [`DurationError::TooLong`] past
/// [`ELASTIC_MAX_SECONDS`].
pub fn elastic_seconds(value: &str, allow_zero: bool) -> (r: Result<u128, DurationError>)
    ensures
        r == (match duration_spec(value@, allow_zero) {
            Ok(seconds) => if seconds <= ELASTIC_MAX_SECONDS {
                Ok(seconds)
            } else {
                Err(DurationError::TooLong)
            },
            Err(error) => Err(error),
        }),
        r matches Ok(seconds) ==> seconds <= ELASTIC_MAX_SECONDS,
{
    let seconds = duration_seconds(value, allow_zero)?;
    if seconds > ELASTIC_MAX_SECONDS {
        return Err(DurationError::TooLong);
    }
    Ok(seconds)
}

/// The window a rule runs over, in seconds: `interval` plus `lookback`,
/// saturated at `u128::MAX`.
///
/// Proved: exact whenever both are at most [`ELASTIC_MAX_SECONDS`], as every
/// value [`elastic_seconds`] returns is.
#[must_use]
pub fn elastic_window(interval: u128, lookback: u128) -> (r: u128)
    ensures
        r == clamp(interval + lookback),
        interval <= ELASTIC_MAX_SECONDS && lookback <= ELASTIC_MAX_SECONDS ==> r == interval
            + lookback,
{
    interval.saturating_add(lookback)
}

/// An ISO 8601 duration grammar (`P1W`, `P1DT2H`, `PT30M`): a date part
/// of weeks (when allowed) and days, a time part of hours, minutes and
/// seconds, each `<digits><designator>` written at most once and in that
/// order, at least one written. Digits are ASCII only.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Iso8601 {
    /// Whether the date part takes weeks (`P2W`).
    pub weeks: bool,
    /// Whether the designators may be written in any ASCII case (`pt1h`).
    pub any_case: bool,
    /// Whether the shorthand `<n>d<n>h<n>m<n>s` (lower case, in that order:
    /// `30m`, `1h10m`) is read too, before ISO 8601.
    pub shorthand: bool,
    /// The longest duration taken, in seconds.
    pub max_seconds: u64,
}

/// Why a text is not an [`Iso8601`] duration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Iso8601Error {
    /// Neither the shorthand (where taken) nor ISO 8601.
    Format,
    /// Longer than the grammar's `max_seconds` (a part too long for a `u64`
    /// included).
    TooLong,
}

/// The most days a Sentinel duration holds: 999,999,999, the bound rules
/// have always been accepted under, kept so that no rule that passes fails
/// now. It is opentide's own limit, not Microsoft's: Microsoft's documentation of
/// scheduled analytics rules bounds `queryFrequency` and `queryPeriod` to
/// 14 days, which the tenant checks at deploy. Past this bound
/// [`Iso8601::seconds`] returns [`Iso8601Error::TooLong`], so `validate`
/// reports the value and deploy refuses it.
pub const SENTINEL_MAX_DAYS: u64 = 999_999_999;

/// The longest Sentinel duration, in seconds: [`SENTINEL_MAX_DAYS`] and a day
/// less one second.
pub const SENTINEL_MAX_SECONDS: u64 = SENTINEL_MAX_DAYS * 86_400 + 86_399;

/// Sentinel's durations (`frequency`, `lookback`, `grouping_lookback`,
/// `suppression`): ISO 8601 with weeks in any case (`PT1H`, `p1w`), or the
/// shorthand older catalogues use (`30m`, `1h10m`), at most
/// [`SENTINEL_MAX_SECONDS`].
pub const SENTINEL: Iso8601 = Iso8601 {
    weeks: true,
    any_case: true,
    shorthand: true,
    max_seconds: SENTINEL_MAX_SECONDS,
};

/// Seconds in a minute, an hour, a day and a week.
const MINUTE: u64 = 60;
const HOUR: u64 = 3600;
const DAY: u64 = 86_400;
const WEEK: u64 = 7 * DAY;

/// The shorthand's units, in order.
const SHORTHAND_UNITS: [(char, u64); 4] = [('d', DAY), ('h', HOUR), ('m', MINUTE), ('s', 1)];

/// ISO 8601's date units, with and without weeks, and its time units.
const DATE_UNITS_WEEKS: [(char, u64); 2] = [('W', WEEK), ('D', DAY)];
const DATE_UNITS: [(char, u64); 1] = [('D', DAY)];
const TIME_UNITS: [(char, u64); 3] = [('H', HOUR), ('M', MINUTE), ('S', 1)];

/// A run of `<digits><unit>` parts read so far.
struct Parts {
    /// The sum in seconds, `None` once it overflowed a `u64`.
    seconds: Option<u64>,
    /// Whether any part was written.
    any: bool,
}

/// Whether `c` is the unit `unit` (an upper-case one, in any case: `c` in
/// ASCII upper case).
fn is_unit(c: char, unit: char, any_case: bool) -> bool {
    if any_case {
        c.to_ascii_uppercase() == unit
    } else {
        c == unit
    }
}

/// A reader of `<digits><unit>` parts, one character at a time.
struct Reader {
    /// What the parts read so far add up to.
    read: Parts,
    /// The first unit the next part may use.
    next: usize,
    /// The digits of the part being read, `None` past `u64::MAX`.
    amount: Option<u64>,
    /// Whether the part being read has digits yet.
    digits: bool,
}

impl Reader {
    /// No part read.
    fn new() -> (r: Self)
        ensures
            r.next == 0,
            !r.digits,
    {
        Self {
            read: Parts { seconds: Some(0), any: false },
            next: 0,
            amount: Some(0),
            digits: false,
        }
    }

    /// Reads `c` against `units`; `false` when it cannot come next: a unit
    /// with no digits before it, or one not later in `units` than the last.
    fn step(&mut self, c: char, units: &[(char, u64)], any_case: bool) -> (ok: bool)
        requires
            old(self).next <= units.len(),
        ensures
            final(self).next <= units.len(),
    {
        #[expect(clippy::manual_range_contains, reason = "Verus has no specification of `RangeInclusive::contains`")]
        if '0' <= c && c <= '9' {
            let digit = u64::from(c as u32 - '0' as u32);
            self.amount = match self.amount {
                Some(amount) => match amount.checked_mul(10) {
                    Some(tens) => tens.checked_add(digit),
                    None => None,
                },
                None => None,
            };
            self.digits = true;
            return true;
        }
        if !self.digits {
            return false;
        }
        let mut at = self.next;
        while at < units.len()
            invariant
                self.next <= at <= units.len(),
            decreases units.len() - at,
        {
            if is_unit(c, units[at].0, any_case) {
                break;
            }
            at += 1;
        }
        if at == units.len() {
            return false;
        }
        let size = units[at].1;
        self.next = at + 1;
        self.read.seconds = match (self.read.seconds, self.amount) {
            (Some(sum), Some(amount)) => match amount.checked_mul(size) {
                Some(part) => sum.checked_add(part),
                None => None,
            },
            _ => None,
        };
        self.read.any = true;
        self.amount = Some(0);
        self.digits = false;
        true
    }
}

/// Reads `text` as a run of `<digits><unit>` parts whose units appear in
/// `units` order, each at most once; `None` when it is not one. The whole
/// text is read before an overflow counts, so a malformed text is a format
/// error however long its digits.
#[expect(clippy::while_let_loop, reason = "Verus has no `while let`: the loop carries its invariants")]
fn parts(text: &str, units: &[(char, u64)]) -> Option<Parts> {
    let ghost t = text@;
    let mut reader = Reader::new();
    let mut chars = text.chars();
    let ghost mut i: int = 0;
    loop
        invariant
            0 <= i <= t.len(),
            chars.remaining() == t.skip(i),
            reader.next <= units.len(),
        decreases t.len() - i,
    {
        let Some(c) = chars.next() else {
            break;
        };
        if !reader.step(c, units, false) {
            return None;
        }
        proof {
            i = i + 1;
        };
    }
    if reader.digits {
        return None;
    }
    Some(reader.read)
}

/// `seconds`, or [`Iso8601Error::TooLong`] when it overflowed or is past
/// `max`.
fn bounded(seconds: Option<u64>, max: u64) -> (r: Result<u64, Iso8601Error>)
    ensures
        r matches Ok(value) ==> value <= max,
{
    match seconds {
        Some(seconds) if seconds <= max => Ok(seconds),
        _ => Err(Iso8601Error::TooLong),
    }
}

impl Iso8601 {
    /// The duration `text` spells, in seconds. `text` is read as given:
    /// callers trim it where blanks are allowed.
    ///
    /// Proved: never more than `max_seconds`, and never an overflow or a
    /// panic, whatever the text.
    ///
    /// # Errors
    ///
    /// [`Iso8601Error::Format`] for a text of neither shape,
    /// [`Iso8601Error::TooLong`] for one longer than `max_seconds`.
    pub fn seconds(&self, text: &str) -> (r: Result<u64, Iso8601Error>)
        ensures
            r matches Ok(seconds) ==> seconds <= self.max_seconds,
    {
        let shorthand = if self.shorthand {
            parts(text, &SHORTHAND_UNITS)
        } else {
            None
        };
        if let Some(Parts { seconds, any: true }) = shorthand {
            return bounded(seconds, self.max_seconds);
        }
        self.iso(text)
    }

    /// ISO 8601: `P`, the date part, then `T` and the time part (the first
    /// `T` splits them), in any ASCII case where the grammar allows it. A
    /// text that ends with its `T`, and one with no part, are not durations.
    #[expect(clippy::while_let_loop, reason = "Verus has no `while let`: the loop carries its invariants")]
    fn iso(&self, text: &str) -> (r: Result<u64, Iso8601Error>)
        ensures
            r matches Ok(seconds) ==> seconds <= self.max_seconds,
    {
        let ghost t = text@;
        let mut chars = text.chars();
        match chars.next() {
            Some(c) if is_unit(c, 'P', self.any_case) => {},
            _ => return Err(Iso8601Error::Format),
        }
        let date: &[(char, u64)] = if self.weeks {
            &DATE_UNITS_WEEKS
        } else {
            &DATE_UNITS
        };
        let mut reader = Reader::new();
        let mut time = false;
        let mut ends_with_t = false;
        let ghost mut i: int = 1;
        loop
            invariant
                1 <= i <= t.len(),
                chars.remaining() == t.skip(i),
                reader.next <= (if time {
                    TIME_UNITS.len()
                } else {
                    date.len()
                }),
            decreases t.len() - i,
        {
            let Some(c) = chars.next() else {
                break;
            };
            ends_with_t = false;
            if !time && !reader.digits && is_unit(c, 'T', self.any_case) {
                time = true;
                ends_with_t = true;
                reader.next = 0;
            } else if !reader.step(
                c,
                if time {
                    &TIME_UNITS
                } else {
                    date
                },
                self.any_case,
            ) {
                return Err(Iso8601Error::Format);
            }
            proof {
                i = i + 1;
            };
        }
        if reader.digits || ends_with_t || !reader.read.any {
            return Err(Iso8601Error::Format);
        }
        bounded(reader.read.seconds, self.max_seconds)
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shorthand_and_iso() {
        for (text, seconds) in [
            ("5m", 300),
            ("1h10m", 4200),
            ("1d2h", 93_600),
            ("30s", 30),
            ("PT1H", 3600),
            ("P14D", 1_209_600),
            ("P1DT2H", 93_600),
            ("PT1M30S", 90),
        ] {
            assert_eq!(duration_seconds(text, false), Ok(seconds), "{text}");
        }
        for text in [
            "", "P", "PT", "5", "m", "1x", "PT", "P1DT", "PTH", "1m5h", "-1m", " 5m", "５m", "1H",
            "pt1h",
        ] {
            assert_eq!(
                duration_seconds(text, false),
                Err(DurationError::Format),
                "{text:?}"
            );
        }
        assert_eq!(
            duration_seconds("0m", false),
            Err(DurationError::NotPositive)
        );
        assert_eq!(duration_seconds("0m", true), Ok(0));
        assert_eq!(duration_seconds("P0D", true), Ok(0));
        assert!(duration_seconds("99999999999999999999999999999999999999999999d", false).is_ok());
    }

    #[test]
    fn sentinel_iso8601() {
        for (text, seconds) in [
            ("PT1H", 3600),
            ("pt30m", 1800),
            ("P1D", 86_400),
            ("p1w", 604_800),
            ("P1W2D", 777_600),
            ("P1DT2H", 93_600),
            ("PT90S", 90),
            ("PT0S", 0),
            ("0d", 0),
            ("1h10m", 4200),
            ("45s", 45),
            ("P999999999DT23H59M59S", SENTINEL_MAX_SECONDS),
            ("86399999999999s", SENTINEL_MAX_SECONDS),
        ] {
            assert_eq!(SENTINEL.seconds(text), Ok(seconds), "{text:?}");
        }
        for text in [
            "",
            "P",
            "PT",
            "P1DT",
            "1H",
            "h",
            "1x",
            "5",
            "-1h",
            "1h 10m",
            " PT1H",
            "PT1H1D",
            "1m1h",
            "1h1h",
            "PT1H1H",
            "P1D1D",
            "PTT1H",
            "P1H",
            "PT1D",
            "P１D",
            "é",
            "😀",
            "PT1H😀",
            // Unicode case folding (`ſ` folds to `s`) is not ASCII case.
            "PT1\u{17f}",
            "P\u{17f}",
            // A malformed text is a format error, however long its digits.
            "99999999999999999999999dx",
        ] {
            assert_eq!(
                SENTINEL.seconds(text),
                Err(Iso8601Error::Format),
                "{text:?}"
            );
        }
        for text in [
            "1000000000d",
            "P99999999999D",
            "P142857143W",
            "86400000000000s",
            "P142857142WT1000000M",
            "P999999999DT24H",
            "99999999999999999999999999999999999999999d",
            "PT99999999999999999999999999999999999999999S",
            "P99999999999999999999DT1H",
        ] {
            assert_eq!(
                SENTINEL.seconds(text),
                Err(Iso8601Error::TooLong),
                "{text:?}"
            );
        }
    }

    #[test]
    fn iso8601_options() {
        let strict = Iso8601 {
            weeks: false,
            any_case: false,
            shorthand: false,
            max_seconds: u64::MAX,
        };
        assert_eq!(strict.seconds("P1DT1H"), Ok(90_000));
        for text in ["P1W", "pt1h", "PT1h", "1h"] {
            assert_eq!(strict.seconds(text), Err(Iso8601Error::Format), "{text:?}");
        }
        let short = Iso8601 {
            max_seconds: 60,
            ..strict
        };
        assert_eq!(short.seconds("PT60S"), Ok(60));
        assert_eq!(short.seconds("PT61S"), Err(Iso8601Error::TooLong));
    }

    /// The unit after the digits, and the time part after a `T`, are read
    /// as whole characters: a multi-byte one is a format error, not a panic.
    #[test]
    fn multi_byte_text_is_a_format_error() {
        for text in [
            "1é",
            "5m😀",
            "é5m",
            "1h😀m",
            "PTé",
            "P1DTé1H",
            "PT1é",
            "😀",
            "1\u{1f600}",
        ] {
            assert_eq!(
                duration_seconds(text, false),
                Err(DurationError::Format),
                "{text:?}"
            );
        }
        assert_eq!(duration_seconds("1d2h", false), Ok(93_600));
        assert!(!iso_time_part_ok("P1DTé"));
        assert!(iso_time_part_ok("P1DT2H"));
        assert!(iso_time_part_ok("é"));
        assert!(parts("1é", &[('é', 2)]).is_some_and(|read| read.seconds == Some(2)));
        assert!(
            parts("18446744073709551616é", &[('é', 1)]).is_some_and(|read| read.seconds.is_none())
        );
    }
}
