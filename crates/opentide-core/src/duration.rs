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

/// Why a value is not a duration.
#[verus_verify]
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
#[verus_verify]
pub const ELASTIC_MAX_SECONDS: u128 = 0x7fff_ffff_ffff_ffff;

/// The parts the duration patterns capture from `value`: the shorthand
/// (`<n>d<n>h<n>m<n>s`, at least one part), else ISO 8601 (`P<n>DT<n>H<n>M<n>S`,
/// at least one part, a `T` only before a time part). Trusted adapter
/// (docs/internal/proofs.md): the `regex` crate matches the two patterns, and
/// each group a match captures is `[0-9]+`.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r is Some == captured(value@) is Some,
        r matches Some((d, h, m, s)) ==> {
            let p = captured(value@)->0;
            &&& viewed(d) == p.0 && viewed(h) == p.1 && viewed(m) == p.2 && viewed(s) == p.3
            &&& digit_part(p.0) && digit_part(p.1) && digit_part(p.2) && digit_part(p.3)
        },
)]
fn captures(value: &str) -> Option<Captured<'_>> {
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

/// The number `digits` writes, saturated at `u128::MAX`: what
/// `str::parse::<u128>` gives for a run of digits, `u128::MAX` where it
/// overflows.
#[expect(
    clippy::while_let_loop,
    reason = "Verus has no `while let`: the loop carries its invariants"
)]
#[verus_spec(r => requires is_digits(digits@), ensures r == clamp(dec(digits@) as int))]
fn decimal(digits: &str) -> u128 {
    proof_decl! { let ghost t = digits@; }
    let mut value: u128 = 0;
    let mut chars = digits.chars();
    proof_decl! { let ghost mut i: int = 0; }
    proof! { assert(t.take(0) =~= Seq::<char>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= t.len(),
            is_digits(t),
            chars.remaining() == t.skip(i),
            value == clamp(dec(t.take(i)) as int),
        ensures
            i == t.len(),
        decreases t.len() - i,
    ))]
    loop {
        let Some(c) = chars.next() else {
            break;
        };
        proof! {
            assert(c == t[i]);
            assert(t.take(i + 1).drop_last() =~= t.take(i));
            lemma_digit_step(dec(t.take(i)), (c as nat - '0' as nat) as nat);
        }
        value = value
            .saturating_mul(10)
            .saturating_add(u128::from(c as u32 - '0' as u32));
        proof! {
            i = i + 1;
        };
    }
    proof! { assert(t.take(i) =~= t); }
    value
}

/// A captured part's value: `0` when left out.
#[verus_spec(r => requires digit_part(viewed(digits)), ensures r == part_value(viewed(digits)))]
fn part(digits: Option<&str>) -> u128 {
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
#[verus_spec(r => ensures r == duration_spec(value@, allow_zero))]
pub fn duration_seconds(value: &str, allow_zero: bool) -> Result<u128, DurationError> {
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

/// An Elastic duration opentide writes, in seconds: the shorthand
/// (`1h10m`) or ISO 8601 (`PT1H`, `P14D`), refused past
/// [`ELASTIC_MAX_SECONDS`] rather than written as a saturated number (#1982).
///
/// Proved: `elastic_spec`, [`Iso8601::seconds`] on Elastic's grammar: `Ok`
/// exactly when the text is a duration of at most [`ELASTIC_MAX_SECONDS`]
/// (positive, where zero is not allowed), and then its seconds. The test
/// `elastic_seconds_reads_what_the_patterns_match` holds it equal to
/// [`duration_seconds`] (the regular expressions) bounded as before.
///
/// # Errors
///
/// As [`duration_seconds`], or [`DurationError::TooLong`] past
/// [`ELASTIC_MAX_SECONDS`].
#[verus_spec(r =>
    ensures
        r == elastic_spec(value@, allow_zero),
        r matches Ok(seconds) ==> seconds <= ELASTIC_MAX_SECONDS,
)]
pub fn elastic_seconds(value: &str, allow_zero: bool) -> Result<u128, DurationError> {
    #[expect(
        clippy::cast_possible_truncation,
        reason = "ELASTIC_MAX_SECONDS is a u63"
    )]
    let grammar = Iso8601 {
        weeks: false,
        any_case: false,
        shorthand: true,
        max_seconds: ELASTIC_MAX_SECONDS as u64,
    };
    let seconds = match grammar.seconds(value) {
        Ok(seconds) => seconds,
        Err(Iso8601Error::Format) => return Err(DurationError::Format),
        Err(Iso8601Error::TooLong) => return Err(DurationError::TooLong),
    };
    if seconds == 0 && !allow_zero {
        return Err(DurationError::NotPositive);
    }
    Ok(u128::from(seconds))
}

/// The window a rule runs over, in seconds: `interval` plus `lookback`,
/// saturated at `u128::MAX`.
///
/// Proved: exact whenever both are at most [`ELASTIC_MAX_SECONDS`], as every
/// value [`elastic_seconds`] returns is.
#[must_use]
#[verus_spec(r =>
    ensures
        r == clamp(interval + lookback),
        interval <= ELASTIC_MAX_SECONDS && lookback <= ELASTIC_MAX_SECONDS ==> r == interval
            + lookback,
)]
pub fn elastic_window(interval: u128, lookback: u128) -> u128 {
    interval.saturating_add(lookback)
}

/// An ISO 8601 duration grammar (`P1W`, `P1DT2H`, `PT30M`): a date part
/// of weeks (when allowed) and days, a time part of hours, minutes and
/// seconds, each `<digits><designator>` written at most once and in that
/// order, at least one written. Digits are ASCII only.
#[verus_verify]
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
#[verus_verify]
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
#[verus_verify]
pub const SENTINEL_MAX_DAYS: u64 = 999_999_999;

/// The longest Sentinel duration, in seconds: [`SENTINEL_MAX_DAYS`] and a day
/// less one second.
#[verus_verify]
pub const SENTINEL_MAX_SECONDS: u64 = SENTINEL_MAX_DAYS * 86_400 + 86_399;

/// Sentinel's durations (`frequency`, `lookback`, `grouping_lookback`,
/// `suppression`): ISO 8601 with weeks in any case (`PT1H`, `p1w`), or the
/// shorthand older catalogues use (`30m`, `1h10m`), at most
/// [`SENTINEL_MAX_SECONDS`].
#[verus_verify]
pub const SENTINEL: Iso8601 = Iso8601 {
    weeks: true,
    any_case: true,
    shorthand: true,
    max_seconds: SENTINEL_MAX_SECONDS,
};

/// Seconds in a minute, an hour, a day and a week.
#[verus_verify]
const MINUTE: u64 = 60;
#[verus_verify]
const HOUR: u64 = 3600;
#[verus_verify]
const DAY: u64 = 86_400;
#[verus_verify]
const WEEK: u64 = 7 * DAY;

/// The shorthand's units, in order.
#[verus_verify]
const SHORTHAND_UNITS: [(char, u64); 4] = [('d', DAY), ('h', HOUR), ('m', MINUTE), ('s', 1)];

/// ISO 8601's date units, with and without weeks, and its time units.
#[verus_verify]
const DATE_UNITS_WEEKS: [(char, u64); 2] = [('W', WEEK), ('D', DAY)];
#[verus_verify]
const DATE_UNITS: [(char, u64); 1] = [('D', DAY)];
#[verus_verify]
const TIME_UNITS: [(char, u64); 3] = [('H', HOUR), ('M', MINUTE), ('S', 1)];

/// A run of `<digits><unit>` parts read so far.
#[verus_verify]
struct Parts {
    /// The sum in seconds, `None` once it overflowed a `u64`.
    seconds: Option<u64>,
    /// Whether any part was written.
    any: bool,
}

/// Whether `c` is the unit `unit` (an upper-case one, in any case: `c` in
/// ASCII upper case).
#[verus_spec(r => ensures r == unit_is(c, unit, any_case))]
fn is_unit(c: char, unit: char, any_case: bool) -> bool {
    if any_case {
        c.to_ascii_uppercase() == unit
    } else {
        c == unit
    }
}

/// A reader of `<digits><unit>` parts, one character at a time.
#[verus_verify]
struct Reader {
    /// What the parts read so far add up to.
    read: Parts,
    /// The first unit the next part may use.
    next: usize,
    /// The digits of the part being read, `None` past `u64::MAX`.
    amount: Option<u64>,
    /// Whether the part being read has digits yet.
    digits: bool,
    /// What the parts read so far are, as numbers (the specification).
    #[cfg(verus_keep_ghost_body)]
    run: Ghost<Run>,
}

#[verus_verify]
impl Reader {
    /// No part read.
    #[verus_spec(r =>
        ensures
            r.next == 0,
            !r.digits,
            r.holds(),
            r.run@ == run_init(),
    )]
    fn new() -> Self {
        proof_with! { run: Ghost(run_init()) }
        Self {
            read: Parts {
                seconds: Some(0),
                any: false,
            },
            next: 0,
            amount: Some(0),
            digits: false,
        }
    }

    /// The time part begins: its units start again.
    #[verus_spec(
        ensures
            old(self).holds() ==> final(self).holds() && final(self).run@ == (Run {
                next: 0,
                ..old(self).run@
            }),
    )]
    fn begin_time(&mut self) {
        self.next = 0;
        proof! {
            self.run = Ghost(Run { next: 0, ..self.run@ });
        };
    }

    /// Reads `c` against `units`; `false` when it cannot come next: a unit
    /// with no digits before it, or one not later in `units` than the last.
    ///
    /// Proved, for a reader that holds a run and units worth a second or
    /// more: it reads `c` exactly as `run_step` does, and holds the run that
    /// gives.
    #[verus_spec(ok =>
        requires
            old(self).next <= units.len(),
        ensures
            final(self).next <= units.len(),
            old(self).holds() && units_positive(units@) ==> {
                &&& ok == (run_step(old(self).run@, c, units@, any_case) is Some)
                &&& ok ==> final(self).holds() && Some(final(self).run@) == run_step(
                    old(self).run@,
                    c,
                    units@,
                    any_case,
                )
            },
    )]
    fn step(&mut self, c: char, units: &[(char, u64)], any_case: bool) -> bool {
        proof_decl! { let ghost run = self.run@; }
        #[expect(
            clippy::manual_range_contains,
            reason = "Verus has no specification of `RangeInclusive::contains`"
        )]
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
            proof! {
                assert(digit == c as u32 - '0' as u32);
                self.run = Ghost(Run {
                    amount: run.amount * 10 + (c as nat - '0' as nat) as nat,
                    digits: true,
                    ..run
                });
            }
            return true;
        }
        if !self.digits {
            return false;
        }
        let mut at = self.next;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.next <= at <= units.len(),
                unit_index(units@, c, any_case, self.next as nat) == unit_index(
                    units@,
                    c,
                    any_case,
                    at as nat,
                ),
        ensures
            at < units.len() ==> unit_is(c, units@[at as int].0, any_case),
            decreases units.len() - at,
        ))]
        while at < units.len() {
            proof! {
                reveal_with_fuel(unit_index, 2);
            }
            if is_unit(c, units[at].0, any_case) {
                break;
            }
            at += 1;
        }
        proof! {
            reveal_with_fuel(unit_index, 2);
        }
        if at == units.len() {
            return false;
        }
        proof! {
            assert(unit_index(units@, c, any_case, at as nat) == Some(at as nat));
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
        proof! {
            let more = Run {
                total: (run.total + run.amount * units[at as int].1) as nat,
                amount: 0,
                digits: false,
                next: (at + 1) as nat,
                any: true,
            };
            if units_positive(units@) {
                assert(units[at as int].1 >= 1);
                assert(run.amount * size >= run.amount) by (nonlinear_arith)
                    requires
                        size >= 1,
                        run.amount >= 0,
                ;
                assert(run.amount * size >= 0) by (nonlinear_arith)
                    requires
                        size >= 1,
                        run.amount >= 0,
                ;
            }
            self.run = Ghost(more);
        }
        true
    }
}

/// Reads `text` as a run of `<digits><unit>` parts whose units appear in
/// `units` order, each at most once; `None` when it is not one. The whole
/// text is read before an overflow counts, so a malformed text is a format
/// error however long its digits.
///
/// Proved, for `units` worth a second or more: a run, exactly when
/// `run_from` reads `text` and ends between parts; then the seconds its
/// parts add up to, `amount * unit` each, as exact as a `u64` holds (`None`
/// past it), and whether any part is written.
#[expect(
    clippy::while_let_loop,
    reason = "Verus has no `while let`: the loop carries its invariants"
)]
#[verus_spec(r =>
    requires
        units_positive(units@),
    ensures
        r is Some == (run_from(run_init(), text@, units@, false) matches Some(run) && !run.digits),
        r matches Some(p) ==> {
            let run = run_from(run_init(), text@, units@, false)->0;
            &&& p.any == run.any
            &&& p.seconds == fits(run.total)
        },
)]
fn parts(text: &str, units: &[(char, u64)]) -> Option<Parts> {
    proof_decl! { let ghost t = text@; }
    let mut reader = Reader::new();
    let mut chars = text.chars();
    proof_decl! { let ghost mut i: int = 0; }
    proof! {
        assert(t.skip(0) =~= t);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= t.len(),
            t == text@,
            chars.remaining() == t.skip(i),
            reader.next <= units.len(),
            reader.holds(),
            units_positive(units@),
            run_from(reader.run@, t.skip(i), units@, false) == run_from(
                run_init(),
                t,
                units@,
                false,
            ),
        ensures
            i == t.len(),
        decreases t.len() - i,
    ))]
    loop {
        let Some(c) = chars.next() else {
            break;
        };
        proof! {
            assert(c == t[i]);
            assert(t.skip(i).len() > 0);
            assert(t.skip(i)[0] == c);
            assert(t.skip(i).drop_first() =~= t.skip(i + 1));
        }
        proof_decl! { let ghost before = reader.run@; }
        proof! {
            assert(run_from(before, t.skip(i), units@, false) == run_from(run_init(), t, units@, false));
        }
        if !reader.step(c, units, false) {
            proof! {
                reveal_with_fuel(run_from, 2);
                assert(run_from(before, t.skip(i), units@, false) is None);
                assert(run_from(run_init(), t, units@, false) is None);
            }
            return None;
        }
        proof! {
            reveal_with_fuel(run_from, 2);
            i = i + 1;
        };
    }
    proof! {
        assert(t.skip(i) =~= Seq::<char>::empty());
        reveal_with_fuel(run_from, 2);
        assert(run_from(reader.run@, t.skip(i), units@, false) == Some(reader.run@));
    }
    if reader.digits {
        proof! {
            assert(run_from(run_init(), t, units@, false) == Some(reader.run@));
            assert(reader.run@.digits);
        }
        return None;
    }
    Some(reader.read)
}

/// `seconds`, or [`Iso8601Error::TooLong`] when it overflowed or is past
/// `max`.
#[verus_spec(r =>
    ensures
        r matches Ok(value) ==> value <= max,
        r == (match seconds {
            Some(seconds) if seconds <= max => Ok(seconds),
            _ => Err(Iso8601Error::TooLong),
        }),
)]
fn bounded(seconds: Option<u64>, max: u64) -> Result<u64, Iso8601Error> {
    match seconds {
        Some(seconds) if seconds <= max => Ok(seconds),
        _ => Err(Iso8601Error::TooLong),
    }
}

#[verus_verify]
impl Iso8601 {
    /// The duration `text` spells, in seconds. `text` is read as given:
    /// callers trim it where blanks are allowed.
    ///
    /// Proved: never more than `max_seconds`, and never an overflow or a
    /// panic, whatever the text; exactly `iso8601_spec`. A text the shorthand
    /// reads (`30m`, `1h10m`: a run of `<digits><unit>` parts, `run_from`) is
    /// the sum of its parts, `amount * unit` each, when that is at most
    /// `max_seconds`, else [`Iso8601Error::TooLong`]. Any other text is
    /// `iso_spec`: the run with the `T` that restarts the units, over the
    /// exact numbers, after the `P`.
    ///
    /// # Errors
    ///
    /// [`Iso8601Error::Format`] for a text of neither shape,
    /// [`Iso8601Error::TooLong`] for one longer than `max_seconds`.
    #[verus_spec(r =>
        ensures
            r matches Ok(seconds) ==> seconds <= self.max_seconds,
            r == iso8601_spec(self.weeks, self.any_case, self.shorthand, self.max_seconds, text@),
    )]
    pub fn seconds(&self, text: &str) -> Result<u64, Iso8601Error> {
        proof! {
            assert(SHORTHAND_UNITS@ =~= shorthand_units());
            assert(units_positive(SHORTHAND_UNITS@));
            reveal_with_fuel(run_from, 2);
        }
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
    #[expect(
        clippy::while_let_loop,
        reason = "Verus has no `while let`: the loop carries its invariants"
    )]
    #[verus_spec(r =>
        ensures
            r matches Ok(seconds) ==> seconds <= self.max_seconds,
            r == iso_spec(text@, self.weeks, self.any_case, self.max_seconds),
    )]
    fn iso(&self, text: &str) -> Result<u64, Iso8601Error> {
        proof_decl! { let ghost t = text@; }
        let mut chars = text.chars();
        match chars.next() {
            Some(c) if is_unit(c, 'P', self.any_case) => {}
            _ => return Err(Iso8601Error::Format),
        }
        let date: &[(char, u64)] = if self.weeks {
            &DATE_UNITS_WEEKS
        } else {
            &DATE_UNITS
        };
        proof! {
            assert(date@ =~= date_units(self.weeks));
            assert(TIME_UNITS@ =~= time_units());
            assert(units_positive(date@));
            assert(units_positive(TIME_UNITS@));
            assert(t.skip(1) =~= t.drop_first());
        }
        let mut reader = Reader::new();
        let mut time = false;
        let mut ends_with_t = false;
        proof_decl! { let ghost mut i: int = 1; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= i <= t.len(),
                t == text@,
                chars.remaining() == t.skip(i),
                reader.next <= (if time {
                    TIME_UNITS.len()
                } else {
                    date.len()
                }),
                reader.holds(),
                date@ =~= date_units(self.weeks),
                units_positive(date@),
                units_positive(TIME_UNITS@),
                TIME_UNITS@ =~= time_units(),
                iso_from(
                    IsoRun { run: reader.run@, time, ends_t: ends_with_t },
                    t.skip(i),
                    self.weeks,
                    self.any_case,
                ) == iso_from(iso_start(), t.drop_first(), self.weeks, self.any_case),
            ensures
                i == t.len(),
            decreases t.len() - i,
        ))]
        loop {
            let Some(c) = chars.next() else {
                break;
            };
            proof_decl! { let ghost before = IsoRun { run: reader.run@, time, ends_t: ends_with_t }; }
            proof! {
                assert(c == t[i]);
                assert(t.skip(i).len() > 0);
                assert(t.skip(i)[0] == c);
                assert(t.skip(i).drop_first() =~= t.skip(i + 1));
                reveal_with_fuel(iso_from, 2);
            }
            ends_with_t = false;
            if !time && !reader.digits && is_unit(c, 'T', self.any_case) {
                time = true;
                ends_with_t = true;
                reader.begin_time();
            } else if !reader.step(c, if time { &TIME_UNITS } else { date }, self.any_case) {
                proof! {
                    assert(iso_step(before, c, self.weeks, self.any_case) is None);
                    assert(iso_from(iso_start(), t.drop_first(), self.weeks, self.any_case) is None);
                }
                return Err(Iso8601Error::Format);
            }
            proof! {
                i = i + 1;
            };
        }
        proof! {
            assert(t.skip(i) =~= Seq::<char>::empty());
            reveal_with_fuel(iso_from, 2);
        }
        if reader.digits || ends_with_t || !reader.read.any {
            return Err(Iso8601Error::Format);
        }
        bounded(reader.read.seconds, self.max_seconds)
    }
}

/// The number `text` writes, as `str::parse::<u64>` reads it: `None` for an
/// empty text, a character other than an ASCII digit (after one leading
/// `+`), or a number past `u64::MAX`.
#[verus_spec(r => ensures r == parse_u64_spec(text@))]
pub fn decimal_u64(text: &str) -> Option<u64> {
    let mut probe = text.chars();
    let digits = match probe.next() {
        Some('+') => probe.as_str(),
        _ => text,
    };
    proof! { assert(digits@ =~= if text@.len() > 0 && text@[0] == '+' { text@.drop_first() } else { text@ }); }
    digits_u64(digits)
}

/// The number the ASCII digits `digits` write, `None` for anything else or
/// past `u64::MAX`.
#[expect(
    clippy::while_let_loop,
    reason = "Verus has no `while let`: the loop carries its invariants"
)]
#[verus_spec(r =>
    ensures
        r == (if is_digits(digits@) && dec(digits@) <= u64::MAX {
            Some(dec(digits@) as u64)
        } else {
            None
        }),
)]
#[expect(clippy::question_mark, reason = "the `else` arm carries a proof")]
fn digits_u64(digits: &str) -> Option<u64> {
    proof_decl! { let ghost t = digits@; }
    let mut chars = digits.chars();
    let mut value: u64 = 0;
    let mut any = false;
    proof_decl! { let ghost mut i: int = 0; }
    proof! { assert(t.take(0) =~= Seq::<char>::empty()); }
    proof! { assert(t.skip(0) =~= t); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == digits@,
            0 <= i <= t.len(),
            chars.remaining() == t.skip(i),
            any <==> i > 0,
            forall|j: int| 0 <= j < i ==> '0' <= #[trigger] t[j] <= '9',
            value == dec(t.take(i)),
        ensures
            i == t.len(),
        decreases t.len() - i,
    ))]
    loop {
        let Some(c) = chars.next() else {
            break;
        };
        proof! {
            assert(c == t.skip(i)[0]);
            assert(c == t[i]);
        }
        #[expect(
            clippy::manual_range_contains,
            reason = "Verus has no specification of `RangeInclusive::contains`"
        )]
        let not_digit = c < '0' || c > '9';
        if not_digit {
            proof! { assert(!is_digits(t)); }
            return None;
        }
        proof! {
            assert(t.take(i + 1).drop_last() =~= t.take(i));
            assert(t.take(i + 1).last() == c);
        }
        let digit = u64::from(c as u32 - '0' as u32);
        let Some(tens) = value.checked_mul(10) else {
            proof! {
                lemma_parse_past(t, i + 1);
            }
            return None;
        };
        let Some(next) = tens.checked_add(digit) else {
            proof! {
                lemma_parse_past(t, i + 1);
            }
            return None;
        };
        value = next;
        any = true;
        proof! {
            i = i + 1;
        };
    }
    if !any {
        return None;
    }
    proof! { assert(t.take(i) =~= t); }
    Some(value)
}

/// `text` as a positive whole number written without a leading zero
/// (`12`, not `012` or `0`), or `None` when it is not one or does not fit a
/// `u64` (`count_spec`).
#[verus_spec(r => ensures r == count_spec(text@))]
pub fn count(text: &str) -> Option<u64> {
    let mut chars = text.chars();
    let first = chars.next()?;
    #[expect(
        clippy::manual_range_contains,
        reason = "Verus has no specification of `RangeInclusive::contains`"
    )]
    let not_leading = first < '1' || first > '9';
    if not_leading {
        return None;
    }
    let r = decimal_u64(text);
    proof! { assert(text@[0] == first); }
    r
}

/// `zero_spec` of `text`.
#[expect(
    clippy::while_let_loop,
    reason = "Verus has no `while let`: the loop carries its invariants"
)]
#[verus_spec(r => ensures r == zero_spec(text@))]
fn zero(text: &str) -> bool {
    proof_decl! { let ghost t = text@; }
    let mut chars = text.chars();
    proof_decl! { let ghost mut i: int = 0; }
    let mut any = false;
    proof! { assert(t.skip(0) =~= t); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == text@,
            0 <= i <= t.len(),
            chars.remaining() == t.skip(i),
            forall|j: int| 0 <= j < i ==> #[trigger] t[j] == '0',
            any <==> i > 0,
        ensures
            i == t.len(),
        decreases t.len() - i,
    ))]
    loop {
        let Some(c) = chars.next() else {
            break;
        };
        proof! {
            assert(c == t.skip(i)[0]);
            assert(c == t[i]);
        }
        if c != '0' {
            proof! { assert(t[i] != '0'); }
            return false;
        }
        any = true;
        proof! {
            i = i + 1;
        };
    }
    any
}

/// A Defender `schedule` duration (microsoft-defender-1.0): `NRT`, `<n>H` or
/// `<n>D`.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Schedule {
    /// `NRT`: near real time, a zero frequency.
    NearRealTime,
    /// `<n>H`.
    Hours(u64),
    /// `<n>D`.
    Days(u64),
}

/// The digit `d` writes.
#[verus_spec(c => requires d < 10, ensures c == digit_char(d))]
fn digit_char_exec(d: u8) -> char {
    (48 + d) as char
}

/// `out` with `n` written in decimal after it.
#[verus_spec(ensures final(out)@ == old(out)@ + decimal_text(n as nat), decreases n)]
fn push_decimal(out: &mut String, n: u64) {
    if n >= 10 {
        push_decimal(out, n / 10);
    }
    out.push(digit_char_exec((n % 10) as u8));
    proof! { assert(n < 10 ==> decimal_text(n as nat) =~= seq![digit_char((n % 10) as u8)]); }
}

/// `n` in decimal, without a leading zero, as `u64::to_string` writes it.
#[verus_spec(r => ensures r@ == decimal_text(n as nat))]
#[must_use]
pub fn decimal_of(n: u64) -> String {
    let mut out = String::new();
    push_decimal(&mut out, n);
    proof! { assert(out@ =~= decimal_text(n as nat)); }
    out
}

/// `out` with `n`, below 100, written after it as two digits.
#[verus_spec(requires n < 100, ensures final(out)@ == old(out)@ + pad2(n as nat))]
fn push_pair(out: &mut String, n: u64) {
    out.push(digit_char_exec(((n % 100) / 10) as u8));
    out.push(digit_char_exec((n % 10) as u8));
    proof! { assert(out@ =~= old(out)@ + pad2(n as nat)); }
}

/// A duration as the Sentinel API takes it: whole units keep their
/// zero-padded time fields (`PT01H00M00S`, `PT30M00S`), whole days stay bare
/// (`P1D`), none is `PT0S`.
///
/// Proved: it writes `sentinel_text`, which [`Iso8601::seconds`] on
/// [`SENTINEL`] reads back as the same number of seconds for every duration
/// up to [`SENTINEL_MAX_SECONDS`] (`lemma_sentinel_round_trip`).
#[must_use]
#[verus_spec(r => ensures r@ == sentinel_text(seconds))]
pub fn sentinel_isoformat(seconds: u64) -> String {
    let days = seconds / 86_400;
    let mut rest = seconds % 86_400;
    let hours = rest / 3600;
    rest %= 3600;
    let minutes = rest / 60;
    let secs = rest % 60;
    proof! { assert((seconds % 86_400) % 3600 == seconds % 3600) by (nonlinear_arith); }
    proof! { assert((seconds % 3600) % 60 == seconds % 60) by (nonlinear_arith); }
    proof! { assert(days == seconds / 86_400 && hours == (seconds % 86_400) / 3600); }
    proof! { assert(minutes == (seconds % 3600) / 60 && secs == seconds % 60); }
    let mut out = String::new();
    out.push('P');
    if days > 0 {
        push_decimal(&mut out, days);
        out.push('D');
    }
    let timed = hours > 0 || minutes > 0 || secs > 0;
    if timed {
        out.push('T');
        let mut bigger = days > 0 || hours > 0;
        if bigger {
            push_pair(&mut out, hours);
            out.push('H');
        }
        bigger = bigger || minutes > 0;
        if bigger {
            push_pair(&mut out, minutes);
            out.push('M');
        }
        push_pair(&mut out, secs);
        out.push('S');
    }
    if days == 0 && !timed {
        let mut zero = String::new();
        zero.push('P');
        zero.push('T');
        zero.push('0');
        zero.push('S');
        proof! { assert(zero@ =~= seq!['P', 'T', '0', 'S']); }
        return zero;
    }
    proof! { assert(out@ =~= sentinel_text(seconds)); }
    out
}

/// `total` seconds as Elastic date math: the amount in the largest unit
/// that holds it exactly, then the unit (`6m`, `1h`, `61m`), `0s` for none.
///
/// Proved: it writes `elastic_text`, which [`elastic_seconds`] reads back as
/// the same number of seconds for every duration from one second to
/// [`ELASTIC_MAX_SECONDS`] (`lemma_elastic_round_trip`).
#[must_use]
#[expect(
    clippy::manual_is_multiple_of,
    reason = "Verus has no specification of `is_multiple_of`"
)]
#[verus_spec(r => ensures r@ == elastic_text(total as nat))]
pub fn elastic_format(total: u64) -> String {
    let (unit, size): (char, u64) = if total == 0 {
        ('s', 1)
    } else if total % 86_400 == 0 {
        ('d', 86_400)
    } else if total % 3600 == 0 {
        ('h', 3600)
    } else if total % 60 == 0 {
        ('m', 60)
    } else {
        ('s', 1)
    };
    proof! {
        assert(shorthand_units()[0] == ('d', 86_400u64));
        assert(shorthand_units()[1] == ('h', 3600u64));
        assert(shorthand_units()[2] == ('m', 60u64));
        assert(shorthand_units()[3] == ('s', 1u64));
        assert((unit, size) == shorthand_units()[exact_unit(total as nat) as int]);
    }
    let mut out = String::new();
    push_decimal(&mut out, total / size);
    out.push(unit);
    proof! { assert(out@ =~= elastic_text(total as nat)); }
    out
}

/// An Elastic duration as date math (`5m`, `1h`): [`elastic_format`] of its
/// seconds.
///
/// Proved: `Ok` exactly when the duration is positive and at most
/// [`ELASTIC_MAX_SECONDS`]; the text is the canonical one for those seconds
/// (`elastic_text`: `PT60M` and `60m` are both `1h`), and it reads back as the
/// same seconds: `elastic_seconds(elastic_date_math(v)) == elastic_seconds(v)`.
///
/// # Errors
///
/// As [`elastic_seconds`] with no zero allowed.
#[verus_spec(r =>
    ensures
        r is Ok == (elastic_spec(value@, false) is Ok),
        r matches Ok(text) ==> text@ == elastic_text(elastic_spec(value@, false)->Ok_0 as nat),
        r matches Ok(text) ==> elastic_spec(text@, false) == elastic_spec(value@, false),
)]
pub fn elastic_date_math(value: &str) -> Result<String, DurationError> {
    let seconds = elastic_seconds(value, false)?;
    #[expect(
        clippy::cast_possible_truncation,
        reason = "at most ELASTIC_MAX_SECONDS, proved"
    )]
    let total = seconds as u64;
    proof! {
        assert(seconds > 0);
        lemma_elastic_round_trip(total as nat);
    }
    Ok(elastic_format(total))
}

/// The schedule Graph's ISO 8601 duration `iso` imports as: `NRT` for a
/// zero duration, `<n>H` for `PT<n>H` or `PT<n>M` in whole hours, `<n>D` for
/// `P<n>D`, and `None` for a duration the block cannot write (`import_spec`).
#[expect(
    clippy::manual_map,
    reason = "Verus has no specification of `Option::map` with a function"
)]
#[verus_spec(r => ensures r == import_spec(iso@))]
#[expect(clippy::question_mark, reason = "the `else` arm carries a proof")]
pub fn import_schedule(iso: &str) -> Option<Schedule> {
    proof_decl! { let ghost t = iso@; }
    let mut chars = iso.chars();
    let head = chars.next()?;
    if head != 'P' {
        return None;
    }
    let after = chars.as_str();
    proof! { assert(after@ =~= t.skip(1)); }
    let mut time = after.chars();
    let second = time.next();
    if let Some('T') = second {
        proof! { assert(t[1] == 'T'); }
        let Some(unit) = time.next_back() else {
            proof! { assert(t.skip(2).len() == 0); }
            return None;
        };
        let number = time.as_str();
        proof! { assert(t.skip(2).last() == unit); }
        proof! { assert(number@ =~= t.skip(2).drop_last()); }
        if zero(number) && (unit == 'S' || unit == 'M' || unit == 'H') {
            return Some(Schedule::NearRealTime);
        }
        if unit == 'H' {
            return match count(number) {
                Some(n) => Some(Schedule::Hours(n)),
                None => None,
            };
        }
        if unit == 'M' {
            return match count(number) {
                Some(n) => {
                    if n % 60 == 0 {
                        Some(Schedule::Hours(n / 60))
                    } else {
                        None
                    }
                }
                None => None,
            };
        }
        return None;
    }
    proof! { assert(!(t.len() >= 2 && t[1] == 'T')); }
    let mut days = after.chars();
    let last = days.next_back()?;
    if last != 'D' {
        return None;
    }
    let digits = days.as_str();
    proof! { assert(digits@ =~= t.subrange(1, t.len() - 1)); }
    if zero(digits) {
        return Some(Schedule::NearRealTime);
    }
    match count(digits) {
        Some(n) => Some(Schedule::Days(n)),
        None => None,
    }
}

/// The text `s` is written as: `NRT`, `<n>H` or `<n>D`, `n` in decimal
/// (`schedule_text`).
#[verus_spec(r => ensures r@ == schedule_text(s))]
pub fn write_schedule(s: Schedule) -> String {
    let mut out = String::new();
    match s {
        Schedule::NearRealTime => {
            out.push('N');
            out.push('R');
            out.push('T');
        }
        Schedule::Hours(n) => {
            push_decimal(&mut out, n);
            out.push('H');
        }
        Schedule::Days(n) => {
            push_decimal(&mut out, n);
            out.push('D');
        }
    }
    proof! { assert(out@ =~= schedule_text(s)); }
    out
}

/// Graph's ISO 8601 schedule duration as the block writes it
/// (microsoft-defender-1.0, `schedule`): a zero duration is `NRT`, `PT<n>H`
/// is `<n>H`, `P<n>D` is `<n>D`, and whole hours in minutes are hours.
/// `None` for a duration the block cannot write. What it writes reads back
/// ([`read_schedule`]) as the same length of time.
#[verus_spec(r =>
    ensures
        r is Some <==> import_spec(iso@) is Some,
        r matches Some(text) ==> text@ == schedule_text(import_spec(iso@)->Some_0) && read_spec(
            text@,
        ) == import_spec(iso@),
)]
#[expect(clippy::manual_map, reason = "the `Some` arm carries a proof")]
pub fn short_duration(iso: &str) -> Option<String> {
    match import_schedule(iso) {
        Some(s) => {
            proof! {
                lemma_import_seconds(iso@);
                lemma_schedule_round_trip(s);
            }
            Some(write_schedule(s))
        }
        None => None,
    }
}

/// `NRT`, `<n>H` or `<n>D` as a schedule (`read_spec`): `n` a positive whole
/// number without a leading zero; `None` for anything else (`0H`, `01H`,
/// `1h`, `PT1H`).
#[verus_spec(r => ensures r == read_spec(text@))]
pub fn read_schedule(text: &str) -> Option<Schedule> {
    proof_decl! { let ghost t = text@; }
    let mut chars = text.chars();
    let unit = chars.next_back()?;
    let number = chars.as_str();
    proof! { assert(number@ =~= t.drop_last()); }
    if unit == 'T' {
        let mut nr = number.chars();
        let first = nr.next();
        let second = nr.next();
        let third = nr.next();
        if let (Some('N'), Some('R'), None) = (first, second, third) {
            proof! { assert(t =~= seq!['N', 'R', 'T']); }
            return Some(Schedule::NearRealTime);
        }
        proof! {
            assert(t != seq!['N', 'R', 'T']) by {
                if t == seq!['N', 'R', 'T'] {
                    assert(number@ =~= seq!['N', 'R']);
                }
            }
        }
        return None;
    }
    proof! { assert(t != seq!['N', 'R', 'T']); }
    match count(number) {
        Some(n) => {
            if unit == 'H' {
                Some(Schedule::Hours(n))
            } else if unit == 'D' {
                Some(Schedule::Days(n))
            } else {
                None
            }
        }
        None => None,
    }
}

/// The milliseconds one EQL `maxspan` unit stands for: 1 for `ms`, 1000
/// for `s`, 60 000 for `m`, 3 600 000 for `h`, 86 400 000 for `d`, and
/// `None` for any other unit (`maxspan_factor_spec`).
#[verus_spec(r => ensures r == maxspan_factor_spec(unit@))]
pub fn maxspan_factor(unit: &str) -> Option<u64> {
    proof_decl! { let ghost t = unit@; }
    let mut chars = unit.chars();
    let first = chars.next();
    let second = chars.next();
    let third = chars.next();
    let r = match (first, second, third) {
        (Some('m'), Some('s'), None) => Some(1),
        (Some('s'), None, _) => Some(1_000),
        (Some('m'), None, _) => Some(60_000),
        (Some('h'), None, _) => Some(3_600_000),
        (Some('d'), None, _) => Some(86_400_000),
        _ => None,
    };
    proof! {
        if t.len() == 1 {
            assert(t =~= seq![t[0]]);
        }
        if t.len() == 2 {
            assert(t =~= seq![t[0], t[1]]);
        }
    }
    r
}

/// The milliseconds `with maxspan=<value><unit>` stands for: the value times
/// the unit's factor, `u64::MAX` past it; `Some` exactly when the value and
/// unit are valid (`maxspan_valid`).
#[verus_spec(r =>
    ensures
        r is Some <==> maxspan_valid(viewed(value), viewed(unit)),
        r matches Some(ms) ==> ms as int == ({
            let n = parse_u64_spec(viewed(value)->Some_0)->Some_0 as int;
            let f = maxspan_factor_spec(viewed(unit)->Some_0)->Some_0 as int;
            if n * f > u64::MAX { u64::MAX as int } else { n * f }
        }),
)]
#[expect(clippy::question_mark, reason = "the `else` arm carries a proof")]
pub fn maxspan_millis(value: Option<&str>, unit: Option<&str>) -> Option<u64> {
    let Some(text) = value else {
        proof! { assert(parse_u64_spec(Seq::<char>::empty()) is None); }
        return None;
    };
    let n = decimal_u64(text)?;
    if n == 0 {
        return None;
    }
    let name = unit?;
    let factor = maxspan_factor(name)?;
    Some(n.saturating_mul(factor))
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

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
    clamp(clamp(clamp(clamp(clamp(clamp(d * 24) + h) * 60) + m) * 60) + s)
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

/// A captured part's text.
pub open spec fn viewed(part: Option<&str>) -> Option<Seq<char>> {
    match part {
        Some(s) => Some(s@),
        None => None,
    }
}

/// What [`elastic_seconds`] returns for `text`: [`Iso8601::seconds`] on
/// Elastic's grammar (no weeks, upper-case designators, the shorthand, at
/// most [`ELASTIC_MAX_SECONDS`]), refused where it is zero and zero is not
/// allowed.
pub open spec fn elastic_spec(text: Seq<char>, allow_zero: bool) -> Result<u128, DurationError> {
    match iso8601_spec(false, false, true, ELASTIC_MAX_SECONDS as u64, text) {
        Ok(seconds) => if seconds == 0 && !allow_zero {
            Err(DurationError::NotPositive)
        } else {
            Ok(seconds as u128)
        },
        Err(Iso8601Error::Format) => Err(DurationError::Format),
        Err(Iso8601Error::TooLong) => Err(DurationError::TooLong),
    }
}

/// The shorthand's units, in order, as numbers (`SHORTHAND_UNITS`).
pub open spec fn shorthand_units() -> Seq<(char, u64)> {
    seq![('d', 86_400u64), ('h', 3600u64), ('m', 60u64), ('s', 1u64)]
}

/// ISO 8601's date units as numbers (`DATE_UNITS_WEEKS`, `DATE_UNITS`).
pub open spec fn date_units(weeks: bool) -> Seq<(char, u64)> {
    if weeks {
        seq![('W', 604_800u64), ('D', 86_400u64)]
    } else {
        seq![('D', 86_400u64)]
    }
}

/// ISO 8601's time units as numbers (`TIME_UNITS`).
pub open spec fn time_units() -> Seq<(char, u64)> {
    seq![('H', 3600u64), ('M', 60u64), ('S', 1u64)]
}

/// The units a part may be written in: the time part's after the `T`.
pub open spec fn iso_units(time: bool, weeks: bool) -> Seq<(char, u64)> {
    if time {
        time_units()
    } else {
        date_units(weeks)
    }
}

/// An ISO 8601 reading so far: the run, whether the `T` has come, whether
/// the last character was it.
pub ghost struct IsoRun {
    /// The parts read.
    pub run: Run,
    /// Whether the time part has begun.
    pub time: bool,
    /// Whether the last character was the `T`.
    pub ends_t: bool,
}

/// Nothing read after the `P`.
pub open spec fn iso_start() -> IsoRun {
    IsoRun { run: run_init(), time: false, ends_t: false }
}

/// `s` after the character `c`: a `T` between parts begins the time part
/// (its units start again), anything else is a run's character.
pub open spec fn iso_step(s: IsoRun, c: char, weeks: bool, any_case: bool) -> Option<IsoRun> {
    if !s.time && !s.run.digits && unit_is(c, 'T', any_case) {
        Some(IsoRun { run: Run { next: 0, ..s.run }, time: true, ends_t: true })
    } else {
        match run_step(s.run, c, iso_units(s.time, weeks), any_case) {
            Some(run) => Some(IsoRun { run, time: s.time, ends_t: false }),
            None => None,
        }
    }
}

/// `s` after every character of `text`.
pub open spec fn iso_from(s: IsoRun, text: Seq<char>, weeks: bool, any_case: bool) -> Option<IsoRun>
    decreases text.len(),
{
    if text.len() == 0 {
        Some(s)
    } else {
        match iso_step(s, text[0], weeks, any_case) {
            Some(next) => iso_from(next, text.drop_first(), weeks, any_case),
            None => None,
        }
    }
}

/// What [`Iso8601::seconds`] gives a text that starts with the `P`: the
/// parts' sum, as `run_from` reads it, unless the text ends in the `T` or in
/// the digits of a part, or has no part.
pub open spec fn iso_spec(text: Seq<char>, weeks: bool, any_case: bool, max: u64) -> Result<
    u64,
    Iso8601Error,
> {
    if text.len() == 0 || !unit_is(text[0], 'P', any_case) {
        Err(Iso8601Error::Format)
    } else {
        match iso_from(iso_start(), text.drop_first(), weeks, any_case) {
            None => Err(Iso8601Error::Format),
            Some(end) => if end.run.digits || end.ends_t || !end.run.any {
                Err(Iso8601Error::Format)
            } else if end.run.total <= max {
                Ok(end.run.total as u64)
            } else {
                Err(Iso8601Error::TooLong)
            },
        }
    }
}

/// What [`Iso8601::seconds`] gives `text`: the shorthand's parts (where the
/// grammar takes it, and the text is a run that ends between parts with a
/// part written), else ISO 8601 (`iso_spec`).
pub open spec fn iso8601_spec(
    weeks: bool,
    any_case: bool,
    shorthand: bool,
    max: u64,
    text: Seq<char>,
) -> Result<u64, Iso8601Error> {
    let read = if shorthand {
        run_from(run_init(), text, shorthand_units(), false)
    } else {
        None
    };
    match read {
        Some(run) if !run.digits && run.any => if run.total <= max {
            Ok(run.total as u64)
        } else {
            Err(Iso8601Error::TooLong)
        },
        _ => iso_spec(text, weeks, any_case, max),
    }
}

/// Whether `c` is the unit `unit` (in any ASCII case when `any_case`).
pub open spec fn unit_is(c: char, unit: char, any_case: bool) -> bool {
    if any_case {
        c.to_ascii_uppercase() == unit
    } else {
        c == unit
    }
}

/// What a run of `<digits><unit>` parts has added up to so far, as the
/// numbers they write: the specification of the reader `Reader`.
pub ghost struct Run {
    /// The seconds of the parts completed (`<digits><unit>`), exact.
    pub total: nat,
    /// The number the digits of the part being read write.
    pub amount: nat,
    /// Whether the part being read has digits yet.
    pub digits: bool,
    /// The first unit the next part may use.
    pub next: nat,
    /// Whether any part is complete.
    pub any: bool,
}

/// No part read.
pub open spec fn run_init() -> Run {
    Run { total: 0, amount: 0, digits: false, next: 0, any: false }
}

/// The first position at or after `from` of the unit `c` names in `units`.
pub open spec fn unit_index(units: Seq<(char, u64)>, c: char, any_case: bool, from: nat) -> Option<
    nat,
>
    decreases units.len() - from,
{
    if from >= units.len() {
        None
    } else if unit_is(c, units[from as int].0, any_case) {
        Some(from)
    } else {
        unit_index(units, c, any_case, from + 1)
    }
}

/// `run` after the character `c`: a digit adds to the part being read; a
/// unit (not before one already used, and not with no digits before it)
/// completes it, adding its amount times the unit's seconds; anything else
/// is not a run.
pub open spec fn run_step(run: Run, c: char, units: Seq<(char, u64)>, any_case: bool) -> Option<
    Run,
> {
    if '0' <= c && c <= '9' {
        Some(Run { amount: run.amount * 10 + (c as nat - '0' as nat) as nat, digits: true, ..run })
    } else if !run.digits {
        None
    } else {
        match unit_index(units, c, any_case, run.next) {
            None => None,
            Some(at) => Some(
                Run {
                    total: (run.total + run.amount * units[at as int].1) as nat,
                    amount: 0,
                    digits: false,
                    next: at + 1,
                    any: true,
                },
            ),
        }
    }
}

/// `run` after every character of `text`, `None` once one cannot come next.
pub open spec fn run_from(
    run: Run,
    text: Seq<char>,
    units: Seq<(char, u64)>,
    any_case: bool,
) -> Option<Run>
    decreases text.len(),
{
    if text.len() == 0 {
        Some(run)
    } else {
        match run_step(run, text[0], units, any_case) {
            Some(next) => run_from(next, text.drop_first(), units, any_case),
            None => None,
        }
    }
}

/// `total` as a `u64`, `None` past it: what the reader holds for a sum.
pub open spec fn fits(total: nat) -> Option<u64> {
    if total <= u64::MAX {
        Some(total as u64)
    } else {
        None
    }
}

/// Every unit is worth at least a second.
pub open spec fn units_positive(units: Seq<(char, u64)>) -> bool {
    forall|i: int| 0 <= i < units.len() ==> #[trigger] units[i].1 >= 1
}

impl Reader {
    /// The reader holds what `run` says, a number past a `u64` as `None`.
    spec fn holds(&self) -> bool {
        let run = self.run@;
        &&& self.next == run.next
        &&& self.digits == run.digits
        &&& self.read.any == run.any
        &&& (match self.amount {
            Some(amount) => amount == run.amount,
            None => run.amount > u64::MAX,
        })
        &&& (match self.read.seconds {
            Some(seconds) => seconds == run.total,
            None => run.total > u64::MAX,
        })
    }
}

// ---------------------------------------------------------------------------
// Sentinel's durations written and read back (#2947)
// ---------------------------------------------------------------------------
/// `n` as two digits, `n` below 100.
pub open spec fn pad2(n: nat) -> Seq<char> {
    seq![digit_char((n / 10) as u8), digit_char((n % 10) as u8)]
}

/// The days of a Sentinel duration: `<n>D`, left out for none.
pub open spec fn sentinel_date(days: nat) -> Seq<char> {
    if days > 0 {
        decimal_text(days).push('D')
    } else {
        Seq::empty()
    }
}

/// The time of a Sentinel duration: `T`, then the hours and the minutes
/// (each two digits, written from the first part that is not zero, or after
/// days) and the seconds; nothing for no hours, minutes or seconds.
pub open spec fn sentinel_time(days: nat, hours: nat, minutes: nat, seconds: nat) -> Seq<char> {
    if hours > 0 || minutes > 0 || seconds > 0 {
        seq!['T'] + (if days > 0 || hours > 0 {
            pad2(hours).push('H')
        } else {
            Seq::empty()
        }) + (if days > 0 || hours > 0 || minutes > 0 {
            pad2(minutes).push('M')
        } else {
            Seq::empty()
        }) + pad2(seconds).push('S')
    } else {
        Seq::empty()
    }
}

/// The text Sentinel's API takes for a duration of `seconds`: `P`, the days,
/// the time (`PT01H00M00S`, `PT30M00S`, `P1D`), `PT0S` for none.
pub open spec fn sentinel_text(seconds: u64) -> Seq<char> {
    let days = (seconds / 86_400) as nat;
    let hours = ((seconds % 86_400) / 3600) as nat;
    let minutes = ((seconds % 3600) / 60) as nat;
    let rest = (seconds % 60) as nat;
    if days == 0 && hours == 0 && minutes == 0 && rest == 0 {
        seq!['P', 'T', '0', 'S']
    } else {
        seq!['P'] + sentinel_date(days) + sentinel_time(days, hours, minutes, rest)
    }
}

/// Two digits that read back as `n`.
proof fn lemma_pad2(n: nat)
    requires
        n < 100,
    ensures
        is_digits(pad2(n)),
        dec(pad2(n)) == n,
{
    let s = pad2(n);
    let a = (n / 10) as u8;
    let b = (n % 10) as u8;
    assert(digit_char(a) as nat == 48 + a);
    assert(digit_char(b) as nat == 48 + b);
    assert(n == (n / 10) * 10 + n % 10) by (nonlinear_arith);
    reveal_with_fuel(dec, 3);
    assert(s.drop_last() =~= seq![digit_char(a)]);
    assert(s.drop_last().drop_last() =~= Seq::<char>::empty());
    assert(s.last() == digit_char(b));
    assert(dec(s.drop_last()) == a as nat);
    assert(dec(s) == a * 10 + b);
}

/// Reading a text is reading its first part, then the rest.
proof fn lemma_iso_from_append(s: IsoRun, a: Seq<char>, b: Seq<char>, weeks: bool, any_case: bool)
    ensures
        iso_from(s, a + b, weeks, any_case) == (match iso_from(s, a, weeks, any_case) {
            Some(m) => iso_from(m, b, weeks, any_case),
            None => None,
        }),
    decreases a.len(),
{
    reveal_with_fuel(iso_from, 2);
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b)[0] == a[0]);
        assert((a + b).drop_first() =~= a.drop_first() + b);
        match iso_step(s, a[0], weeks, any_case) {
            Some(n) => lemma_iso_from_append(n, a.drop_first(), b, weeks, any_case),
            None => {},
        }
    }
}

/// Only ASCII digits.
pub open spec fn digits_only(s: Seq<char>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> '0' <= #[trigger] s[i] <= '9'
}

/// Digits add to the part being read: the number they write.
proof fn lemma_iso_digits(st: IsoRun, ds: Seq<char>, weeks: bool, any_case: bool)
    requires
        digits_only(ds),
        st.run.amount == 0,
    ensures
        iso_from(st, ds, weeks, any_case) == Some(
            IsoRun {
                run: Run { amount: dec(ds), digits: st.run.digits || ds.len() > 0, ..st.run },
                time: st.time,
                ends_t: if ds.len() == 0 {
                    st.ends_t
                } else {
                    false
                },
            },
        ),
    decreases ds.len(),
{
    reveal_with_fuel(iso_from, 2);
    if ds.len() == 0 {
    } else {
        let p = ds.drop_last();
        let last = ds.last();
        assert(digits_only(p));
        lemma_iso_digits(st, p, weeks, any_case);
        assert(ds =~= p + seq![last]);
        lemma_iso_from_append(st, p, seq![last], weeks, any_case);
        assert('0' <= last <= '9');
        assert(!unit_is(last, 'T', any_case));
        assert(dec(ds) == dec(p) * 10 + (last as nat - '0' as nat) as nat);
    }
}

/// A part, `<digits><unit>`, adds its number times the unit's seconds, and
/// the next part may not use a unit before it.
proof fn lemma_iso_unit(
    st: IsoRun,
    ds: Seq<char>,
    u: char,
    rest: Seq<char>,
    weeks: bool,
    any_case: bool,
    at: nat,
)
    requires
        is_digits(ds),
        st.run.amount == 0,
        !st.run.digits,
        !('0' <= u && u <= '9'),
        unit_index(iso_units(st.time, weeks), u, any_case, st.run.next) == Some(at),
    ensures
        iso_from(st, ds + seq![u] + rest, weeks, any_case) == iso_from(
            IsoRun {
                run: Run {
                    total: (st.run.total + dec(ds) * iso_units(st.time, weeks)[at as int].1) as nat,
                    amount: 0,
                    digits: false,
                    next: (at + 1) as nat,
                    any: true,
                },
                time: st.time,
                ends_t: false,
            },
            rest,
            weeks,
            any_case,
        ),
{
    reveal_with_fuel(iso_from, 2);
    lemma_iso_digits(st, ds, weeks, any_case);
    lemma_iso_from_append(st, ds + seq![u], rest, weeks, any_case);
    lemma_iso_from_append(st, ds, seq![u], weeks, any_case);
}

/// The time of a duration, after the days: the `T`, the hours and minutes
/// where written, the seconds.
proof fn lemma_sentinel_time(st: IsoRun, days: nat, hours: nat, minutes: nat, seconds: nat)
    requires
        hours < 24,
        minutes < 60,
        seconds < 60,
        hours > 0 || minutes > 0 || seconds > 0,
        !st.time,
        !st.run.digits,
        st.run.amount == 0,
        !st.ends_t,
    ensures
        iso_from(st, sentinel_time(days, hours, minutes, seconds), true, true) == Some(
            IsoRun {
                run: Run {
                    total: (st.run.total + (if days > 0 || hours > 0 {
                        hours * 3600
                    } else {
                        0
                    }) + (if days > 0 || hours > 0 || minutes > 0 {
                        minutes * 60
                    } else {
                        0
                    }) + seconds) as nat,
                    amount: 0,
                    digits: false,
                    next: 3,
                    any: true,
                },
                time: true,
                ends_t: false,
            },
        ),
{
    reveal_with_fuel(iso_from, 2);
    reveal_with_fuel(unit_index, 4);
    lemma_pad2(hours);
    lemma_pad2(minutes);
    lemma_pad2(seconds);
    let wh = days > 0 || hours > 0;
    let wm = wh || minutes > 0;
    let hp = if wh {
        pad2(hours).push('H')
    } else {
        Seq::empty()
    };
    let mp = if wm {
        pad2(minutes).push('M')
    } else {
        Seq::empty()
    };
    let sp = pad2(seconds).push('S');
    let s1 = IsoRun { run: Run { next: 0, ..st.run }, time: true, ends_t: true };
    assert(unit_is('T', 'T', true));
    assert(sentinel_time(days, hours, minutes, seconds) =~= seq!['T'] + (hp + mp + sp));
    assert((seq!['T'] + (hp + mp + sp)).drop_first() =~= hp + mp + sp);
    assert(iso_step(st, 'T', true, true) == Some(s1));
    let whole = hp + mp + sp;
    assert(iso_from(st, sentinel_time(days, hours, minutes, seconds), true, true) == iso_from(
        s1,
        whole,
        true,
        true,
    ));
    // The hours.
    let s2 = if wh {
        IsoRun {
            run: Run {
                total: (st.run.total + hours * 3600) as nat,
                amount: 0,
                digits: false,
                next: 1,
                any: true,
            },
            time: true,
            ends_t: false,
        }
    } else {
        s1
    };
    let tail = mp + sp;
    if wh {
        assert(whole =~= pad2(hours) + seq!['H'] + tail);
        assert(unit_index(time_units(), 'H', true, 0) == Some(0nat));
        lemma_iso_unit(s1, pad2(hours), 'H', tail, true, true, 0);
    } else {
        assert(whole =~= tail);
    }
    assert(iso_from(s1, whole, true, true) == iso_from(s2, tail, true, true));
    // The minutes.
    let s3 = if wm {
        IsoRun {
            run: Run {
                total: (s2.run.total + minutes * 60) as nat,
                amount: 0,
                digits: false,
                next: 2,
                any: true,
            },
            time: true,
            ends_t: false,
        }
    } else {
        s2
    };
    if wm {
        assert(tail =~= pad2(minutes) + seq!['M'] + sp);
        assert(unit_index(time_units(), 'M', true, s2.run.next) == Some(1nat));
        lemma_iso_unit(s2, pad2(minutes), 'M', sp, true, true, 1);
    } else {
        assert(tail =~= sp);
    }
    assert(iso_from(s2, tail, true, true) == iso_from(s3, sp, true, true));
    // The seconds.
    assert(sp =~= pad2(seconds) + seq!['S'] + Seq::<char>::empty());
    assert(unit_index(time_units(), 'S', true, s3.run.next) == Some(2nat));
    lemma_iso_unit(s3, pad2(seconds), 'S', Seq::empty(), true, true, 2);
    assert(s3.time && s3.run.next <= 2);
    assert(iso_units(true, true)[2].1 == 1u64);
    assert(dec(pad2(seconds)) == seconds);
    let done = IsoRun {
        run: Run {
            total: (s3.run.total + seconds * 1) as nat,
            amount: 0,
            digits: false,
            next: 3,
            any: true,
        },
        time: true,
        ends_t: false,
    };
    assert(iso_from(s3, sp, true, true) == Some(done));
    assert(s3.run.total == st.run.total + (if wh {
        hours * 3600
    } else {
        0
    }) + (if wm {
        minutes * 60
    } else {
        0
    }));
}

/// Every duration up to the longest Sentinel takes is written as a text that
/// reads back as the same number of seconds.
// Measured: alone (`--verify-function lemma_sentinel_round_trip`, 1.3 s) this proves without a
// spun-off prover; in the module's shared prover it fails. Not `Chars::as_str`'s specification (the
// `suggest::rest` wrapper it replaced, put back, fails the same) and not the `re2` module (left
// out of the crate, it fails the same).
#[verifier::spinoff_prover]
pub proof fn lemma_sentinel_round_trip(seconds: u64)
    requires
        seconds <= SENTINEL_MAX_SECONDS,
    ensures
        iso_spec(sentinel_text(seconds), true, true, SENTINEL_MAX_SECONDS) == Ok::<
            u64,
            Iso8601Error,
        >(seconds),
{
    reveal_with_fuel(iso_from, 2);
    reveal_with_fuel(unit_index, 4);
    let days = (seconds / 86_400) as nat;
    let hours = ((seconds % 86_400) / 3600) as nat;
    let minutes = ((seconds % 3600) / 60) as nat;
    let rest = (seconds % 60) as nat;
    assert(hours < 24 && minutes < 60 && rest < 60);
    assert(seconds == days * 86_400 + hours * 3600 + minutes * 60 + rest) by (nonlinear_arith)
        requires
            days == (seconds / 86_400) as nat,
            hours == ((seconds % 86_400) / 3600) as nat,
            minutes == ((seconds % 3600) / 60) as nat,
            rest == (seconds % 60) as nat,
    ;
    let text = sentinel_text(seconds);
    let s0 = iso_start();
    assert(unit_is('P', 'P', true));
    if days == 0 && hours == 0 && minutes == 0 && rest == 0 {
        assert(text.drop_first() =~= seq!['T', '0', 'S']);
        let s1 = IsoRun { run: Run { next: 0, ..s0.run }, time: true, ends_t: true };
        assert(iso_step(s0, 'T', true, true) == Some(s1));
        assert(seq!['T', '0', 'S'].drop_first() =~= seq!['0'] + seq!['S'] + Seq::<char>::empty());
        assert(unit_index(time_units(), 'S', true, 0) == Some(2nat));
        reveal_with_fuel(dec, 3);
        assert(seq!['0'].drop_last() =~= Seq::<char>::empty());
        assert(dec(seq!['0']) == 0nat);
        assert(is_digits(seq!['0']));
        lemma_iso_unit(s1, seq!['0'], 'S', Seq::empty(), true, true, 2);
    } else {
        let dp = sentinel_date(days);
        let tp = sentinel_time(days, hours, minutes, rest);
        assert(text =~= seq!['P'] + (dp + tp));
        assert(text.drop_first() =~= dp + tp);
        let s1 = if days > 0 {
            IsoRun {
                run: Run {
                    total: (days * 86_400) as nat,
                    amount: 0,
                    digits: false,
                    next: 2,
                    any: true,
                },
                time: false,
                ends_t: false,
            }
        } else {
            s0
        };
        if days > 0 {
            lemma_decimal_text(days);
            assert(dp + tp =~= decimal_text(days) + seq!['D'] + tp);
            assert(unit_index(date_units(true), 'D', true, 0) == Some(1nat));
            lemma_iso_unit(s0, decimal_text(days), 'D', tp, true, true, 1);
        }
        if hours > 0 || minutes > 0 || rest > 0 {
            lemma_sentinel_time(s1, days, hours, minutes, rest);
        } else {
            assert(tp =~= Seq::<char>::empty());
        }
    }
}

/// [`SENTINEL`] itself reads what `sentinel_isoformat` writes: the lemma
/// above states the reading on literals (`true, true, SENTINEL_MAX_SECONDS`),
/// this one on the constant's own fields through `iso8601_spec`, the
/// reading [`Iso8601::seconds`] is proved to give, shorthand included (the
/// text starts with a `P`, which is no digit, so the shorthand takes none of
/// it). `SENTINEL`'s fields are pinned to those literals: a change to the
/// constant fails this proof (#3277). The writer uses no week and only upper
/// case, so `weeks` and `any_case` do not change the reading; the pin is
/// what keeps them as they are.
pub proof fn lemma_sentinel_const_round_trip(seconds: u64)
    requires
        seconds <= SENTINEL_MAX_SECONDS,
    ensures
        SENTINEL.weeks && SENTINEL.any_case && SENTINEL.shorthand,
        SENTINEL.max_seconds == SENTINEL_MAX_SECONDS,
        iso8601_spec(
            SENTINEL.weeks,
            SENTINEL.any_case,
            SENTINEL.shorthand,
            SENTINEL.max_seconds,
            sentinel_text(seconds),
        ) == Ok::<u64, Iso8601Error>(seconds),
{
    lemma_sentinel_round_trip(seconds);
    let text = sentinel_text(seconds);
    assert(text[0] == 'P');
    reveal_with_fuel(run_from, 2);
    assert(run_step(run_init(), 'P', shorthand_units(), false) is None);
    assert(run_from(run_init(), text, shorthand_units(), false) is None);
}

// ---------------------------------------------------------------------------
// Elastic's durations written and read back (#2947)
// ---------------------------------------------------------------------------
/// The shorthand unit (a position in `shorthand_units`) Elastic writes
/// `total` seconds in: the largest that holds it exactly, `s` for none.
pub open spec fn exact_unit(total: nat) -> nat {
    if total == 0 {
        3
    } else if total % 86_400 == 0 {
        0
    } else if total % 3600 == 0 {
        1
    } else if total % 60 == 0 {
        2
    } else {
        3
    }
}

/// `total` seconds as Elastic date math: the amount in the largest unit that
/// holds it exactly, then the unit (`6m`, `1h`, `61m`), `0s` for none.
pub open spec fn elastic_text(total: nat) -> Seq<char> {
    let unit = shorthand_units()[exact_unit(total) as int];
    decimal_text(total / (unit.1 as nat)).push(unit.0)
}

/// The unit `elastic_format` picks holds `total` exactly and is the largest
/// that does.
proof fn lemma_exact_unit(total: nat)
    ensures
        exact_unit(total) < 4,
        (shorthand_units()[exact_unit(total) as int].1 as nat) >= 1,
        total % (shorthand_units()[exact_unit(total) as int].1 as nat) == 0,
        forall|j: int|
            0 <= j < exact_unit(total) && total > 0 ==> total % (
            #[trigger] shorthand_units()[j].1 as nat) != 0,
{
    assert(shorthand_units()[0] == ('d', 86_400u64));
    assert(shorthand_units()[1] == ('h', 3600u64));
    assert(shorthand_units()[2] == ('m', 60u64));
    assert(shorthand_units()[3] == ('s', 1u64));
}

/// Reading a text is reading its first part, then the rest.
proof fn lemma_run_from_append(
    r: Run,
    a: Seq<char>,
    b: Seq<char>,
    units: Seq<(char, u64)>,
    any_case: bool,
)
    ensures
        run_from(r, a + b, units, any_case) == (match run_from(r, a, units, any_case) {
            Some(m) => run_from(m, b, units, any_case),
            None => None,
        }),
    decreases a.len(),
{
    reveal_with_fuel(run_from, 2);
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b)[0] == a[0]);
        assert((a + b).drop_first() =~= a.drop_first() + b);
        match run_step(r, a[0], units, any_case) {
            Some(n) => lemma_run_from_append(n, a.drop_first(), b, units, any_case),
            None => {},
        }
    }
}

/// Digits add to the part being read: the number they write.
proof fn lemma_run_digits(r: Run, ds: Seq<char>, units: Seq<(char, u64)>, any_case: bool)
    requires
        digits_only(ds),
        r.amount == 0,
    ensures
        run_from(r, ds, units, any_case) == Some(
            Run { amount: dec(ds), digits: r.digits || ds.len() > 0, ..r },
        ),
    decreases ds.len(),
{
    reveal_with_fuel(run_from, 2);
    if ds.len() > 0 {
        let p = ds.drop_last();
        let last = ds.last();
        assert(digits_only(p));
        lemma_run_digits(r, p, units, any_case);
        assert(ds =~= p + seq![last]);
        lemma_run_from_append(r, p, seq![last], units, any_case);
        assert('0' <= last <= '9');
        assert(dec(ds) == dec(p) * 10 + (last as nat - '0' as nat) as nat);
    }
}

/// A part, `<digits><unit>`, adds its number times the unit's seconds, and
/// the next part may not use a unit before it.
proof fn lemma_run_unit(
    r: Run,
    ds: Seq<char>,
    u: char,
    units: Seq<(char, u64)>,
    any_case: bool,
    at: nat,
)
    requires
        is_digits(ds),
        r.amount == 0,
        !r.digits,
        !('0' <= u && u <= '9'),
        unit_index(units, u, any_case, r.next) == Some(at),
    ensures
        run_from(r, ds + seq![u], units, any_case) == Some(
            Run {
                total: (r.total + dec(ds) * units[at as int].1) as nat,
                amount: 0,
                digits: false,
                next: (at + 1) as nat,
                any: true,
            },
        ),
{
    reveal_with_fuel(run_from, 2);
    lemma_run_digits(r, ds, units, any_case);
    lemma_run_from_append(r, ds, seq![u], units, any_case);
}

/// Every positive duration up to the longest Elastic takes is written as a
/// text that reads back as the same number of seconds.
pub proof fn lemma_elastic_round_trip(total: nat)
    requires
        0 < total <= ELASTIC_MAX_SECONDS,
    ensures
        elastic_spec(elastic_text(total), false) == Ok::<u128, DurationError>(total as u128),
{
    lemma_exact_unit(total);
    let at = exact_unit(total);
    let unit = shorthand_units()[at as int];
    let size = unit.1 as nat;
    let amount = total / size;
    assert(amount * size == total) by (nonlinear_arith)
        requires
            size >= 1,
            total % size == 0,
            amount == total / size,
    ;
    lemma_decimal_text(amount);
    let ds = decimal_text(amount);
    assert(shorthand_units()[0] == ('d', 86_400u64));
    assert(shorthand_units()[1] == ('h', 3600u64));
    assert(shorthand_units()[2] == ('m', 60u64));
    assert(shorthand_units()[3] == ('s', 1u64));
    reveal_with_fuel(unit_index, 5);
    assert(unit_index(shorthand_units(), unit.0, false, 0) == Some(at));
    assert(!('0' <= unit.0 && unit.0 <= '9'));
    lemma_run_unit(run_init(), ds, unit.0, shorthand_units(), false, at);
    assert(elastic_text(total) =~= ds + seq![unit.0]);
    assert(dec(ds) * (shorthand_units()[at as int].1 as nat) == total);
}

// ---------------------------------------------------------------------------
// Whole numbers, Defender's schedule, EQL's `maxspan` (#2607)
// ---------------------------------------------------------------------------
/// `str::parse::<u64>`'s grammar: an optional `+`, then one or more ASCII
/// digits whose number fits a `u64`.
pub open spec fn parse_u64_spec(s: Seq<char>) -> Option<u64> {
    let digits = if s.len() > 0 && s[0] == '+' {
        s.drop_first()
    } else {
        s
    };
    if is_digits(digits) && dec(digits) <= u64::MAX {
        Some(dec(digits) as u64)
    } else {
        None
    }
}

/// More digits never make a smaller number.
proof fn lemma_dec_grows(s: Seq<char>, k: int)
    requires
        0 <= k <= s.len(),
        forall|i: int| 0 <= i < s.len() ==> '0' <= #[trigger] s[i] <= '9',
    ensures
        dec(s.take(k)) <= dec(s),
    decreases s.len(),
{
    if k < s.len() {
        lemma_dec_grows(s.drop_last(), k);
        assert(s.drop_last().take(k) =~= s.take(k));
    } else {
        assert(s.take(k) =~= s);
    }
}

/// A prefix of `digits` past `u64::MAX` puts the whole past it, or is not
/// all digits.
proof fn lemma_parse_past(digits: Seq<char>, k: int)
    requires
        0 < k <= digits.len(),
        forall|j: int| 0 <= j < k - 1 ==> '0' <= #[trigger] digits[j] <= '9',
        dec(digits.take(k - 1)) * 10 + (digits[k - 1] as nat - '0' as nat) > u64::MAX,
        '0' <= digits[k - 1] <= '9',
    ensures
        !(is_digits(digits) && dec(digits) <= u64::MAX),
{
    assert(digits.take(k).drop_last() =~= digits.take(k - 1));
    if is_digits(digits) {
        lemma_dec_grows(digits, k);
    }
}

/// A positive whole number without a leading zero, as written: digits, the
/// first not `0`, that fit a `u64`.
pub open spec fn count_spec(s: Seq<char>) -> Option<u64> {
    if is_digits(s) && s[0] != '0' && dec(s) <= u64::MAX {
        Some(dec(s) as u64)
    } else {
        None
    }
}

/// One or more `0`s.
pub open spec fn zero_spec(s: Seq<char>) -> bool {
    s.len() > 0 && forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] == '0'
}

/// Digits whose first is not `0` write a positive number.
proof fn lemma_dec_positive(s: Seq<char>)
    requires
        is_digits(s),
        s[0] != '0',
    ensures
        dec(s) >= 1,
    decreases s.len(),
{
    if s.len() > 1 {
        lemma_dec_positive(s.drop_last());
    }
}

/// Only `0`s write zero.
proof fn lemma_dec_zero(s: Seq<char>)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] == '0',
    ensures
        dec(s) == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_dec_zero(s.drop_last());
    }
}

/// The schedule Graph's ISO 8601 duration imports as (`PT<n>H`, `PT<n>M` in
/// whole hours, `P<n>D`, or a zero one as `NRT`); `None` for a duration the
/// block cannot write.
pub open spec fn import_spec(iso: Seq<char>) -> Option<Schedule> {
    if iso.len() >= 2 && iso[0] == 'P' && iso[1] == 'T' {
        let time = iso.skip(2);
        if time.len() == 0 {
            None
        } else {
            let number = time.drop_last();
            let unit = time.last();
            if zero_spec(number) && (unit == 'S' || unit == 'M' || unit == 'H') {
                Some(Schedule::NearRealTime)
            } else if unit == 'H' {
                match count_spec(number) {
                    Some(n) => Some(Schedule::Hours(n)),
                    None => None,
                }
            } else if unit == 'M' {
                match count_spec(number) {
                    Some(n) => if n % 60 == 0 {
                        Some(Schedule::Hours((n / 60) as u64))
                    } else {
                        None
                    },
                    None => None,
                }
            } else {
                None
            }
        }
    } else if iso.len() >= 2 && iso[0] == 'P' && iso.last() == 'D' {
        let days = iso.subrange(1, iso.len() - 1);
        if zero_spec(days) {
            Some(Schedule::NearRealTime)
        } else {
            match count_spec(days) {
                Some(n) => Some(Schedule::Days(n)),
                None => None,
            }
        }
    } else {
        None
    }
}

/// The seconds an ISO 8601 duration of one part states: `PT<n>S`, `PT<n>M`,
/// `PT<n>H` or `P<n>D`, `n` any run of digits.
pub open spec fn iso_seconds(iso: Seq<char>) -> Option<int> {
    if iso.len() >= 3 && iso[0] == 'P' && iso[1] == 'T' && is_digits(
        iso.subrange(2, iso.len() - 1),
    ) {
        let n = dec(iso.subrange(2, iso.len() - 1)) as int;
        let unit = iso.last();
        if unit == 'S' {
            Some(n)
        } else if unit == 'M' {
            Some(n * 60)
        } else if unit == 'H' {
            Some(n * 3600)
        } else {
            None
        }
    } else if iso.len() >= 3 && iso[0] == 'P' && iso[1] != 'T' && iso.last() == 'D' && is_digits(
        iso.subrange(1, iso.len() - 1),
    ) {
        Some(dec(iso.subrange(1, iso.len() - 1)) as int * 86400)
    } else {
        None
    }
}

/// The seconds a schedule states.
pub open spec fn schedule_seconds(s: Schedule) -> int {
    match s {
        Schedule::NearRealTime => 0,
        Schedule::Hours(n) => n * 3600,
        Schedule::Days(n) => n * 86400,
    }
}

/// What the import writes is the same length of time, and `NRT` exactly
/// when that is zero.
pub proof fn lemma_import_seconds(iso: Seq<char>)
    requires
        import_spec(iso) is Some,
    ensures
        iso_seconds(iso) == Some(schedule_seconds(import_spec(iso)->Some_0)),
        (import_spec(iso)->Some_0 == Schedule::NearRealTime) <==> schedule_seconds(
            import_spec(iso)->Some_0,
        ) == 0,
        match import_spec(iso)->Some_0 {
            Schedule::NearRealTime => true,
            Schedule::Hours(n) => n > 0,
            Schedule::Days(n) => n > 0,
        },
{
    if iso.len() >= 2 && iso[0] == 'P' && iso[1] == 'T' {
        let time = iso.skip(2);
        let number = time.drop_last();
        assert(number =~= iso.subrange(2, iso.len() - 1));
        if zero_spec(number) {
            lemma_dec_zero(number);
        }
        if count_spec(number) is Some {
            lemma_dec_positive(number);
        }
    } else {
        let days = iso.subrange(1, iso.len() - 1);
        if zero_spec(days) {
            lemma_dec_zero(days);
        }
        if count_spec(days) is Some {
            lemma_dec_positive(days);
        }
    }
}

/// The digit `d` writes.
pub open spec fn digit_char(d: u8) -> char {
    (48 + d) as char
}

/// `n` in decimal, without a leading zero.
pub open spec fn decimal_text(n: nat) -> Seq<char>
    decreases n,
{
    if n < 10 {
        seq![digit_char(n as u8)]
    } else {
        decimal_text(n / 10).push(digit_char((n % 10) as u8))
    }
}

/// The text a schedule is written as: `NRT`, `<n>H` or `<n>D`.
pub open spec fn schedule_text(s: Schedule) -> Seq<char> {
    match s {
        Schedule::NearRealTime => seq!['N', 'R', 'T'],
        Schedule::Hours(n) => decimal_text(n as nat).push('H'),
        Schedule::Days(n) => decimal_text(n as nat).push('D'),
    }
}

/// The schedule `NRT`, `<n>H` or `<n>D` reads as (`n` a positive whole
/// number without a leading zero), as the block's reader takes it.
pub open spec fn read_spec(text: Seq<char>) -> Option<Schedule> {
    if text == seq!['N', 'R', 'T'] {
        Some(Schedule::NearRealTime)
    } else if text.len() == 0 {
        None
    } else {
        match count_spec(text.drop_last()) {
            Some(n) => if text.last() == 'H' {
                Some(Schedule::Hours(n))
            } else if text.last() == 'D' {
                Some(Schedule::Days(n))
            } else {
                None
            },
            None => None,
        }
    }
}

/// `decimal_text` writes digits, without a leading zero, that read back as
/// the number.
pub proof fn lemma_decimal_text(n: nat)
    ensures
        is_digits(decimal_text(n)),
        dec(decimal_text(n)) == n,
        n > 0 ==> decimal_text(n)[0] != '0',
    decreases n,
{
    let d = (n % 10) as u8;
    assert(digit_char(d) as nat == 48 + d);
    assert(n == (n / 10) * 10 + n % 10) by (nonlinear_arith);
    if n >= 10 {
        lemma_decimal_text(n / 10);
        let t = decimal_text(n / 10);
        assert(decimal_text(n).drop_last() =~= t);
        assert(decimal_text(n).last() == digit_char(d));
        assert(decimal_text(n)[0] == t[0]);
        let s = decimal_text(n);
        assert(dec(s) == dec(s.drop_last()) * 10 + (s.last() as nat - '0' as nat) as nat);
        assert(dec(s) == (n / 10) * 10 + d);
    } else {
        let s = decimal_text(n);
        assert(s.drop_last() =~= Seq::<char>::empty());
        assert(s.last() == digit_char(d));
        assert(dec(s) == dec(s.drop_last()) * 10 + (s.last() as nat - '0' as nat) as nat);
        assert(dec(s.drop_last()) == 0);
    }
}

/// Every schedule the import gives is written as a text the reader reads
/// back as that schedule.
pub proof fn lemma_schedule_round_trip(s: Schedule)
    requires
        match s {
            Schedule::NearRealTime => true,
            Schedule::Hours(n) => n > 0,
            Schedule::Days(n) => n > 0,
        },
    ensures
        read_spec(schedule_text(s)) == Some(s),
{
    match s {
        Schedule::NearRealTime => {},
        Schedule::Hours(n) => {
            lemma_decimal_text(n as nat);
            assert(schedule_text(s).drop_last() =~= decimal_text(n as nat));
            assert(schedule_text(s) != seq!['N', 'R', 'T']);
        },
        Schedule::Days(n) => {
            lemma_decimal_text(n as nat);
            assert(schedule_text(s).drop_last() =~= decimal_text(n as nat));
            assert(schedule_text(s) != seq!['N', 'R', 'T']);
        },
    }
}

/// The milliseconds one EQL `maxspan` unit stands for: `ms`, `s`, `m`, `h`,
/// `d`.
pub open spec fn maxspan_factor_spec(unit: Seq<char>) -> Option<u64> {
    if unit == seq!['m', 's'] {
        Some(1)
    } else if unit == seq!['s'] {
        Some(1_000)
    } else if unit == seq!['m'] {
        Some(60_000)
    } else if unit == seq!['h'] {
        Some(3_600_000)
    } else if unit == seq!['d'] {
        Some(86_400_000)
    } else {
        None
    }
}

/// A `maxspan` value and unit that `check_maxspan` (opentide-eql) accepts:
/// a whole number above zero as `str::parse::<u64>` reads it (no value
/// reads as the empty text), and a known unit.
pub open spec fn maxspan_valid(value: Option<Seq<char>>, unit: Option<Seq<char>>) -> bool {
    let text = match value {
        Some(v) => v,
        None => Seq::<char>::empty(),
    };
    &&& parse_u64_spec(text) matches Some(n) && n > 0
    &&& unit matches Some(u) && maxspan_factor_spec(u) is Some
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

    /// What `sentinel_isoformat` writes reads back as the same seconds
    /// (`lemma_sentinel_round_trip`, proved), in the shapes the writer has:
    /// days only, none, a time with and without the hours and the minutes.
    #[test]
    fn sentinel_writes_what_it_reads() {
        for (seconds, text) in [
            (0, "PT0S"),
            (1, "PT01S"),
            (59, "PT59S"),
            (60, "PT01M00S"),
            (1800, "PT30M00S"),
            (3600, "PT01H00M00S"),
            (3661, "PT01H01M01S"),
            (86_399, "PT23H59M59S"),
            (86_400, "P1D"),
            (90_000, "P1DT01H00M00S"),
            (86_400 + 1800, "P1DT00H30M00S"),
            (86_400 + 59, "P1DT00H00M59S"),
            (SENTINEL_MAX_SECONDS, "P999999999DT23H59M59S"),
        ] {
            assert_eq!(sentinel_isoformat(seconds), text);
            assert_eq!(SENTINEL.seconds(text), Ok(seconds), "{text}");
        }
        let mut seconds = 0;
        while seconds <= SENTINEL_MAX_SECONDS {
            let text = sentinel_isoformat(seconds);
            assert_eq!(SENTINEL.seconds(&text), Ok(seconds), "{text}");
            seconds += 4_320_000_037;
        }
    }

    /// What the two regular expressions give for `value`, bounded at
    /// `ELASTIC_MAX_SECONDS`: what `elastic_seconds` was before it read the
    /// text with `Iso8601` (kept as the test oracle, #2947).
    fn elastic_oracle(value: &str, allow_zero: bool) -> Result<u128, DurationError> {
        match duration_seconds(value, allow_zero) {
            Ok(seconds) if seconds > ELASTIC_MAX_SECONDS => Err(DurationError::TooLong),
            other => other,
        }
    }

    /// `elastic_seconds` (the proved reader) and the regular expressions agree
    /// on every text of up to four characters from the alphabet the grammar
    /// uses and the characters next to it, and on the long and edge cases.
    #[test]
    fn elastic_seconds_reads_what_the_patterns_match() {
        let alphabet: Vec<char> = "019dhmsDHMSPTW \u{7f}\u{0661}".chars().collect();
        let mut texts = vec![String::new()];
        let mut layer = vec![String::new()];
        for _ in 0..4 {
            layer = layer
                .iter()
                .flat_map(|text| alphabet.iter().map(move |c| format!("{text}{c}")))
                .collect();
            texts.extend(layer.iter().cloned());
        }
        for text in [
            "9223372036854775807s",
            "9223372036854775808s",
            "153722867280912930m",
            "153722867280912931m",
            "106751991167300d",
            "106751991167301d",
            "99999999999999999999999999999999999999999d",
            "000000000000000000000000000000000000001s",
            "1d1d",
            "1h1d",
            "P106751991167300D",
            "P106751991167301D",
            "PT9223372036854775807S",
            "PT9223372036854775808S",
            "P1DT1H1M1S",
            "P1T1H",
            "P1DT",
            "pt1h",
            "P1W",
            "5 m",
            "0s",
            "PT0S",
        ] {
            texts.push(text.to_owned());
        }
        for text in &texts {
            for allow_zero in [true, false] {
                assert_eq!(
                    elastic_seconds(text, allow_zero),
                    elastic_oracle(text, allow_zero),
                    "{text:?} (zero allowed: {allow_zero})"
                );
            }
        }
    }

    /// `elastic_format` writes the largest unit that holds the seconds
    /// exactly, and `elastic_seconds(elastic_date_math(v)) == elastic_seconds(v)`
    /// (`lemma_elastic_round_trip`, proved), in every shape and at the bounds.
    #[test]
    fn elastic_writes_what_it_reads() {
        for (seconds, text) in [
            (0, "0s"),
            (1, "1s"),
            (59, "59s"),
            (60, "1m"),
            (90, "90s"),
            (3600, "1h"),
            (3660, "61m"),
            (86_400, "1d"),
            (86_460, "1441m"),
            (90_000, "25h"),
            (i64::MAX.unsigned_abs(), "9223372036854775807s"),
        ] {
            assert_eq!(elastic_format(seconds), text);
            if seconds > 0 {
                assert_eq!(
                    elastic_seconds(text, false),
                    Ok(u128::from(seconds)),
                    "{text}"
                );
            }
        }
        let mut seconds = 1;
        while seconds <= i64::MAX.unsigned_abs() {
            let text = elastic_format(seconds);
            assert_eq!(
                elastic_seconds(&text, false),
                Ok(u128::from(seconds)),
                "{text}"
            );
            seconds += 92_233_720_368_547;
        }
        for value in [
            "5m", "300s", "PT1H", "P14D", "1d2h", "1h10m", "0090s", "P1DT1S",
        ] {
            let text = elastic_date_math(value).unwrap();
            assert_eq!(
                elastic_seconds(&text, false),
                elastic_seconds(value, false),
                "{value} written as {text}"
            );
        }
        assert_eq!(elastic_date_math("60m").as_deref(), Ok("1h"));
        assert_eq!(elastic_date_math("0s"), Err(DurationError::NotPositive));
        assert_eq!(elastic_date_math("5"), Err(DurationError::Format));
        assert_eq!(
            elastic_date_math("9223372036854775808s"),
            Err(DurationError::TooLong)
        );
    }

    /// The shorthand adds `<digits><unit>` parts up to a `u64` exactly
    /// (`Reader`, proved): the largest sum fits, one second more or a part
    /// that fits alone but not with another does not.
    #[test]
    fn shorthand_adds_up_exactly() {
        let wide = Iso8601 {
            weeks: false,
            any_case: false,
            shorthand: true,
            max_seconds: u64::MAX,
        };
        assert_eq!(wide.seconds("1d2h3m4s"), Ok(93_784));
        assert_eq!(wide.seconds("0d0h0m0s"), Ok(0));
        assert_eq!(wide.seconds("18446744073709551615s"), Ok(u64::MAX));
        assert_eq!(
            wide.seconds("18446744073709551616s"),
            Err(Iso8601Error::TooLong)
        );
        assert_eq!(
            wide.seconds("213503982334601d"),
            Ok(213_503_982_334_601 * 86_400)
        );
        assert_eq!(wide.seconds("213503982334601d25215s"), Ok(u64::MAX));
        assert_eq!(
            wide.seconds("213503982334601d25216s"),
            Err(Iso8601Error::TooLong)
        );
        assert_eq!(
            wide.seconds("18446744073709551615s1s"),
            Err(Iso8601Error::Format)
        );
        assert_eq!(
            wide.seconds("1d18446744073709551615s"),
            Err(Iso8601Error::TooLong)
        );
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

    /// `decimal_of` writes what `u64::to_string` writes.
    #[test]
    fn decimal_of_is_to_string() {
        for n in [0, 1, 9, 10, 100, 1_000_007, u64::MAX] {
            assert_eq!(super::decimal_of(n), n.to_string());
        }
    }

    /// `decimal_u64` reads what `str::parse::<u64>` reads.
    #[test]
    fn decimal_u64_is_str_parse() {
        for text in [
            "",
            "+",
            "-",
            "0",
            "+0",
            "-0",
            "007",
            "42",
            "+42",
            "4 2",
            "4.2",
            "1e3",
            "18446744073709551615",
            "+18446744073709551615",
            "18446744073709551616",
            "184467440737095516150",
            "٤٢",
            "4\u{1f600}",
        ] {
            assert_eq!(decimal_u64(text), text.parse::<u64>().ok(), "{text:?}");
        }
    }

    /// The Defender import and its reader: each duration's text, and the
    /// text read back as the same schedule.
    #[test]
    fn defender_schedules_round_trip() {
        for (iso, short) in [
            ("PT0S", Some("NRT")),
            ("PT0M", Some("NRT")),
            ("PT00H", Some("NRT")),
            ("P0D", Some("NRT")),
            ("PT1H", Some("1H")),
            ("PT24H", Some("24H")),
            ("PT120M", Some("2H")),
            ("PT90M", None),
            ("PT1S", None),
            ("P1D", Some("1D")),
            ("P18446744073709551615D", Some("18446744073709551615D")),
            ("P18446744073709551616D", None),
            ("PT01H", None),
            ("PT", None),
            ("PTH", None),
            ("P", None),
            ("PD", None),
            ("1H", None),
            ("", None),
            ("PT1é", None),
            ("P1é", None),
        ] {
            let written = short_duration(iso);
            assert_eq!(written.as_deref(), short, "{iso}");
            if let Some(text) = written {
                assert_eq!(read_schedule(&text), import_schedule(iso), "{iso}");
            }
        }
        for (text, read) in [
            ("NRT", Some(Schedule::NearRealTime)),
            ("NR", None),
            ("NRTT", None),
            ("3H", Some(Schedule::Hours(3))),
            ("3D", Some(Schedule::Days(3))),
            ("0H", None),
            ("03H", None),
            ("3h", None),
            ("H", None),
            ("3é", None),
        ] {
            assert_eq!(read_schedule(text), read, "{text}");
        }
    }

    /// `maxspan_millis`: the value times the unit, saturated, only for a
    /// positive value and a known unit.
    #[test]
    fn maxspans() {
        assert_eq!(maxspan_millis(Some("500"), Some("ms")), Some(500));
        assert_eq!(maxspan_millis(Some("2"), Some("h")), Some(7_200_000));
        assert_eq!(maxspan_millis(Some("+2"), Some("s")), Some(2_000));
        assert_eq!(
            maxspan_millis(Some("18446744073709551615"), Some("d")),
            Some(u64::MAX)
        );
        assert_eq!(maxspan_millis(Some("0"), Some("s")), None);
        assert_eq!(maxspan_millis(Some("1.5"), Some("s")), None);
        assert_eq!(maxspan_millis(None, Some("s")), None);
        assert_eq!(maxspan_millis(Some("5"), Some("w")), None);
        assert_eq!(maxspan_millis(Some("5"), None), None);
    }
}
