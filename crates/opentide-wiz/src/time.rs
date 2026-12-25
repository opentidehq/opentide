//! Verus: proved in #5173
//!
//! specs/platforms/wiz-1.0.md: "a time that is not RFC 3339".
//!
//! The `date-time` of RFC 3339 section 5.6, with its ranges (section 5.7), `T` and `Z`
//! in upper case.
#![expect(
    clippy::cast_lossless,
    reason = "the proved form: Verus has no specification of what the lint asks for"
)]

use vstd::prelude::*;

/// The ASCII digit at `i`, as its value.
#[verus_spec(r => ensures r == digit(b@, i as int))]
pub(crate) fn digit_at(b: &[u8], i: usize) -> Option<u32> {
    if i < b.len() && b'0' <= b[i] && b[i] <= b'9' {
        Some(u32::from(b[i] - b'0'))
    } else {
        None
    }
}

/// Two digits at `i`, as a number.
#[verus_spec(r =>
    ensures
        r == two(b@, i as int),
        r matches Some(v) ==> v <= 99,
)]
fn two_at(b: &[u8], i: usize) -> Option<u32> {
    if i >= b.len() {
        return None;
    }
    let tens = digit_at(b, i)?;
    let units = digit_at(b, i + 1)?;
    Some(tens * 10 + units)
}

/// Whether the byte at `i` is `want`.
#[verus_spec(r => ensures r == byte_is(b@, i as int, want))]
fn is_at(b: &[u8], i: usize, want: u8) -> bool {
    i < b.len() && b[i] == want
}

/// The days of `month` (1 to 12) in `year`.
#[expect(
    clippy::manual_is_multiple_of,
    reason = "Verus has no specification of `u32::is_multiple_of`"
)]
#[verus_spec(r => ensures r == days_in(year as int, month as int))]
fn days_in_month(year: u32, month: u32) -> u32 {
    if month == 2 {
        if year % 4 == 0 && (year % 100 != 0 || year % 400 == 0) {
            29
        } else {
            28
        }
    } else if month == 4 || month == 6 || month == 9 || month == 11 {
        30
    } else {
        31
    }
}

#[expect(
    clippy::manual_range_contains,
    reason = "Verus has no specification of `RangeInclusive::contains`"
)]
/// Whether `yyyy-mm-dd` is a date, at the start of `b`.
#[verus_spec(r => ensures r == date(b@))]
fn is_date(b: &[u8]) -> bool {
    if b.len() < 10 || !is_at(b, 4, b'-') || !is_at(b, 7, b'-') {
        return false;
    }
    let (Some(century), Some(years), Some(month), Some(day)) =
        (two_at(b, 0), two_at(b, 2), two_at(b, 5), two_at(b, 8))
    else {
        return false;
    };
    1 <= month && month <= 12 && 1 <= day && day <= days_in_month(century * 100 + years, month)
}

/// Whether `Thh:mm:ss` is at byte 10.
#[verus_spec(r => ensures r == clock(b@))]
fn is_clock(b: &[u8]) -> bool {
    if b.len() < 19 || !is_at(b, 10, b'T') || !is_at(b, 13, b':') || !is_at(b, 16, b':') {
        return false;
    }
    let (Some(hour), Some(minute), Some(second)) = (two_at(b, 11), two_at(b, 14), two_at(b, 17))
    else {
        return false;
    };
    hour <= 23 && minute <= 59 && second <= 60
}

/// Whether the text from `at` is `Z` or `+hh:mm` or `-hh:mm`, and nothing more.
#[verus_spec(r =>
    requires at <= b@.len(),
    ensures r == offset(b@, at as int),
)]
fn is_offset(b: &[u8], at: usize) -> bool {
    let left = b.len() - at;
    if left == 1 {
        return b[at] == b'Z';
    }
    if left != 6 || !(b[at] == b'+' || b[at] == b'-') || b[at + 3] != b':' {
        return false;
    }
    let (Some(hour), Some(minute)) = (two_at(b, at + 1), two_at(b, at + 4)) else {
        return false;
    };
    hour <= 23 && minute <= 59
}

/// Whether `b` is an RFC 3339 time.
#[must_use]
#[verus_spec(r => ensures r == rfc3339(b@))]
pub fn is_rfc3339(b: &[u8]) -> bool {
    if !is_date(b) || !is_clock(b) {
        return false;
    }
    let mut at = 19;
    if is_at(b, 19, b'.') {
        at = 20;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                20 <= at <= b@.len(),
                fraction_end(b@, 20) == fraction_end(b@, at as int),
            decreases b@.len() - at,
        ))]
        while at < b.len() && digit_at(b, at).is_some() {
            at += 1;
        }
        if at == 20 {
            return false;
        }
    }
    is_offset(b, at)
}

/// The instant of an RFC 3339 time, in nanoseconds from a fixed origin; `None` for any
/// other text, for a leap second and for more than nine digits of fraction.
#[verus_spec(r =>
    ensures
        r matches Some(v) ==> instant(b@) == Some(v as int),
        r is None ==> instant(b@) is None,
)]
pub(crate) fn instant_of(b: &[u8]) -> Option<i128> {
    if !is_rfc3339(b) {
        return None;
    }
    let century = two_at(b, 0)?;
    let years = two_at(b, 2)?;
    let month = two_at(b, 5)?;
    let day = two_at(b, 8)?;
    let hour = two_at(b, 11)?;
    let minute = two_at(b, 14)?;
    let second = two_at(b, 17)?;
    if second == 60 {
        return None;
    }
    let mut nanos: u64 = 0;
    let n = b.len();
    if is_at(b, 19, b'.') {
        let mut at = 20;
        let mut weight: u64 = 100_000_000;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                20 <= at <= b@.len(),
                rfc3339(b@),
                byte_is(b@, 19, 46u8),
                two(b@, 17) == Some(second),
                second != 60,
                weight <= 100_000_000,
                nanos + 10 * weight <= 1_000_000_000,
                fraction(b@, 20, 100_000_000) == match fraction(b@, at as int, weight) {
                    Some(rest) => Some((nanos + rest) as u64),
                    None => None::<u64>,
                },
            decreases b@.len() - at,
        ))]
        while at < b.len() && digit_at(b, at).is_some() {
            let d = digit_at(b, at)?;
            if weight == 0 {
                return None;
            }
            proof! {
                lemma_fraction_bound(b@, at + 1, weight / 10);
                assert(d * weight <= 9 * weight) by (nonlinear_arith)
                    requires d <= 9;
            }
            nanos += d as u64 * weight;
            weight /= 10;
            at += 1;
        }
    }
    let mut offset: i64 = 0;
    if n >= 6 && !is_at(b, n - 1, b'Z') {
        let hours = two_at(b, n - 5)?;
        let minutes = two_at(b, n - 2)?;
        offset = hours as i64 * 3600 + minutes as i64 * 60;
        if is_at(b, n - 6, b'-') {
            offset = -offset;
        }
    }
    let year = century * 100 + years;
    let y: u32 = if month <= 2 { year + 399 } else { year + 400 };
    let days: u32 = y * 365 + y / 4 - y / 100 + y / 400 + (153 * ((month + 9) % 12) + 2) / 5 + day;
    let seconds: i64 =
        days as i64 * 86400 + hour as i64 * 3600 + minute as i64 * 60 + second as i64 - offset;
    Some(seconds as i128 * 1_000_000_000 + nanos as i128)
}

verus! {

/// The digits from `i` as nanoseconds, the first of weight `w`; `None` past the ninth.
pub open spec fn fraction(b: Seq<u8>, i: int, w: u64) -> Option<u64>
    decreases b.len() - i,
{
    if i < b.len() && digit(b, i) is Some {
        if w == 0 {
            None
        } else {
            match fraction(b, i + 1, w / 10) {
                Some(rest) => Some((digit(b, i)->Some_0 * w + rest) as u64),
                None => None,
            }
        }
    } else {
        Some(0)
    }
}

proof fn lemma_fraction_bound(b: Seq<u8>, i: int, w: u64)
    requires
        w <= 100_000_000,
    ensures
        fraction(b, i, w) matches Some(v) ==> v <= 10 * w,
    decreases b.len() - i,
{
    if i < b.len() && digit(b, i) is Some && w != 0 {
        lemma_fraction_bound(b, i + 1, w / 10);
        let d = digit(b, i)->Some_0;
        assert(d * w <= 9 * w) by (nonlinear_arith)
            requires
                d <= 9,
        ;
    }
}

/// The offset from UTC in seconds: the last six characters, unless the text ends with `Z`.
pub open spec fn offset_seconds(b: Seq<u8>) -> Option<int> {
    let n = b.len() as int;
    if n >= 6 && !byte_is(b, n - 1, 90u8) {
        match (two(b, n - 5), two(b, n - 2)) {
            (Some(h), Some(m)) => Some(
                if byte_is(b, n - 6, 45u8) {
                    -(h * 3600 + m * 60)
                } else {
                    h * 3600 + m * 60
                },
            ),
            _ => None,
        }
    } else {
        Some(0int)
    }
}

/// Days from a fixed origin (Howard Hinnant's days-from-civil, shifted by 400 years).
pub open spec fn days_of(year: int, month: int, day: int) -> int {
    let y = if month <= 2 {
        year + 399
    } else {
        year + 400
    };
    y * 365 + y / 4 - y / 100 + y / 400 + (153 * ((month + 9) % 12) + 2) / 5 + day
}

/// The instant of a time: see `instant_of`.
pub open spec fn instant(b: Seq<u8>) -> Option<int> {
    let nanos = if byte_is(b, 19, 46u8) {
        fraction(b, 20, 100_000_000)
    } else {
        Some(0u64)
    };
    if !rfc3339(b) || two(b, 17) == Some(60u32) || nanos is None || offset_seconds(b) is None {
        None
    } else {
        let days = days_of(
            two(b, 0)->Some_0 * 100 + two(b, 2)->Some_0,
            two(b, 5)->Some_0 as int,
            two(b, 8)->Some_0 as int,
        );
        let seconds = days * 86400 + two(b, 11)->Some_0 * 3600 + two(b, 14)->Some_0 * 60 + two(
            b,
            17,
        )->Some_0 - offset_seconds(b)->Some_0;
        Some(seconds * 1_000_000_000 + nanos->Some_0)
    }
}

/// The digit at `i`.
pub open spec fn digit(b: Seq<u8>, i: int) -> Option<u32> {
    if 0 <= i < b.len() && 48 <= b[i] <= 57 {
        Some((b[i] - 48) as u32)
    } else {
        None
    }
}

/// Two digits at `i`.
pub open spec fn two(b: Seq<u8>, i: int) -> Option<u32> {
    if digit(b, i) is Some && digit(b, i + 1) is Some {
        Some((digit(b, i)->Some_0 * 10 + digit(b, i + 1)->Some_0) as u32)
    } else {
        None
    }
}

/// The byte at `i` is `want`.
pub open spec fn byte_is(b: Seq<u8>, i: int, want: u8) -> bool {
    0 <= i < b.len() && b[i] == want
}

/// The days of a month, with the Gregorian leap rule (RFC 3339 appendix C).
pub open spec fn days_in(year: int, month: int) -> u32 {
    if month == 2 {
        if year % 4 == 0 && (year % 100 != 0 || year % 400 == 0) {
            29
        } else {
            28
        }
    } else if month == 4 || month == 6 || month == 9 || month == 11 {
        30
    } else {
        31
    }
}

/// `full-date`.
pub open spec fn date(b: Seq<u8>) -> bool {
    &&& b.len() >= 10
    &&& byte_is(b, 4, 45u8) && byte_is(b, 7, 45u8)
    &&& two(b, 0) is Some && two(b, 2) is Some
    &&& two(b, 5) is Some && 1 <= two(b, 5)->Some_0 <= 12
    &&& two(b, 8) is Some && 1 <= two(b, 8)->Some_0 <= days_in(
        two(b, 0)->Some_0 * 100 + two(b, 2)->Some_0,
        two(b, 5)->Some_0 as int,
    )
}

/// `T` and `partial-time` without its fraction.
pub open spec fn clock(b: Seq<u8>) -> bool {
    &&& b.len() >= 19
    &&& byte_is(b, 10, 84u8) && byte_is(b, 13, 58u8) && byte_is(b, 16, 58u8)
    &&& two(b, 11) matches Some(hour) && hour <= 23
    &&& two(b, 14) matches Some(minute) && minute <= 59
    &&& two(b, 17) matches Some(second) && second <= 60
}

/// Where the digits from `i` end.
pub open spec fn fraction_end(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if digit(b, i) is Some {
        fraction_end(b, i + 1)
    } else {
        i
    }
}

/// `time-offset`, ending the text.
pub open spec fn offset(b: Seq<u8>, at: int) -> bool {
    ||| b.len() - at == 1 && b[at] == 90u8
    ||| {
        &&& b.len() - at == 6
        &&& b[at] == 43u8 || b[at] == 45u8
        &&& b[at + 3] == 58u8
        &&& two(b, at + 1) matches Some(hour) && hour <= 23
        &&& two(b, at + 4) matches Some(minute) && minute <= 59
    }
}

/// `date-time`: the date, the clock, an optional `.` with at least one digit, the offset.
pub open spec fn rfc3339(b: Seq<u8>) -> bool {
    &&& date(b) && clock(b)
    &&& if byte_is(b, 19, 46u8) {
        fraction_end(b, 20) > 20 && offset(b, fraction_end(b, 20))
    } else {
        offset(b, 19)
    }
}

} // verus!
