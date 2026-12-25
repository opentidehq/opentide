//! `date_diff` and `date_part` on the clocks of a zone (specs/mir.md,
//! "Functions").
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::function as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::towards_zero;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    Civil as Means, civil as formal_civil, day_number, fixed_offset, second, two_digits,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use opentide_semantics::words::{DateCount, DatePart, DateUnit};

use crate::as_text::{date_of, parted, seconds};
use crate::read::characters;
use crate::zone::{Clocks, ahead};
#[cfg(verus_keep_ghost)]
use crate::zone::{is_clock, lemma_clock};

/// A date and a time of day.
#[verus_verify]
pub(crate) struct Civil {
    /// The year.
    pub(crate) year: i64,
    /// The month, from 1.
    pub(crate) month: i64,
    /// The day of the month, from 1.
    pub(crate) day: i64,
    /// The second of the day.
    pub(crate) second: i64,
    /// The nanosecond of the second.
    pub(crate) nano: i64,
}

verus! {

/// What it is to the definition.
pub(crate) open(crate) spec fn means(of: Civil) -> Means {
    Means {
        year: of.year as int,
        month: of.month as int,
        day: of.day as int,
        second: of.second as int,
        nano: of.nano as int,
    }
}

/// How large its parts are.
pub(crate) open(crate) spec fn small(of: Civil) -> bool {
    &&& 1000 <= of.year <= 3000
    &&& 0 <= of.month <= 20
    &&& 0 <= of.day <= 400
    &&& 0 <= of.second < 86400
    &&& 0 <= of.nano < 1_000_000_000
}

/// Whether the clocks of a zone are always so many seconds ahead of UTC.
pub open spec fn is_ahead(zone: Text, ahead: i64) -> bool {
    if zone == "UTC"@ {
        ahead == 0
    } else {
        fixed_offset(zone) == Some(ahead as int)
    }
}

} // verus!
/// The number two digits write.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => two_digits(tens, ones) == Some(n as int) && 0 <= n <= 99,
            None => two_digits(tens, ones) is None,
        },
)]
pub(crate) fn digits(tens: char, ones: char) -> Option<i64> {
    if '0' <= tens && tens <= '9' && '0' <= ones && ones <= '9' {
        Some(10 * (i64::from(tens as u32) - 48) + (i64::from(ones as u32) - 48))
    } else {
        None
    }
}

/// How many seconds the clocks of a zone are ahead of UTC, where that is the
/// same at every time: UTC itself, and an offset written `+hh:mm` or `-hh:mm`.
#[verus_spec(r =>
    ensures
        match r {
            Some(ahead) => is_ahead(zone@, ahead) && -86400 < ahead < 86400,
            None => zone@ != "UTC"@ && fixed_offset(zone@) is None,
        },
)]
pub fn fixed_zone(zone: &str) -> Option<i64> {
    if zone == "UTC" {
        return Some(0);
    }
    let s = characters(zone);
    if s.len() != 6 || (s[0] != '+' && s[0] != '-') || s[3] != ':' {
        return None;
    }
    let (Some(hours), Some(minutes)) = (digits(s[1], s[2]), digits(s[4], s[5])) else {
        return None;
    };
    if hours >= 24 || minutes >= 60 {
        return None;
    }
    let ahead = 3600 * hours + 60 * minutes;
    Some(if s[0] == '-' { -ahead } else { ahead })
}

/// What the clocks of a zone and the calendar show at a time.
#[verus_spec(r =>
    requires
        exists|zone: Text| is_clock(zone, *clock),
    ensures
        forall|zone: Text| is_clock(zone, *clock) ==> means(r) == #[trigger] formal_civil(zone, at as int),
        small(r),
        1 <= r.month <= 12,
        1 <= r.day <= 31,
)]
#[expect(clippy::cast_possible_wrap, reason = "every part is small")]
pub(crate) fn civil(at: i64, clock: &Clocks) -> Civil {
    let (whole, nano) = seconds(at);
    proof! { broadcast use lemma_clock; }
    let whole = whole + ahead(clock, whole);
    let (days, second) = parted(whole, 86400);
    proof! {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(whole as int, 86400);
        vstd::arithmetic::div_mod::lemma_mod_bound(whole as int, 86400);
    }
    let (year, month, day) = date_of(days);
    Civil {
        year: year as i64,
        month: month as i64,
        day: day as i64,
        second: second as i64,
        nano: nano as i64,
    }
}

/// The day of the epoch a date is.
#[verus_spec(r =>
    requires
        1000 <= year <= 3000,
        0 <= month <= 20,
        0 <= day <= 400,
    ensures
        r == day_number(year as int, month as int, day as int),
        -1_000_000 < r < 1_000_000,
)]
pub(crate) fn number_of(year: i64, month: i64, day: i64) -> i64 {
    let y = if month <= 2 { year - 1 } else { year };
    let since_march = (month + 9) % 12;
    365 * y + y / 4 - y / 100 + y / 400 + (153 * since_march + 2) / 5 + day - 1 - 719_468
}

/// The seconds since 1970-01-01.
#[verus_spec(r =>
    requires
        small(*of),
    ensures
        r == formal::wall(means(*of)),
        -100_000_000_000 < r < 100_000_000_000,
)]
fn wall(of: &Civil) -> i64 {
    number_of(of.year, of.month, of.day) * 86400 + of.second
}

/// The nanoseconds since the month began.
#[verus_spec(r =>
    requires
        small(*of),
    ensures
        r == (of.day * 86400 + of.second) * second() + of.nano,
)]
fn in_month(of: &Civil) -> i64 {
    (of.day * 86400 + of.second) * 1_000_000_000 + of.nano
}

/// A quotient without what is left, towards zero.
#[verus_spec(r =>
    requires
        size > 0,
        -0x1_0000_0000_0000_0000 < n < 0x1_0000_0000_0000_0000,
    ensures
        r == towards_zero(n as int, size as int),
        n >= 0 ==> 0 <= r <= n,
        n < 0 ==> n <= r <= 0,
)]
fn cut(n: i128, size: i128) -> i128 {
    proof! {
        let much = if n < 0 { -n } else { n as int };
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(much, size as int);
        vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(much, 1, size as int);
    }
    if n < 0 { -(-n / size) } else { n / size }
}

/// How many units long a unit is, in seconds.
#[verus_spec(r =>
    ensures
        r == match unit {
            DateUnit::Second => 1int,
            DateUnit::Minute => 60,
            DateUnit::Hour => 3600,
            DateUnit::Day => 86400,
            _ => 604800,
        },
)]
fn size_of(unit: DateUnit) -> i64 {
    match unit {
        DateUnit::Second => 1,
        DateUnit::Minute => 60,
        DateUnit::Hour => 3600,
        DateUnit::Day => 86400,
        _ => 604_800,
    }
}

/// How many starts of a unit lie before a time.
#[verus_spec(r =>
    requires
        small(*of),
    ensures
        ({
            let (size, shift) = (match unit {
                DateUnit::Second => 1int,
                DateUnit::Minute => 60,
                DateUnit::Hour => 3600,
                DateUnit::Day => 86400,
                _ => 604800,
            }, if unit is Week { 3int * 86400 } else { 0 });
            r == (formal::wall(means(*of)) + shift) / size
        }),
        -200_000_000_000 < r < 200_000_000_000,
)]
fn starts_before(of: &Civil, unit: DateUnit) -> i64 {
    let shift = if matches!(unit, DateUnit::Week) {
        3 * 86400
    } else {
        0
    };
    let (all, size) = (wall(of) + shift, size_of(unit));
    if size == 1 {
        proof! { assert(all as int / 1 == all as int); }
        return all;
    }
    proof! {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(all as int, size as int);
        vstd::arithmetic::div_mod::lemma_mod_bound(all as int, size as int);
        let q = all as int / size as int;
        assert(-200_000_000_000 < q < 200_000_000_000) by (nonlinear_arith)
            requires
                size * q + all % size == all,
                0 <= all % size < size,
                size > 1,
                -150_000_000_000 < all < 150_000_000_000;
    }
    parted(all, size).0
}

/// The months from one time to another: whole ones passed, or starts of a
/// month crossed.
#[verus_spec(r =>
    requires
        small(*x),
        small(*y),
    ensures
        ({
            let months = (y.year - x.year) * 12 + y.month - x.month;
            let from = (x.day * 86400 + x.second) * second() + x.nano;
            let to = (y.day * 86400 + y.second) * second() + y.nano;
            &&& r.0 == months
            &&& r.1 == if months > 0 && to < from {
                months - 1
            } else if months < 0 && to > from {
                months + 1
            } else {
                months
            }
        }),
        -100_000 < r.0 < 100_000,
        -100_000 < r.1 < 100_000,
)]
fn months_between(x: &Civil, y: &Civil) -> (i64, i64) {
    let months = (y.year - x.year) * 12 + y.month - x.month;
    let (from, to) = (in_month(x), in_month(y));
    let passed = if months > 0 && to < from {
        months - 1
    } else if months < 0 && to > from {
        months + 1
    } else {
        months
    };
    (months, passed)
}

/// How many units of one length have passed, without what is left.
#[verus_spec(r =>
    ensures
        r == towards_zero(b - a, match unit {
            DateUnit::Second => 1int,
            DateUnit::Minute => 60,
            DateUnit::Hour => 3600,
            DateUnit::Day => 86400,
            _ => 604800,
        } * second()),
)]
#[expect(
    clippy::cast_possible_truncation,
    reason = "at most the 2^64 / 10^9 seconds there are"
)]
fn units_between(a: i64, b: i64, unit: DateUnit) -> i64 {
    let size = i128::from(size_of(unit)) * 1_000_000_000;
    let much = i128::from(b) - i128::from(a);
    let out = cut(much, size);
    proof! {
        let n = if much < 0 { -much } else { much as int };
        let q = n / size as int;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, size as int);
        vstd::arithmetic::div_mod::lemma_mod_bound(n, size as int);
        assert(q <= 18_446_744_074) by (nonlinear_arith)
            requires
                size * q + n % size as int == n,
                0 <= n % size as int,
                n < 0x1_0000_0000_0000_0000,
                size >= 1_000_000_000;
    }
    out as i64
}

/// "Whole units passed, or unit boundaries crossed", on the clocks of a zone.
/// Weeks start on Monday.
#[verus_verify(spinoff_prover, rlimit(20))]
#[verus_spec(r =>
    requires
        exists|zone: Text| is_clock(zone, *clock),
    ensures
        forall|zone: Text| is_clock(zone, *clock) ==> r == #[trigger] formal::date_diff(
            a as int,
            b as int,
            unit,
            count,
            zone,
        ),
)]
#[expect(clippy::cast_possible_truncation, reason = "there are few years")]
pub fn date_diff(a: i64, b: i64, unit: DateUnit, count: DateCount, clock: &Clocks) -> i64 {
    let (x, y) = (civil(a, clock), civil(b, clock));
    match (unit, count) {
        (DateUnit::Year, DateCount::Boundaries) => y.year - x.year,
        (DateUnit::Year, DateCount::Elapsed) => {
            cut(i128::from(months_between(&x, &y).1), 12) as i64
        }
        (DateUnit::Month, DateCount::Boundaries) => months_between(&x, &y).0,
        (DateUnit::Month, DateCount::Elapsed) => months_between(&x, &y).1,
        (_, DateCount::Boundaries) => starts_before(&y, unit) - starts_before(&x, unit),
        (_, DateCount::Elapsed) => units_between(a, b, unit),
    }
}

/// A part of a date, on the clocks of a zone.
#[verus_spec(r =>
    requires
        exists|zone: Text| is_clock(zone, *clock),
    ensures
        forall|zone: Text| is_clock(zone, *clock) ==> r == #[trigger] formal::date_part(at as int, part, zone),
)]
#[expect(clippy::cast_possible_wrap, reason = "a week has seven days")]
pub fn date_part(at: i64, part: DatePart, clock: &Clocks) -> i64 {
    let c = civil(at, clock);
    let day = number_of(c.year, c.month, c.day);
    match part {
        DatePart::Year => c.year,
        DatePart::Month => c.month,
        DatePart::Day => c.day,
        DatePart::Hour => c.second / 3600,
        DatePart::Minute => c.second / 60 % 60,
        DatePart::Second => c.second % 60,
        DatePart::Weekday => parted(day + 3, 7).1 as i64 + 1,
        DatePart::Yearday => day - number_of(c.year, 1, 1) + 1,
    }
}

/// The day of the epoch, and the second of that day, that clocks show at a time.
#[verus_spec(r =>
    requires
        exists|zone: Text| is_clock(zone, *clock),
    ensures
        forall|zone: Text| is_clock(zone, *clock) ==> ({
            let c = #[trigger] formal_civil(zone, at as int);
            r.0 == day_number(c.year, c.month, c.day) && r.1 == c.second
        }),
        -1_000_000 < r.0 < 1_000_000,
)]
pub(crate) fn on_clock(at: i64, clock: &Clocks) -> (i64, i64) {
    let c = civil(at, clock);
    (number_of(c.year, c.month, c.day), c.second)
}
