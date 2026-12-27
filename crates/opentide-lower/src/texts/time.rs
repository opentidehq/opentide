//! Times in the texts of a query, and moves of the time of the run.

use opentide_mir::spelled::{characters, day_of, days_of, digits, part, whole};
use vstd::prelude::*;

use super::number::place_of;

#[cfg(verus_keep_ghost)]
use opentide_semantics::address::place;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    day_number, digits_at, digits_value, fits, leading, month_days, number_at, read_fraction,
    second,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

#[cfg(verus_keep_ghost)]
use crate::indexed::Stands;

verus! {

/// The day of the epoch that a date is: `2024-03-06`, and the first of a month (`2024-03`)
/// or of a year (`2024`).
pub open spec fn day_in(date: Text) -> Option<int> {
    let (year, month, day) = (
        number_at(date, 0, 4) as int,
        if date.len() > 4 {
            number_at(date, 5, 2) as int
        } else {
            1
        },
        if date.len() > 7 {
            number_at(date, 8, 2) as int
        } else {
            1
        },
    );
    if !(date.len() == 4 || date.len() == 7 || date.len() == 10) || !digits_at(date, 0, 4) {
        None
    } else if date.len() > 4 && !(date[4] == '-' && digits_at(date, 5, 2)) {
        None
    } else if date.len() > 7 && !(date[7] == '-' && digits_at(date, 8, 2)) {
        None
    } else if 1 <= month <= 12 && 1 <= day <= month_days(year, month) {
        Some(day_number(year, month, day))
    } else {
        None
    }
}

/// The nanoseconds of the day that a time of day is: an hour, with its minutes, with its
/// seconds, and those with a fraction of nine digits or fewer.
pub open spec fn clock_in(clock: Text) -> Option<int> {
    let many = clock.len();
    let (minute, sec) = (
        if many > 2 {
            number_at(clock, 3, 2)
        } else {
            0
        },
        if many > 5 {
            number_at(clock, 6, 2)
        } else {
            0
        },
    );
    if !(many == 2 || many == 5 || many == 8 || 10 <= many <= 18) || !digits_at(clock, 0, 2) {
        None
    } else if many > 2 && !(clock[2] == ':' && digits_at(clock, 3, 2)) {
        None
    } else if many > 5 && !(clock[5] == ':' && digits_at(clock, 6, 2)) {
        None
    } else if many > 8 && !((clock[8] == '.' || clock[8] == ',') && digits_at(
        clock,
        9,
        (many - 9) as nat,
    )) {
        None
    } else if number_at(clock, 0, 2) < 24 && minute < 60 && sec < 60 {
        Some(
            (number_at(clock, 0, 2) * 3600 + minute * 60 + sec) * second() + if many > 8 {
                read_fraction(clock.skip(9)) as int
            } else {
                0
            },
        )
    } else {
        None
    }
}

/// How many seconds ahead of UTC a zone is: `Z` or nothing, or a sign, hours, minutes and
/// seconds, all with a `:` between them or none, and 18 hours at most.
pub open spec fn offset_in(zone: Text) -> Option<int> {
    let many = zone.len();
    let colons = many > 3 && zone[3] == ':';
    let (at_minutes, at_seconds): (int, int) = if colons {
        (4, 7)
    } else {
        (3, 5)
    };
    let has_minutes = many > 3;
    let has_seconds = if colons {
        many > 6
    } else {
        many > 5
    };
    let minutes = if has_minutes {
        number_at(zone, at_minutes, 2)
    } else {
        0
    };
    let seconds = if has_seconds {
        number_at(zone, at_seconds, 2)
    } else {
        0
    };
    let ahead = number_at(zone, 1, 2) * 3600 + minutes * 60 + seconds;
    if many == 0 || many == 1 && zone[0] == 'Z' {
        Some(0)
    } else if !(zone[0] == '+' || zone[0] == '-') || !(if colons {
        many == 6 || many == 9
    } else {
        many == 3 || many == 5 || many == 7
    }) {
        None
    } else if !digits_at(zone, 1, 2) || has_minutes && !digits_at(zone, at_minutes, 2)
        || has_seconds && !(digits_at(zone, at_seconds, 2) && (colons ==> zone[6] == ':')) {
        None
    } else if minutes < 60 && seconds < 60 && ahead <= 18 * 3600 {
        Some(
            if zone[0] == '-' {
                -ahead
            } else {
                ahead as int
            },
        )
    } else {
        None
    }
}

/// Where the zone of a time of day begins; its end where it has none.
pub open spec fn zone_at(time: Text) -> nat
    decreases time.len(),
{
    if time.len() == 0 || time[0] == 'Z' || time[0] == '+' || time[0] == '-' {
        0
    } else {
        1 + zone_at(time.skip(1))
    }
}

/// The nanoseconds from the epoch to the time a text is by
/// `strict_date_optional_time`: a date, or the first day of a month or a year, and after a
/// whole date a `T` with a time of day and its zone, or with nothing.
pub open spec fn time_from_epoch(text: Text) -> Option<int> {
    let at = place(text, 'T');
    if at >= text.len() {
        match day_in(text) {
            Some(day) => Some(day * 86400 * second()),
            None => None,
        }
    } else {
        let time = text.skip(at as int + 1);
        let zone = zone_at(time) as int;
        match (
            day_in(text.take(at as int)),
            clock_in(time.take(zone)),
            offset_in(time.skip(zone)),
        ) {
            (Some(day), _, _) if at == 10 && time.len() == 0 => Some(day * 86400 * second()),
            (Some(day), Some(clock), Some(ahead)) if at == 10 => Some(
                (day * 86400 - ahead) * second() + clock,
            ),
            _ => None,
        }
    }
}

/// The same, where 64 bits hold it.
pub closed spec fn instant_in(text: Text) -> Option<int> {
    match time_from_epoch(text) {
        Some(at) if fits(at) => Some(at),
        _ => None,
    }
}

/// How much time a text that is one leaves unsaid: a day, or what is under its hour, its
/// minute or its second. A fraction is cut to its milliseconds.
pub open spec fn width_in(text: Text) -> int {
    let at = place(text, 'T');
    let time = text.skip(at as int + 1);
    let many = zone_at(time);
    if at + 1 >= text.len() {
        86400 * second()
    } else if many == 2 {
        3600 * second()
    } else if many == 5 {
        60 * second()
    } else if many == 8 {
        second()
    } else {
        1_000_000
    }
}

/// The times a text stands for: a date is all of its day, a month and a year their first,
/// and a minute all of its seconds. One that no module can write a time of is beyond, and
/// one of which a module can write a part is not read.
pub closed spec fn date_in(text: Text) -> Option<Stands> {
    match time_from_epoch(text) {
        None => None,
        Some(at) => {
            let from = at - at % 1_000_000;
            let to = from + width_in(text);
            if fits(from) && fits(to) {
                Some(Stands::Span(from, to))
            } else if from > 0x7fff_ffff_ffff_ffff {
                Some(Stands::Beyond(true))
            } else if to <= -0x8000_0000_0000_0000 {
                Some(Stands::Beyond(false))
            } else {
                None
            }
        },
    }
}

/// Whether a text looks like a date, also one that is not read: a year alone is far more
/// often a number.
pub closed spec fn is_dated(text: Text) -> bool {
    if text.len() >= 3 && text.take(3) == "now"@ {
        text.len() == 3 || text[3] == '-' || text[3] == '+' || text[3] == '/' || text[3] == '|'
    } else {
        leading(text) == 4 && {
            ||| text.len() >= 6 && text[4] == '|' && text[5] == '|'
            ||| text.len() >= 7 && text[4] == '-' && digits_at(text, 5, 2) && (text.len() == 7
                || text[7] == '-' || text[7] == '|')
        }
    }
}

/// The nanoseconds of a unit of date math. A month and a year follow a calendar, and are
/// none.
pub open spec fn unit_in(c: char) -> Option<int> {
    if c == 's' {
        Some(second())
    } else if c == 'm' {
        Some(60 * second())
    } else if c == 'h' || c == 'H' {
        Some(3600 * second())
    } else if c == 'd' {
        Some(86400 * second())
    } else if c == 'w' {
        Some(604800 * second())
    } else {
        None
    }
}

/// What follows `now`, as moves of it: each a sign, a number that 32 bits hold, or 1 for
/// none, and a unit.
pub open spec fn moves_after(text: Text) -> Option<Seq<(bool, int)>>
    decreases text.len(),
{
    let many = leading(text.skip(1));
    let count = if many == 0 {
        1
    } else {
        digits_value(text.skip(1).take(many as int))
    };
    if text.len() == 0 {
        Some(Seq::empty())
    } else if !(text[0] == '+' || text[0] == '-') || many + 1 >= text.len() || count > 0x7fff_ffff {
        None
    } else {
        match (unit_in(text[many as int + 1]), moves_after(text.skip(many as int + 2))) {
            (Some(unit), Some(more)) if fits(count * unit) => Some(
                seq![(text[0] == '+', count * unit)] + more,
            ),
            _ => None,
        }
    }
}

/// How long some moves are together, whichever way each goes.
pub open spec fn reach(by: Seq<(bool, int)>) -> int
    decreases by.len(),
{
    if by.len() == 0 {
        0
    } else {
        reach(by.drop_last()) + by.last().1
    }
}

/// What moves the time of the run in `now-5m-30s`. None for a text that does not begin so,
/// and nothing in it where that is not read: a calendar's months, rounding (`now/d`), and
/// moves of more than 36,500 days together. A module's times end in 2262, and
/// Elasticsearch's do not: measured, every date is before `now+100000d`.
pub closed spec fn moves_in(text: Text) -> Option<Option<Seq<(bool, int)>>> {
    if text.len() >= 3 && text.take(3) == "now"@ {
        match moves_after(text.skip(3)) {
            Some(by) if reach(by) <= 36_500 * 86_400 * second() => Some(Some(by)),
            _ => Some(None),
        }
    } else {
        None
    }
}

/// The time in ISO 8601 that a text is in the one format of Graylog's own field,
/// `2024-03-06 10:17:36.123`.
pub closed spec fn iso_in(text: Text) -> Option<Text> {
    let iso = text.update(10, 'T');
    if text.len() == 23 && text[10] == ' ' && text[19] == '.' && digits_at(text, 20, 3)
        && instant_in(iso) is Some {
        Some(iso)
    } else {
        None
    }
}

} // verus!

verus! {

/// 10 to the power of n.
spec fn tens(n: nat) -> nat
    decreases n,
{
    if n == 0 {
        1
    } else {
        10 * tens((n - 1) as nat)
    }
}

} // verus!

/// The number that `many` digits write at a place, where they stand there.
#[verus_spec(r =>
    requires
        many <= 9,
    ensures
        match r {
            Some(n) => digits_at(s@, at as int, many as nat)
                && n == number_at(s@, at as int, many as nat) && n < tens(many as nat),
            None => !digits_at(s@, at as int, many as nat),
        },
)]
fn number(s: &[char], at: usize, many: usize) -> Option<u32> {
    if at > s.len() || s.len() - at < many {
        return None;
    }
    let mut n: u32 = 0;
    let mut i = 0;
    proof! { assert(s@.subrange(at as int, at as int) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= many <= 9,
            at + many <= s.len(),
            digits_at(s@, at as int, i as nat),
            n == digits_value(s@.subrange(at as int, at + i)),
            n < tens(i as nat),
        decreases many - i,
    ))]
    while i < many {
        let c = s[at + i];
        if !c.is_ascii_digit() {
            return None;
        }
        proof! {
            reveal_with_fuel(tens, 10);
            assert(s@.subrange(at as int, at + i + 1).drop_last() =~= s@.subrange(at as int, at + i));
        }
        n = 10 * n + (c as u32 - 48);
        i += 1;
    }
    Some(n)
}

/// The day of the epoch that a date is.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => day_in(s@) == Some(n as int) && -1_000_000 < n < 4_000_000,
            None => day_in(s@) is None,
        },
)]
fn day(s: &[char]) -> Option<i64> {
    let many = s.len();
    if !(many == 4 || many == 7 || many == 10) {
        return None;
    }
    proof! { reveal_with_fuel(tens, 5); }
    let year = number(s, 0, 4)?;
    let month = if many > 4 {
        if s[4] != '-' {
            return None;
        }
        number(s, 5, 2)?
    } else {
        1
    };
    let day = if many > 7 {
        if s[7] != '-' {
            return None;
        }
        number(s, 8, 2)?
    } else {
        1
    };
    if !(1..=12).contains(&month) || !(1..=days_of(year, month)).contains(&day) {
        return None;
    }
    Some(day_of(year, month, day))
}

/// The nanoseconds that the digits from a place to the end write after the point of a
/// second.
#[verus_spec(r =>
    requires
        at < s@.len() <= at + 9,
    ensures
        match r {
            Some(n) => digits_at(s@, at as int, (s@.len() - at) as nat)
                && n == read_fraction(s@.skip(at as int)) && n < 1_000_000_000,
            None => !digits_at(s@, at as int, (s@.len() - at) as nat),
        },
)]
fn fraction(s: &[char], at: usize) -> Option<u32> {
    let mut i = s.len() - at;
    let mut n = number(s, at, i)?;
    proof_decl! {
        let ghost all = s@.skip(at as int);
        let ghost mut read = s@.skip(at as int);
    }
    proof! { assert(all =~= s@.subrange(at as int, at + i)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= 9,
            read.len() == i,
            read_fraction(read) == read_fraction(all),
            n == digits_value(read),
            n < tens(i as nat),
        decreases 9 - i,
    ))]
    while i < 9 {
        proof! {
            reveal_with_fuel(tens, 10);
            assert(read.push('0').drop_last() =~= read);
            read = read.push('0');
        }
        n *= 10;
        i += 1;
    }
    proof! { reveal_with_fuel(tens, 10); }
    Some(n)
}

/// The nanoseconds of the day that a time of day is.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => clock_in(s@) == Some(n as int) && 0 <= n < 86_400_000_000_000,
            None => clock_in(s@) is None,
        },
)]
fn clock(s: &[char]) -> Option<i64> {
    let many = s.len();
    if !(many == 2 || many == 5 || many == 8 || (10..=18).contains(&many)) {
        return None;
    }
    proof! { reveal_with_fuel(tens, 3); }
    let hour = number(s, 0, 2)?;
    let minute = if many > 2 {
        if s[2] != ':' {
            return None;
        }
        number(s, 3, 2)?
    } else {
        0
    };
    let second = if many > 5 {
        if s[5] != ':' {
            return None;
        }
        number(s, 6, 2)?
    } else {
        0
    };
    let nano = if many > 8 {
        if !(s[8] == '.' || s[8] == ',') {
            return None;
        }
        fraction(s, 9)?
    } else {
        0
    };
    if hour >= 24 || minute >= 60 || second >= 60 {
        return None;
    }
    let seconds = i64::from(hour * 3600 + minute * 60 + second);
    Some(seconds * 1_000_000_000 + i64::from(nano))
}

/// How many seconds ahead of UTC a zone is.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => offset_in(s@) == Some(n as int) && -64_800 <= n <= 64_800,
            None => offset_in(s@) is None,
        },
)]
fn offset(s: &[char]) -> Option<i64> {
    let many = s.len();
    if many == 0 || many == 1 && s[0] == 'Z' {
        return Some(0);
    }
    if !(s[0] == '+' || s[0] == '-') {
        return None;
    }
    let colons = many > 3 && s[3] == ':';
    let shaped = if colons {
        many == 6 || many == 9
    } else {
        many == 3 || many == 5 || many == 7
    };
    if !shaped {
        return None;
    }
    // Where the minutes and the seconds stand, and the longest zone with no seconds.
    let (at_minutes, at_seconds, short) = if colons { (4, 7, 6) } else { (3, 5, 5) };
    proof! { reveal_with_fuel(tens, 3); }
    let hours = number(s, 1, 2)?;
    let minutes = if many > 3 {
        number(s, at_minutes, 2)?
    } else {
        0
    };
    let seconds = if many > short {
        if colons && s[6] != ':' {
            return None;
        }
        number(s, at_seconds, 2)?
    } else {
        0
    };
    let ahead = hours * 3600 + minutes * 60 + seconds;
    if minutes >= 60 || seconds >= 60 || ahead > 18 * 3600 {
        return None;
    }
    let ahead = i64::from(ahead);
    Some(if s[0] == '-' { -ahead } else { ahead })
}

/// Where the zone of a time of day begins.
#[verus_spec(r =>
    ensures
        r <= s@.len(),
        r == zone_at(s@),
)]
fn zone_of(s: &[char]) -> usize {
    let mut i = 0;
    proof! { assert(s@.skip(0) =~= s@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            zone_at(s@) == i + zone_at(s@.skip(i as int)),
        decreases s@.len() - i,
    ))]
    while i < s.len() && !matches!(s[i], 'Z' | '+' | '-') {
        proof! { assert(s@.skip(i as int).skip(1) =~= s@.skip(i + 1)); }
        i += 1;
    }
    i
}

/// The nanoseconds from the epoch to the time a text is, also one that 64 bits do not hold.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => time_from_epoch(s@) == Some(n as int)
                && -1_000_000_000_000_000_000_000 < n < 1_000_000_000_000_000_000_000,
            None => time_from_epoch(s@) is None,
        },
)]
fn from_epoch(s: &[char]) -> Option<i128> {
    let at = place_of(s, 'T');
    if at >= s.len() {
        let day = day(s)?;
        return Some(i128::from(day) * 86_400_000_000_000);
    }
    let time = &s[at + 1..];
    proof! {
        assert(time@ =~= s@.skip(at + 1));
    }
    let day = day(&s[..at])?;
    proof! {
        assert(s@.subrange(0, at as int) =~= s@.take(at as int));
    }
    if at != 10 {
        return None;
    }
    if time.is_empty() {
        return Some(i128::from(day) * 86_400_000_000_000);
    }
    let zone = zone_of(time);
    let clock = clock(&time[..zone])?;
    let ahead = offset(&time[zone..])?;
    proof! {
        assert(time@.subrange(0, zone as int) =~= time@.take(zone as int));
        assert(time@.subrange(zone as int, time@.len() as int) =~= time@.skip(zone as int));
    }
    Some((i128::from(day) * 86_400 - i128::from(ahead)) * 1_000_000_000 + i128::from(clock))
}

/// The instant a text is by `strict_date_optional_time`, where 64 bits hold it.
#[verus_spec(r =>
    ensures
        instant_in(text@) == match r {
            Some(n) => Some(n as int),
            None => None,
        },
)]
pub(crate) fn instant(text: &str) -> Option<i64> {
    let s = characters(text);
    let at = from_epoch(s.as_slice())?;
    i64::try_from(at).ok()
}

/// What a text that is a date stands for.
#[verus_verify]
#[derive(Clone, Copy)]
pub(crate) enum Date {
    /// Every time from one to another, that one left out.
    Span(i64, i64),
    /// A time after every one a module can write, or before.
    Beyond(bool),
}

/// How much time a text that is one leaves unsaid, in nanoseconds.
#[verus_spec(r =>
    ensures
        r == width_in(s@),
        0 < r <= 86_400_000_000_000,
)]
fn width(s: &[char]) -> i128 {
    let at = place_of(s, 'T');
    if s.len() - at <= 1 {
        return 86_400_000_000_000;
    }
    let time = &s[at + 1..];
    proof! { assert(time@ =~= s@.skip(at + 1)); }
    match zone_of(time) {
        2 => 3_600_000_000_000,
        5 => 60_000_000_000,
        8 => 1_000_000_000,
        _ => 1_000_000,
    }
}

/// The times a text stands for: a date is all of its day, a month and a year their first,
/// and a minute all of its seconds.
#[verus_spec(r =>
    ensures
        date_in(text@) == match r {
            Some(Date::Span(from, to)) => Some(Stands::Span(from as int, to as int)),
            Some(Date::Beyond(after)) => Some(Stands::Beyond(after)),
            None => None,
        },
)]
pub(crate) fn date(text: &str) -> Option<Date> {
    let s = characters(text);
    let s = s.as_slice();
    let at = from_epoch(s)?;
    // A fraction is cut to its milliseconds.
    let from = at - at.checked_rem_euclid(1_000_000)?;
    let to = from + width(s);
    match (i64::try_from(from), i64::try_from(to)) {
        (Ok(from), Ok(to)) => Some(Date::Span(from, to)),
        _ if from > i128::from(i64::MAX) => Some(Date::Beyond(true)),
        _ if to <= i128::from(i64::MIN) => Some(Date::Beyond(false)),
        _ => None,
    }
}

/// Whether a text begins with `now`.
#[verus_spec(r =>
    ensures
        r == (s@.len() >= 3 && s@.take(3) == "now"@),
)]
fn begins_now(s: &[char]) -> bool {
    proof! {
        reveal_strlit("now");
        if s@.len() >= 3 {
            assert(s@.take(3)[0] == s@[0] && s@.take(3)[1] == s@[1] && s@.take(3)[2] == s@[2]);
            if s@[0] == 'n' && s@[1] == 'o' && s@[2] == 'w' {
                assert(s@.take(3) =~= "now"@);
            }
        }
    }
    s.len() >= 3 && s[0] == 'n' && s[1] == 'o' && s[2] == 'w'
}

/// Whether a text looks like a date, also one that is not read.
#[verus_spec(r =>
    ensures
        r == is_dated(text@),
)]
pub(crate) fn dated(text: &str) -> bool {
    let s = characters(text);
    let s = s.as_slice();
    let many = s.len();
    if begins_now(s) {
        return many == 3 || matches!(s[3], '-' | '+' | '/' | '|');
    }
    proof! { assert(s@.skip(0) =~= s@); }
    if digits(s, 0) != 4 {
        return false;
    }
    let rounded = many >= 6 && s[4] == '|' && s[5] == '|';
    let month = many >= 7
        && s[4] == '-'
        && number(s, 5, 2).is_some()
        && (many == 7 || s[7] == '-' || s[7] == '|');
    rounded || month
}

/// What a text moves the time of the run by.
#[verus_verify]
pub(crate) enum Moves {
    /// It does not speak of it.
    None,
    /// It does so in a way that is not read.
    Unread,
    /// Whether each is added, and its length.
    By(Vec<(bool, i64)>),
}

verus! {

/// Some moves, as the definition has them.
pub open spec fn steps(of: Seq<(bool, i64)>) -> Seq<(bool, int)> {
    of.map_values(|one: (bool, i64)| (one.0, one.1 as int))
}

} // verus!

/// The nanoseconds of a unit of date math.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => unit_in(c) == Some(n as int),
            None => unit_in(c) is None,
        },
)]
fn unit_of(c: char) -> Option<i64> {
    match c {
        's' => Some(1_000_000_000),
        'm' => Some(60_000_000_000),
        'h' | 'H' => Some(3_600_000_000_000),
        'd' => Some(86_400_000_000_000),
        'w' => Some(604_800_000_000_000),
        _ => None,
    }
}

/// The move that starts at a place: whether it is added, its length, and where it ends.
#[verus_spec(r =>
    requires
        at < s@.len(),
    ensures
        match r {
            Some((adds, length, end)) => at < end <= s@.len()
                && moves_after(s@.skip(at as int)) == match moves_after(s@.skip(end as int)) {
                    Some(more) => Some(seq![(adds, length as int)] + more),
                    None => None,
                },
            None => moves_after(s@.skip(at as int)) is None,
        },
)]
fn one_move(s: &[char], at: usize) -> Option<(bool, i64, usize)> {
    proof_decl! { let ghost text = s@.skip(at as int); }
    let adds = match s[at] {
        '+' => true,
        '-' => false,
        _ => return None,
    };
    let end = digits(s, at + 1);
    proof! { assert(text.skip(1) =~= s@.skip(at + 1)); }
    if end == s.len() {
        return None;
    }
    proof! {
        assert(text.skip(1).take(end - at - 1) =~= s@.subrange(at + 1, end as int));
        assert(text.skip(end - at + 1) =~= s@.skip(end + 1));
    }
    // A number that 64 bits do not hold is past what 32 bits do.
    let count = if end == at + 1 {
        1
    } else {
        whole(s, at + 1, end)?
    };
    if count > 0x7fff_ffff {
        return None;
    }
    let unit = unit_of(s[end])?;
    let length = i64::try_from(count).ok()?.checked_mul(unit)?;
    Some((adds, length, end + 1))
}

/// What follows the `now` of a text, as moves of it.
#[verus_spec(r =>
    requires
        3 <= s@.len(),
    ensures
        match r {
            Some(by) => moves_after(s@.skip(3)) == Some(steps(by@)),
            None => moves_after(s@.skip(3)) is None,
        },
)]
fn after_now(s: &[char]) -> Option<Vec<(bool, i64)>> {
    let mut by: Vec<(bool, i64)> = Vec::new();
    let mut i = 3;
    proof! {
        assert(steps(by@) =~= Seq::empty());
        if moves_after(s@.skip(3)) is Some {
            assert(Seq::empty() + moves_after(s@.skip(3))->0 =~= moves_after(s@.skip(3))->0);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            3 <= i <= s@.len(),
            moves_after(s@.skip(3)) == match moves_after(s@.skip(i as int)) {
                Some(more) => Some(steps(by@) + more),
                None => None,
            },
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        let (adds, length, end) = one_move(s, i)?;
        proof_decl! { let ghost before = steps(by@); }
        by.push((adds, length));
        proof! {
            assert(steps(by@) =~= before.push((adds, length as int)));
            if moves_after(s@.skip(end as int)) is Some {
                let more = moves_after(s@.skip(end as int))->0;
                assert(before + (seq![(adds, length as int)] + more) =~= steps(by@) + more);
            }
        }
        i = end;
    }
    proof! { assert(steps(by@) + Seq::empty() =~= steps(by@)); }
    Some(by)
}

/// How long some moves are together.
#[verus_spec(r =>
    ensures
        r == reach(steps(by@)),
)]
fn reached(by: &[(bool, i64)]) -> i128 {
    let (mut all, mut i): (i128, usize) = (0, 0);
    proof! { assert(steps(by@.take(0)) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= by@.len(),
            all == reach(steps(by@.take(i as int))),
            -0x8000_0000_0000_0000 * i <= all <= 0x8000_0000_0000_0000 * i,
        decreases by@.len() - i,
    ))]
    while i < by.len() {
        proof! {
            let next = steps(by@.take(i + 1));
            assert(next.drop_last() =~= steps(by@.take(i as int)));
            assert(next.last().1 == by@[i as int].1);
        }
        all += i128::from(by[i].1);
        i += 1;
    }
    proof! { assert(by@.take(by@.len() as int) =~= by@); }
    all
}

/// What moves the time of the run in `now-5m-30s`. Months, years and rounding (`now/d`)
/// follow a calendar and are not read, nor are moves of more than 36,500 days.
#[verus_spec(r =>
    ensures
        moves_in(text@) == match r {
            Moves::By(by) => Some(Some(steps(by@))),
            Moves::Unread => Some(None),
            Moves::None => None,
        },
)]
pub(crate) fn moves(text: &str) -> Moves {
    let s = characters(text);
    let s = s.as_slice();
    if !begins_now(s) {
        return Moves::None;
    }
    match after_now(s) {
        Some(by) if reached(by.as_slice()) <= 3_153_600_000_000_000_000 => Moves::By(by),
        _ => Moves::Unread,
    }
}

/// The time in ISO 8601 that a text is in the one format of Graylog's own field.
#[verus_spec(r =>
    ensures
        iso_in(text@) == match r {
            Some(iso) => Some(iso@),
            None => None,
        },
)]
pub(crate) fn iso(text: &str) -> Option<String> {
    let mut s = characters(text);
    if s.len() != 23 || s[10] != ' ' || s[19] != '.' {
        return None;
    }
    number(s.as_slice(), 20, 3)?;
    s[10] = 'T';
    let at = from_epoch(s.as_slice())?;
    i64::try_from(at).ok()?;
    proof! {
        assert(s@ =~= text@.update(10, 'T'));
        assert(s@.subrange(0, s@.len() as int) =~= s@);
    }
    Some(part(s.as_slice(), 0, s.len()))
}

#[cfg(test)]
mod tests {
    use super::*;

    const SECOND: i64 = 1_000_000_000;
    const DAY: i64 = 86_400 * SECOND;
    /// The start of 2024-03-06.
    const SIXTH: i64 = 1_709_683_200 * SECOND;
    /// 10:17:36 of that day.
    const AT: i64 = 1_709_720_256 * SECOND;

    #[test]
    fn an_instant_is_read_as_elasticsearch_reads_it() {
        let hour = SIXTH + 36_000 * SECOND;
        for (text, at) in [
            ("1970", 0),
            ("1970-02", 31 * DAY),
            ("1970-01-02", DAY),
            ("2024", 1_704_067_200 * SECOND),
            ("2024-03", 1_709_251_200 * SECOND),
            ("2024-03-06", SIXTH),
            ("2024-03-06T", SIXTH),
            ("2024-03-06T10", hour),
            ("2024-03-06T10:17", hour + 1_020 * SECOND),
            ("2024-03-06T10:17:36", AT),
            ("2024-03-06T10:17:36.1", AT + 100_000_000),
            ("2024-03-06T10:17:36,5", AT + 500_000_000),
            ("2024-03-06T10:17:36.012", AT + 12_000_000),
            ("2024-03-06T10:17:36.123456789", AT + 123_456_789),
            ("2024-03-06T23:59:59", SIXTH + DAY - SECOND),
            ("2024-03-06T10Z", hour),
            ("2024-03-06T10+01", hour - 3_600 * SECOND),
            ("2024-03-06T10-01", hour + 3_600 * SECOND),
            ("2024-03-06T10+0130", hour - 5_400 * SECOND),
            ("2024-03-06T10+01:30", hour - 5_400 * SECOND),
            ("2024-03-06T10+013015", hour - 5_415 * SECOND),
            ("2024-03-06T10-01:30:15", hour + 5_415 * SECOND),
            ("2024-03-06T10+00:59:59", hour - 3_599 * SECOND),
            ("2024-03-06T10+18:00", hour - 64_800 * SECOND),
            ("2024-03-06T10-18:00:00", hour + 64_800 * SECOND),
            ("2024-02-29", 1_709_164_800 * SECOND),
            ("2000-02-29", 951_782_400 * SECOND),
            ("2262-04-11T23:47:16.854775807Z", i64::MAX),
            ("1677-09-21T00:12:43.145224192Z", i64::MIN),
        ] {
            assert_eq!(instant(text), Some(at), "{text}");
        }
    }

    #[test]
    fn what_elasticsearch_refuses_is_no_instant() {
        for text in [
            "",
            "202",
            "20240306",
            "24-03-06",
            "2024-3-06",
            "2024-03-6",
            "2024/03-06",
            "2024-03/06",
            "x024-03-06",
            "2024-x3-06",
            "2024-03-x6",
            "+2024-03-06",
            "now-1d",
            "1709720256",
            "2024-00",
            "2024-13",
            "2024-03-00",
            "2024-03-32",
            "2024-04-31",
            "2023-02-29",
            "2300-02-29",
            "2024-03T",
            "2024T10",
            "2024-03-06 10:17:36",
            "2024-03-06t10",
            "2024-03-06T10z",
            "2024-03-06TZ",
            "2024-03-06T1",
            "2024-03-06Tx0",
            "2024-03-06T24",
            "2024-03-06T10:1",
            "2024-03-06T10x17",
            "2024-03-06T10:x7",
            "2024-03-06T10:60",
            "2024-03-06T10:17x36",
            "2024-03-06T10:17:x6",
            "2024-03-06T10:17:60",
            "2024-03-06T10.5",
            "2024-03-06T10:17.5",
            "2024-03-06T10:17:36x1",
            "2024-03-06T10:17:36:1",
            "2024-03-06T10:17:36 Z",
            "2024-03-06T10:17:36.",
            "2024-03-06T10:17:36.x",
            "2024-03-06T10:17:36.1234567890",
            "2024-03-06T10+1",
            "2024-03-06T10+010",
            "2024-03-06T10+x1",
            "2024-03-06T10+01x0",
            "2024-03-06T10+01:x0",
            "2024-03-06T10+01:0015",
            "2024-03-06T10+01:00:3",
            "2024-03-06T10+01:00.15",
            "2024-03-06T10+01:00:x5",
            "2024-03-06T10+0100:00",
            "2024-03-06T10+01:60",
            "2024-03-06T10+01:00:60",
            "2024-03-06T10+18:00:01",
            "2024-03-06T10+19",
            "2024-03-06T10Z0",
            "2262-04-11T23:47:16.854775808Z",
            "1677-09-21T00:12:43.145224191Z",
        ] {
            assert_eq!(instant(text), None, "{text}");
        }
    }

    /// The span of a date, or whether it is after what a module writes.
    fn times(text: &str) -> Option<Result<(i64, i64), bool>> {
        date(text).map(|date| match date {
            Date::Span(from, to) => Ok((from, to)),
            Date::Beyond(after) => Err(after),
        })
    }

    #[test]
    fn a_date_is_all_that_it_leaves_unsaid() {
        let hour = SIXTH + 36_000 * SECOND;
        let minute = hour + 1_020 * SECOND;
        for (text, from, width) in [
            ("2024", 1_704_067_200 * SECOND, DAY),
            ("2024-03", 1_709_251_200 * SECOND, DAY),
            ("2024-03-06", SIXTH, DAY),
            ("2024-03-06T", SIXTH, DAY),
            ("2024-03-06T10", hour, 3_600 * SECOND),
            ("2024-03-06T10+01:00", hour - 3_600 * SECOND, 3_600 * SECOND),
            ("2024-03-06T10:17", minute, 60 * SECOND),
            ("2024-03-06T10:17Z", minute, 60 * SECOND),
            ("2024-03-06T10:17:36", AT, SECOND),
            ("2024-03-06T10:17:36-00:00", AT, SECOND),
            ("2024-03-06T10:17:36.1", AT + 100_000_000, 1_000_000),
            ("2024-03-06T10:17:36.1239999", AT + 123_000_000, 1_000_000),
            ("1969-12-31T23:59:59.9999999", -1_000_000, 1_000_000),
            (
                "2262-04-11T23:47:16.853Z",
                9_223_372_036_853_000_000,
                1_000_000,
            ),
            (
                "1677-09-21T00:12:43.146Z",
                -9_223_372_036_854_000_000,
                1_000_000,
            ),
        ] {
            assert_eq!(times(text), Some(Ok((from, from + width))), "{text}");
        }
    }

    #[test]
    fn a_date_past_64_bits_is_beyond_or_not_read() {
        for (text, read) in [
            ("9999-12-31", Some(Err(true))),
            ("2262-04-12", Some(Err(true))),
            ("2262-04-11T23:47:16.855Z", Some(Err(true))),
            ("2262-04-11T23:47:16.854Z", None),
            ("2262-04-11", None),
            ("1677-09-21", None),
            ("1677-09-21T00:12:43.145Z", None),
            ("1677-09-21T00:12:43.144Z", Some(Err(false))),
            ("1677-09-21T00:12:43Z", None),
            ("1677-09-20", Some(Err(false))),
            ("0000-01-01T10:00:00Z", Some(Err(false))),
            ("9999-13-31", None),
            ("now", None),
        ] {
            assert_eq!(times(text), read, "{text}");
        }
    }

    #[test]
    fn a_text_looks_like_a_date() {
        for text in [
            "now",
            "now/d",
            "now-1M",
            "now+1d",
            "now|x",
            "2024||",
            "2024||/y",
            "2024-03",
            "2024-13",
            "2024-03-06",
            "2024-03|",
            "2024-03-06||+1d",
        ] {
            assert!(dated(text), "{text}");
        }
        for text in [
            "", "no", "nowhere", "now1", "nxw", "noq", "new-1d", "2024", "202||x", "20244||",
            "2024|x", "2024x|", "2024|x|", "2024-1", "2024-a1", "2024-1a", "2024-abc", "2024-031",
            "2024/03", "x024-03", "10-20", "4624",
        ] {
            assert!(!dated(text), "{text}");
        }
    }

    #[test]
    fn date_math_moves_the_time_of_the_run() {
        for (text, by) in [
            ("now", vec![]),
            ("now-m", vec![(false, 60 * SECOND)]),
            ("now+1s", vec![(true, SECOND)]),
            ("now-1h", vec![(false, 3_600 * SECOND)]),
            ("now-1H", vec![(false, 3_600 * SECOND)]),
            ("now+2d", vec![(true, 2 * DAY)]),
            ("now-1w", vec![(false, 7 * DAY)]),
            (
                "now-15m+30s",
                vec![(false, 900 * SECOND), (true, 30 * SECOND)],
            ),
            ("now-2147483647s", vec![(false, 2_147_483_647 * SECOND)]),
            ("now+36500d", vec![(true, 36_500 * DAY)]),
        ] {
            assert!(
                matches!(moves(text), Moves::By(read) if read == by),
                "{text}"
            );
        }
    }

    #[test]
    fn other_date_math_is_not_read() {
        for text in [
            "nowhere",
            "now/d",
            "now-1M",
            "now-1y",
            "now-1d/d",
            "now-",
            "now+",
            "now-5",
            "now5m",
            "now*5m",
            "now-1s-",
            "now-1s1m",
            "now-2147483648s",
            "now-99999999999999999999s",
            "now-2147483647w",
            "now-1D",
            // Past what a module's times hold, whichever way each goes.
            "now+36501d",
            "now+100000d",
            "now+36500d+1s",
            "now+36500d-36500d",
        ] {
            assert!(matches!(moves(text), Moves::Unread), "{text}");
        }
        for text in ["", "no", "new-1d", "NOW", "2024"] {
            assert!(matches!(moves(text), Moves::None), "{text}");
        }
    }

    #[test]
    fn a_million_moves_are_read() {
        let text = format!("now{}", "-1s".repeat(1_000_000));
        assert!(matches!(moves(&text), Moves::By(by) if by.len() == 1_000_000));
    }

    #[test]
    fn graylog_has_one_format_of_times() {
        assert_eq!(
            iso("2024-03-06 10:17:36.123").as_deref(),
            Some("2024-03-06T10:17:36.123")
        );
        for text in [
            "",
            "2024-03-06T10:17:36.123",
            "2024-03-06x10:17:36.123",
            "2024-03-06 10:17:36",
            "2024-03-06 10:17:36,123",
            "2024-03-06 10:17:36.12",
            "2024-03-06 10:17:36.1234",
            "2024-03-06 10:17:36.12x",
            "2024-03-06 10:17:36.12Z",
            "2024-03-06 10:17+01.123",
            "2024-13-06 10:17:36.123",
            "9999-03-06 10:17:36.123",
        ] {
            assert_eq!(iso(text), None, "{text}");
        }
    }
}
