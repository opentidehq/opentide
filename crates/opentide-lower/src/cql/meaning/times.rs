//! The functions of times: `formatTime()`, `parseTimestamp()` and `time:*` (see
//! [`super::values`] for what `x_given` is). Rows are of `functions.toml`,
//! pages `functions-<name>.html`. LogScale's times are milliseconds since the
//! epoch; the module's are nanoseconds.
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
#[cfg(verus_keep_ghost)]
use opentide_semantics::dated::{Piece, day_name, month_name, parse_time, pieces, twelve};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::date_part;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{down, fraction, int_value, number, whole};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    Civil, ascii_lower, civil, date, day_number, decimal, find, fixed_offset, int_text,
    last_digits, read_time,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::DatePart;
#[cfg(verus_keep_ghost)]
use opentide_semantics::zone::{ahead, shown_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::values::{field_value, literal_or, named_value};
#[cfg(verus_keep_ghost)]
use super::{Asked, argument, field, field_of, flag, literal_of, open_name};
#[cfg(verus_keep_ghost)]
use crate::told::there;

verus! {

// ---- Zones
/// The zone of the query: "The time zone is the query's, which the text does
/// not state" (profile, `time_zone`).
pub open spec fn query_zone(q: Asked) -> Text {
    match (q.env.opened)(open_name("time_zone"@)).value {
        Value::Str(zone) => zone,
        _ => "UTC"@,
    }
}

/// Two digits.
pub open spec fn pair(n: int) -> Text {
    last_digits(n, 2)
}

/// A digit's value.
pub open spec fn digit_of(c: char) -> Option<int> {
    if '0' <= c <= '9' {
        Some(c as int - '0' as int)
    } else {
        None
    }
}

/// The hours and minutes of an offset without its sign: `h`, `hh`, `hhmm` or
/// `hh:mm`.
pub open spec fn hours_minutes(s: Text) -> Option<(int, int)> {
    if s.len() == 1 && digit_of(s[0]) is Some {
        Some((digit_of(s[0])->0, 0int))
    } else if s.len() == 2 && digit_of(s[0]) is Some && digit_of(s[1]) is Some {
        Some((10 * digit_of(s[0])->0 + digit_of(s[1])->0, 0int))
    } else if s.len() == 4 && digit_of(s[0]) is Some && digit_of(s[1]) is Some && digit_of(
        s[2],
    ) is Some && digit_of(s[3]) is Some {
        Some(
            (
                10 * digit_of(s[0])->0 + digit_of(s[1])->0,
                10 * digit_of(s[2])->0 + digit_of(s[3])->0,
            ),
        )
    } else if s.len() == 5 && s[2] == ':' && digit_of(s[0]) is Some && digit_of(s[1]) is Some
        && digit_of(s[3]) is Some && digit_of(s[4]) is Some {
        Some(
            (
                10 * digit_of(s[0])->0 + digit_of(s[1])->0,
                10 * digit_of(s[3])->0 + digit_of(s[4])->0,
            ),
        )
    } else {
        None
    }
}

/// A signed offset as the module writes a zone, `+hh:mm`.
pub open spec fn offset_zone(s: Text) -> Option<Text> {
    if s.len() > 1 && (s[0] == '+' || s[0] == '-') {
        match hours_minutes(s.skip(1)) {
            Some((hours, minutes)) => if hours <= 18 && minutes < 60 {
                Some(seq![s[0]] + pair(hours) + seq![':'] + pair(minutes))
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

/// The names that the page of the zones maps to another
/// (syntax-time-timezones, "Timezone ID" and "Mapped Timezone").
pub open spec fn short_zone(s: Text) -> Option<Text> {
    if s == "EST"@ {
        Some("-05:00"@)
    } else if s == "MST"@ {
        Some("-07:00"@)
    } else if s == "HST"@ {
        Some("-10:00"@)
    } else if s == "ACT"@ {
        Some("Australia/Darwin"@)
    } else if s == "AET"@ {
        Some("Australia/Sydney"@)
    } else if s == "AGT"@ {
        Some("America/Argentina/Buenos_Aires"@)
    } else if s == "ART"@ {
        Some("Africa/Cairo"@)
    } else if s == "AST"@ {
        Some("America/Anchorage"@)
    } else if s == "BET"@ {
        Some("America/Sao_Paulo"@)
    } else if s == "BST"@ {
        Some("Asia/Dhaka"@)
    } else if s == "CAT"@ {
        Some("Africa/Harare"@)
    } else if s == "CNT"@ {
        Some("America/St_Johns"@)
    } else if s == "CST"@ {
        Some("America/Chicago"@)
    } else if s == "CTT"@ {
        Some("Asia/Shanghai"@)
    } else if s == "EAT"@ {
        Some("Africa/Addis_Ababa"@)
    } else if s == "ECT"@ {
        Some("Europe/Paris"@)
    } else if s == "IET"@ {
        Some("America/Indiana/Indianapolis"@)
    } else if s == "IST"@ {
        Some("Asia/Kolkata"@)
    } else if s == "JST"@ {
        Some("Asia/Tokyo"@)
    } else if s == "MIT"@ {
        Some("Pacific/Apia"@)
    } else if s == "NET"@ {
        Some("Asia/Yerevan"@)
    } else if s == "NST"@ {
        Some("Pacific/Auckland"@)
    } else if s == "PLT"@ {
        Some("Asia/Karachi"@)
    } else if s == "PNT"@ {
        Some("America/Phoenix"@)
    } else if s == "PRT"@ {
        Some("America/Puerto_Rico"@)
    } else if s == "PST"@ {
        Some("America/Los_Angeles"@)
    } else if s == "SST"@ {
        Some("Pacific/Guadalcanal"@)
    } else if s == "VST"@ {
        Some("Asia/Ho_Chi_Minh"@)
    } else {
        None
    }
}

/// The zone that a query or a field names: UTC and its other names, an offset
/// with or without `UTC` or `GMT` before it, a short name, or a region with a
/// `/`. None for anything else.
pub open spec fn zone_of(s: Text) -> Option<Text> {
    if s == "Z"@ || s == "UTC"@ || s == "GMT"@ {
        Some("UTC"@)
    } else if s.len() > 3 && (s.take(3) == "UTC"@ || s.take(3) == "GMT"@) && (s[3] == '+' || s[3]
        == '-') {
        offset_zone(s.skip(3))
    } else if s.len() > 0 && (s[0] == '+' || s[0] == '-') {
        offset_zone(s)
    } else if short_zone(s) is Some {
        short_zone(s)
    } else if s.contains('/') {
        Some(s)
    } else {
        None
    }
}

// ---- formatTime
/// An offset as `%z` writes it, `+hhmm`.
pub open spec fn offset_text(seconds: int) -> Text {
    let size = if seconds < 0 {
        -seconds
    } else {
        seconds
    };
    seq![
        if seconds < 0 {
            '-'
        } else {
            '+'
        },
    ] + pair(size / 3600) + pair(size / 60 % 60)
}

/// The weekday of a date, Monday being 1.
pub open spec fn weekday(c: Civil) -> int {
    (day_number(c.year, c.month, c.day) + 3) % 7 + 1
}

/// `%H:%M`.
pub open spec fn hour_minute(c: Civil) -> Text {
    pair(c.second / 3600) + seq![':'] + pair(c.second / 60 % 60)
}

/// `%H:%M:%S`.
pub open spec fn clock_time(c: Civil) -> Text {
    hour_minute(c) + seq![':'] + pair(c.second % 60)
}

/// `%Y`, "at least four digits".
pub open spec fn year_text(c: Civil) -> Text {
    last_digits(c.year, 4)
}

/// What one letter of `formatTime` writes (functions-formattime, the table) for
/// a time, its clocks and its zone; none for a letter the table does not have.
/// `%Z` is said of UTC alone: no page says which abbreviation another zone has.
pub open spec fn stamp(letter: char, c: Civil, zone: Text, at: int) -> Option<Text> {
    let hour = c.second / 3600;
    let yearday = day_number(c.year, c.month, c.day) - day_number(c.year, 1, 1) + 1;
    if letter == 'H' {
        Some(pair(hour))
    } else if letter == 'I' {
        Some(pair(twelve(hour)))
    } else if letter == 'k' {
        Some(decimal(hour as nat))
    } else if letter == 'l' {
        Some(decimal(twelve(hour) as nat))
    } else if letter == 'M' {
        Some(pair(c.second / 60 % 60))
    } else if letter == 'S' {
        Some(pair(c.second % 60))
    } else if letter == 'L' {
        Some(last_digits(c.nano / 1_000_000, 3))
    } else if letter == 'N' {
        Some(last_digits(c.nano, 9))
    } else if letter == 'p' {
        Some(
            if hour < 12 {
                seq!['a', 'm']
            } else {
                seq!['p', 'm']
            },
        )
    } else if letter == 'z' {
        Some(offset_text(ahead(zone, at / 1_000_000_000)))
    } else if letter == 'Z' {
        if zone == "UTC"@ {
            Some("UTC"@)
        } else {
            None
        }
    } else if letter == 's' {
        Some(int_text(at / 1_000_000_000))
    } else if letter == 'Q' {
        Some(int_text(at / 1_000_000))
    } else if letter == 'B' {
        Some(month_name(c.month, false))
    } else if letter == 'b' || letter == 'h' {
        Some(month_name(c.month, true))
    } else if letter == 'A' {
        Some(day_name(weekday(c), false))
    } else if letter == 'a' {
        Some(day_name(weekday(c), true))
    } else if letter == 'C' {
        Some(pair(c.year / 100))
    } else if letter == 'Y' {
        Some(year_text(c))
    } else if letter == 'y' {
        Some(pair(c.year % 100))
    } else if letter == 'j' {
        Some(last_digits(yearday, 3))
    } else if letter == 'm' {
        Some(pair(c.month))
    } else if letter == 'd' {
        Some(pair(c.day))
    } else if letter == 'e' {
        // "1 - 31".
        Some(decimal(c.day as nat))
    } else if letter == 'R' {
        Some(hour_minute(c))
    } else if letter == 'T' {
        Some(clock_time(c))
    } else if letter == 'r' {
        // "AM and PM will be uppercase unlike for %p."
        Some(
            pair(twelve(hour)) + seq![':'] + pair(c.second / 60 % 60) + seq![':'] + pair(
                c.second % 60,
            ) + seq![' '] + if hour < 12 {
                seq!['A', 'M']
            } else {
                seq!['P', 'M']
            },
        )
    } else if letter == 'D' {
        Some(pair(c.month) + seq!['/'] + pair(c.day) + seq!['/'] + pair(c.year % 100))
    } else if letter == 'F' {
        Some(year_text(c) + seq!['-'] + pair(c.month) + seq!['-'] + pair(c.day))
    } else if letter == 'c' {
        // "%a %b %d %T %Z %Y".
        if zone == "UTC"@ {
            Some(
                day_name(weekday(c), true) + seq![' '] + month_name(c.month, true) + seq![' ']
                    + pair(c.day) + seq![' '] + clock_time(c) + seq![' '] + "UTC"@ + seq![' ']
                    + year_text(c),
            )
        } else {
            None
        }
    } else if letter == '%' {
        Some(seq!['%'])
    } else {
        None
    }
}

/// A format on the clocks of a zone; none where it has a letter that is not
/// said.
pub open spec fn stamped(f: Text, c: Civil, zone: Text, at: int) -> Option<Text>
    decreases f.len(),
{
    if f.len() == 0 {
        Some(Seq::empty())
    } else if f[0] != '%' {
        match stamped(f.skip(1), c, zone, at) {
            Some(rest) => Some(seq![f[0]] + rest),
            None => None,
        }
    } else if f.len() < 2 {
        None
    } else {
        match (stamp(f[1], c, zone, at), stamped(f.skip(2), c, zone, at)) {
            (Some(part), Some(rest)) => Some(part + rest),
            _ => None,
        }
    }
}

/// The milliseconds that a number of `formatTime`'s is: `auto` takes one up to
/// 100,000,000,000 for seconds (the row, and the table of `unit`; the page's
/// text says "12 digits or more" are milliseconds, which differs for that one
/// number).
pub open spec fn as_millis(n: int, unit: Text) -> Option<int> {
    if unit == "seconds"@ || (unit == "auto"@ && n <= 100_000_000_000) {
        Some(n * 1000)
    } else if unit == "milliseconds"@ || unit == "auto"@ {
        Some(n)
    } else {
        None
    }
}

/// `formatTime()` of a value: no value for what is no number, the vendor's
/// answer for one with a fraction.
pub open spec fn format_time_of(f: Text, unit: Text, zone: Text, v: Value) -> Option<Value> {
    if number(v) is None {
        Some(Value::Missing)
    } else {
        match whole(v) {
            Some(n) => match as_millis(n, unit) {
                Some(millis) => {
                    let at = millis * 1_000_000;
                    match stamped(f, civil(zone, at), zone, at) {
                        Some(t) => Some(Value::Str(t)),
                        None => None,
                    }
                },
                None => None,
            },
            None => None,
        }
    }
}

/// Whether a format writes the name of the zone, `%Z` or the `%c` that holds
/// it.
pub open spec fn names_the_zone(f: Text) -> bool
    decreases f.len(),
{
    if f.len() < 2 {
        false
    } else if f[0] == '%' {
        f[1] == 'Z' || f[1] == 'c' || names_the_zone(f.skip(2))
    } else {
        names_the_zone(f.skip(1))
    }
}

/// The `formatTime()` function: on `@timestamp`, in UTC and with the unit
/// `auto` when it says none. A `locale` other than English has no meaning, and
/// neither has the name of a zone that the call writes otherwise than `UTC`:
/// the page's `%Z` is `UTC` and its `%c` writes `Z`, so what `timezone=Z` or
/// `GMT` is called is not said.
pub open spec fn format_time_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    let english = match argument(args, "locale"@) {
        Some(_) => literal_of(q, args, "locale"@) == Some("en"@) || literal_of(q, args, "locale"@)
            == Some("en_US"@),
        None => true,
    };
    match (
        literal_of(q, args, "format"@),
        literal_or(q, args, "unit"@, "auto"@),
        literal_or(q, args, "timezone"@, "UTC"@),
        field_value(q, args, "field"@, "@timestamp"@),
    ) {
        (Some(f), Some(unit), Some(zone), Some(v)) => match zone_of(zone) {
            Some(zone) => if english && (unit == "auto"@ || unit == "seconds"@ || unit
                == "milliseconds"@) && (!names_the_zone(f) || literal_or(
                q,
                args,
                "timezone"@,
                "UTC"@,
            ) == Some("UTC"@)) {
                format_time_of(f, unit, zone, v)
            } else {
                None
            },
            None => None,
        },
        _ => None,
    }
}

// ---- time:*
/// What a function of `time:` asks of a time.
pub ghost enum TimePart {
    /// The year.
    Year,
    /// The month, from 1.
    Month,
    /// The day of the month.
    Day,
    /// The hour.
    Hour,
    /// The minute.
    Minute,
    /// The second.
    Second,
    /// The millisecond.
    Millisecond,
    /// The day of the week, "from 1 (Monday) to 7 (Sunday)".
    Weekday,
    /// The day of the year.
    Yearday,
    /// The week of the year, "as defined by ISO 8601".
    Week,
    /// The English name of the weekday.
    DayName,
    /// The English name of the month.
    MonthName,
}

/// The part that a function asks.
pub open spec fn time_part_of(name: Text) -> Option<TimePart> {
    if name == "time:year"@ {
        Some(TimePart::Year)
    } else if name == "time:month"@ {
        Some(TimePart::Month)
    } else if name == "time:dayOfMonth"@ {
        Some(TimePart::Day)
    } else if name == "time:hour"@ {
        Some(TimePart::Hour)
    } else if name == "time:minute"@ {
        Some(TimePart::Minute)
    } else if name == "time:second"@ {
        Some(TimePart::Second)
    } else if name == "time:millisecond"@ {
        Some(TimePart::Millisecond)
    } else if name == "time:dayOfWeek"@ {
        Some(TimePart::Weekday)
    } else if name == "time:dayOfYear"@ {
        Some(TimePart::Yearday)
    } else if name == "time:weekOfYear"@ {
        Some(TimePart::Week)
    } else if name == "time:dayOfWeekName"@ {
        Some(TimePart::DayName)
    } else if name == "time:monthName"@ {
        Some(TimePart::MonthName)
    } else {
        None
    }
}

/// The ISO week of a day of the epoch: the number of its week's Thursday among
/// the Thursdays of that Thursday's year.
pub open spec fn week_of_year(day: int) -> int {
    let monday_is_0 = (day + 3) % 7;
    let thursday = day - monday_is_0 + 3;
    let year = date(thursday).0;
    (thursday - day_number(year, 1, 1)) / 7 + 1
}

/// A part of a time, given in milliseconds, in a zone.
pub open spec fn part_of(part: TimePart, millis: int, zone: Text) -> Value {
    let at = millis * 1_000_000;
    let c = civil(zone, at);
    match part {
        TimePart::Year => Value::Int(date_part(at, DatePart::Year, zone)),
        TimePart::Month => Value::Int(date_part(at, DatePart::Month, zone)),
        TimePart::Day => Value::Int(date_part(at, DatePart::Day, zone)),
        TimePart::Hour => Value::Int(date_part(at, DatePart::Hour, zone)),
        TimePart::Minute => Value::Int(date_part(at, DatePart::Minute, zone)),
        TimePart::Second => Value::Int(date_part(at, DatePart::Second, zone)),
        TimePart::Millisecond => Value::Int(millis % 1000),
        TimePart::Weekday => Value::Int(date_part(at, DatePart::Weekday, zone)),
        TimePart::Yearday => Value::Int(date_part(at, DatePart::Yearday, zone)),
        TimePart::Week => Value::Int(week_of_year(day_number(c.year, c.month, c.day))),
        TimePart::DayName => Value::Str(day_name(date_part(at, DatePart::Weekday, zone), false)),
        TimePart::MonthName => Value::Str(month_name(date_part(at, DatePart::Month, zone), false)),
    }
}

/// The zone of a `time:` function: `timezone`; else what the field
/// `timezoneField` holds, `@timezone` when left out, but not for
/// `time:dayOfMonth`, whose page gives it no such default; else the query's.
/// None where the zone has no meaning.
pub open spec fn zone_asked(q: Asked, part: TimePart, args: Seq<(Text, Arg)>) -> Option<Text> {
    if argument(args, "timezone"@) is Some {
        match literal_of(q, args, "timezone"@) {
            Some(s) => zone_of(s),
            None => None,
        }
    } else {
        let at = if argument(args, "timezoneField"@) is Some {
            match field_of(q, args, "timezoneField"@) {
                Some(name) => Some(Some(name)),
                None => None,
            }
        } else if part is Day {
            Some(None)
        } else {
            Some(Some("@timezone"@))
        };
        match at {
            Some(Some(name)) => if there(field(q, name)) {
                match as_text(field(q, name)) {
                    Some(s) => zone_of(s),
                    None => None,
                }
            } else {
                Some(query_zone(q))
            },
            Some(None) => Some(query_zone(q)),
            None => None,
        }
    }
}

/// A part of the time that a value holds: no value for what is no number, the
/// vendor's answer for one with a fraction.
pub open spec fn time_value(part: TimePart, zone: Text, v: Value) -> Option<Value> {
    if number(v) is None {
        Some(Value::Missing)
    } else {
        match whole(v) {
            Some(millis) => Some(part_of(part, millis, zone)),
            None => None,
        }
    }
}

/// The `time:` functions: of `@timestamp` when they name no field.
pub open spec fn time_given(q: Asked, part: TimePart, args: Seq<(Text, Arg)>) -> Option<Value> {
    match (field_value(q, args, "field"@, "@timestamp"@), zone_asked(q, part, args)) {
        (Some(v), Some(zone)) => time_value(part, zone, v),
        _ => None,
    }
}

// ---- parseTimestamp
/// The format of `parseTimestamp` when it names none.
pub open spec fn default_format() -> Text {
    "yyyy-MM-dd'T'HH:mm:ss[.SSSSSSSSS]XXXXX"@
}

/// Milliseconds since the epoch of a time in nanoseconds.
pub open spec fn epoch_millis(at: int) -> Value {
    int_value(down(at, 1_000_000))
}

/// The milliseconds that a number is in the unit of a special format: "seconds"
/// may have a fraction, "for the special formats that specify seconds".
pub open spec fn special_time(format: Text, v: Value) -> Option<Value> {
    match number(v) {
        None => Some(Value::Missing),
        Some(x) => {
            let (n, d) = fraction(x);
            if format == "millis"@ || format == "milliseconds"@ || format == "unixtimemillis"@ {
                match whole(v) {
                    Some(millis) => Some(int_value(millis)),
                    None => None,
                }
            } else if format == "nanos"@ {
                Some(int_value(down(n, d * 1_000_000)))
            } else {
                Some(int_value(down(n * 1000, d)))
            }
        },
    }
}

/// Whether a format is one of the special ones, which "are not case-sensitive".
pub open spec fn is_special(format: Text) -> bool {
    ||| format == "millis"@
    ||| format == "milliseconds"@
    ||| format == "unixtimemillis"@
    ||| format == "seconds"@
    ||| format == "unixtimeseconds"@
    ||| format == "unixtime"@
    ||| format == "nanos"@
}

/// The offset at the end of an ISO 8601 time, in seconds: `Z` or `+hh:mm`.
pub open spec fn written_offset(s: Text) -> Option<int> {
    if s.len() > 0 && s.last() == 'Z' {
        Some(0int)
    } else if s.len() >= 6 {
        fixed_offset(s.skip(s.len() - 6))
    } else {
        None
    }
}

/// The default format of a text: an ISO 8601 time with a `T` and an offset. A
/// `zone` that the call names "overrides the timezone in the event": the clock
/// time is read there. No value for any other text.
pub open spec fn iso_time(s: Text, zone: Option<Text>) -> Value {
    match (read_time(s), written_offset(s)) {
        (Some(at), Some(offset)) => if s.len() > 10 && s[10] == 'T' {
            match zone {
                Some(zone) => {
                    let wall = at + offset * 1_000_000_000;
                    epoch_millis(
                        shown_at(zone, wall / 1_000_000_000) * 1_000_000_000 + wall % 1_000_000_000,
                    )
                },
                None => epoch_millis(at),
            }
        } else {
            Value::Missing
        },
        _ => Value::Missing,
    }
}

/// The module's letters for a run of one letter of Java's; none for a letter or
/// a length that is not said.
pub open spec fn java_letter(c: char, many: nat) -> Option<Text> {
    if c == 'y' && many == 4 {
        Some(seq!['%', 'Y'])
    } else if c == 'M' && many == 1 {
        Some(seq!['%', '-', 'm'])
    } else if c == 'M' && many == 2 {
        Some(seq!['%', 'm'])
    } else if c == 'M' && many == 3 {
        Some(seq!['%', 'b'])
    } else if c == 'M' && many == 4 {
        Some(seq!['%', 'B'])
    } else if c == 'd' && many == 1 {
        Some(seq!['%', '-', 'd'])
    } else if c == 'd' && many == 2 {
        Some(seq!['%', 'd'])
    } else if c == 'H' && many == 1 {
        Some(seq!['%', '-', 'H'])
    } else if c == 'H' && many == 2 {
        Some(seq!['%', 'H'])
    } else if c == 'm' && many == 2 {
        Some(seq!['%', 'M'])
    } else if c == 's' && many == 2 {
        Some(seq!['%', 'S'])
    } else if c == 'S' && (many == 3 || many == 6 || many == 9) {
        Some(
            seq![
                '%',
                if many == 3 {
                    '3'
                } else if many == 6 {
                    '6'
                } else {
                    '9'
                },
                'f',
            ],
        )
    } else if (c == 'Z' && 1 <= many <= 3) || (c == 'x' && many == 2) {
        Some(seq!['%', 'z'])
    } else {
        None
    }
}

/// How many times the first character stands at the start.
pub open spec fn run_length(f: Text) -> nat
    decreases f.len(),
{
    if f.len() >= 2 && f[1] == f[0] {
        1 + run_length(f.skip(1))
    } else if f.len() >= 1 {
        1
    } else {
        0
    }
}

/// A text that stands for itself in the module's letters: `%` twice.
pub open spec fn literal_letters(s: Text) -> Text
    decreases s.len(),
{
    if s.len() == 0 {
        s
    } else {
        (if s[0] == '%' {
            seq!['%', '%']
        } else {
            seq![s[0]]
        }) + literal_letters(s.skip(1))
    }
}

/// A part before each of some formats.
pub open spec fn each_after(part: Text, rest: Option<Seq<Text>>) -> Option<Seq<Text>> {
    match rest {
        Some(rest) => Some(rest.map_values(|r: Text| part + r)),
        None => None,
    }
}

/// The formats that a pattern of Java's `DateTimeFormatter` can be, one for
/// each way of taking its optional parts `[..]`, the fuller first. None where a
/// letter is not said, or optional parts are inside each other.
pub open spec fn java_formats(f: Text) -> Option<Seq<Text>>
    decreases f.len(),
{
    if f.len() == 0 {
        Some(seq![Seq::empty()])
    } else if f[0] == '[' {
        match find(f, seq![']'], 1) {
            Some(end) => if 1 <= end < f.len() && !f.subrange(1, end as int).contains('[') {
                match (java_formats(f.subrange(1, end as int)), java_formats(f.skip(end + 1int))) {
                    (Some(inner), Some(rest)) => Some(
                        Seq::new(
                            inner.len() * rest.len(),
                            |i: int| inner[i / rest.len() as int] + rest[i % rest.len() as int],
                        ) + rest,
                    ),
                    _ => None,
                }
            } else {
                None
            },
            None => None,
        }
    } else if f[0] == '\'' {
        match find(f, seq!['\''], 1) {
            Some(end) => if 1 <= end < f.len() {
                // `''` is one quote.
                each_after(
                    literal_letters(
                        if end == 1 {
                            seq!['\'']
                        } else {
                            f.subrange(1, end as int)
                        },
                    ),
                    java_formats(f.skip(end + 1int)),
                )
            } else {
                None
            },
            None => None,
        }
    } else if ('a' <= f[0] <= 'z') || ('A' <= f[0] <= 'Z') {
        let many = run_length(f);
        match java_letter(f[0], many) {
            Some(part) => if 0 < many <= f.len() {
                each_after(part, java_formats(f.skip(many as int)))
            } else {
                None
            },
            None => None,
        }
    } else if f[0] == ']' || f[0] == '{' || f[0] == '}' || f[0] == '#' {
        None
    } else {
        each_after(literal_letters(seq![f[0]]), java_formats(f.skip(1)))
    }
}

/// Whether a format of the module's has a part.
pub open spec fn has_piece(f: Text, p: Piece) -> bool {
    pieces(f) matches Some(of) && of.contains(p)
}

/// The first of some formats that reads a text.
pub open spec fn first_read(formats: Seq<Text>, zone: Text, s: Text) -> Option<int>
    decreases formats.len(),
{
    if formats.len() == 0 {
        None
    } else {
        match parse_time(formats[0], zone, s) {
            Some(at) => Some(at),
            None => first_read(formats.skip(1), zone, s),
        }
    }
}

/// The zone that a call of `parseTimestamp` gives a time without one: that of
/// `timezone`, else that in the field `timezoneField`. `Some(None)` where
/// neither is there, and then "the timestamp will not be parsed"; none where
/// the zone has no meaning.
pub open spec fn parse_zone(q: Asked, args: Seq<(Text, Arg)>) -> Option<Option<Text>> {
    if argument(args, "timezone"@) is Some {
        match literal_of(q, args, "timezone"@) {
            Some(s) => match zone_of(s) {
                Some(zone) => Some(Some(zone)),
                None => None,
            },
            None => None,
        }
    } else {
        match field_value(q, args, "timezoneField"@, "@timezone"@) {
            Some(v) => match as_text(v) {
                Some(s) => match zone_of(s) {
                    Some(zone) => Some(Some(zone)),
                    None => None,
                },
                None => Some(None),
            },
            None => None,
        }
    }
}

/// `parseTimestamp()` of a value by a pattern of Java's: a year is needed, "a
/// pattern with another letter or without a year … the vendor guesses"
/// (`parseTimestamp`). An offset in the pattern with a `timezone` beside it has
/// no meaning here, nor one in an optional part, which a time may lack.
pub open spec fn custom_time(q: Asked, args: Seq<(Text, Arg)>, format: Text, v: Value) -> Option<
    Value,
> {
    match java_formats(format) {
        None => None,
        Some(formats) => if !(forall|i: int|
            0 <= i < formats.len() ==> has_piece(#[trigger] formats[i], Piece::Year)) {
            None
        } else {
            let offsets = exists|i: int|
                0 <= i < formats.len() && has_piece(#[trigger] formats[i], Piece::Offset);
            let every = forall|i: int|
                0 <= i < formats.len() ==> has_piece(#[trigger] formats[i], Piece::Offset);
            let zone = if offsets {
                if argument(args, "timezone"@) is Some || !every {
                    None
                } else {
                    Some(Some("UTC"@))
                }
            } else {
                parse_zone(q, args)
            };
            match zone {
                Some(Some(zone)) => match as_text(v) {
                    Some(s) => Some(
                        match first_read(formats, zone, s) {
                            Some(at) => epoch_millis(at),
                            None => Value::Missing,
                        },
                    ),
                    None => Some(Value::Missing),
                },
                Some(None) => Some(Value::Missing),
                None => None,
            }
        },
    }
}

/// The `parseTimestamp()` function: `field` is needed; `format` is ISO 8601
/// when left out. Without the case of letters it has no meaning here.
pub open spec fn parse_timestamp_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match (
        named_value(q, args, "field"@),
        literal_or(q, args, "format"@, default_format()),
        flag(q, args, "caseSensitive"@, true),
        flag(q, args, "addErrors"@, true),
    ) {
        (Some(v), Some(format), Some(true), Some(_)) => {
            let lower = format.map_values(|c: char| ascii_lower(c));
            if is_special(lower) {
                special_time(lower, v)
            } else if format == default_format() {
                let zone = if argument(args, "timezone"@) is Some {
                    match literal_of(q, args, "timezone"@) {
                        Some(s) => match zone_of(s) {
                            Some(zone) => Some(Some(zone)),
                            None => None,
                        },
                        None => None,
                    }
                } else {
                    Some(None)
                };
                match zone {
                    Some(zone) => match as_text(v) {
                        Some(s) => Some(iso_time(s, zone)),
                        None => Some(Value::Missing),
                    },
                    None => None,
                }
            } else {
                custom_time(q, args, format, v)
            }
        },
        _ => None,
    }
}

// ---- Facts from the cases
/// "formatTime takes a small number for seconds": 1700000000 is seconds,
/// 100000000001 milliseconds; "formatTime with a unit" says which either way.
proof fn fact_small_numbers_are_seconds()
    ensures
        as_millis(1700000000, "auto"@) == Some(1700000000000int),
        as_millis(1700000000000, "auto"@) == Some(1700000000000int),
        as_millis(100000000000, "auto"@) == Some(100000000000000int),
        as_millis(100000000001, "auto"@) == Some(100000000001int),
        as_millis(1700000000, "milliseconds"@) == Some(1700000000int),
        as_millis(1700000000, "seconds"@) == Some(1700000000000int),
{
    reveal_strlit("auto");
    reveal_strlit("seconds");
    reveal_strlit("milliseconds");
    assert("auto"@[0] != "seconds"@[0]);
    assert("auto"@.len() != "milliseconds"@.len());
    assert("seconds"@.len() != "milliseconds"@.len());
}

/// "formatTime writes the parts": `%F %Z` names the zone, `%%Z` does not.
proof fn fact_a_doubled_percent_names_no_zone()
    ensures
        names_the_zone(seq!['%', 'F', ' ', '%', 'Z']),
        !names_the_zone(seq!['%', '%', 'Z']),
{
    reveal_with_fuel(names_the_zone, 4);
    let f = seq!['%', 'F', ' ', '%', 'Z'];
    assert(f.skip(2) =~= seq![' ', '%', 'Z']);
    assert(f.skip(2).skip(1) =~= seq!['%', 'Z']);
    assert(seq!['%', '%', 'Z'].skip(2) =~= seq!['Z']);
}

/// "formatTime writes the parts strftime has no letter for": at 15:04:05.678
/// `%k` is 15, `%l` 3, `%p` pm, `%L` 678 and, of the first of a month, `%e` 1.
proof fn fact_letters_without_padding(c: Civil, zone: Text, at: int)
    requires
        c.second == 54245,
        c.nano == 678_000_000,
        c.day == 1,
    ensures
        stamp('k', c, zone, at) == Some(decimal(15)),
        stamp('l', c, zone, at) == Some(decimal(3)),
        stamp('p', c, zone, at) == Some(seq!['p', 'm']),
        stamp('e', c, zone, at) == Some(decimal(1)),
        stamp('I', c, zone, at) == Some(pair(3)),
        stamp('L', c, zone, at) == Some(last_digits(678, 3)),
{
}

/// "formatTime in the zones LogScale has other names for": EST is five hours
/// behind, `GMT-8` eight, `UTC+02:00` two ahead, PST is Los Angeles.
proof fn fact_zones_by_other_names()
    ensures
        zone_of("EST"@) == Some("-05:00"@),
        zone_of("PST"@) == Some("America/Los_Angeles"@),
        zone_of("Z"@) == Some("UTC"@),
        zone_of(seq!['G', 'M', 'T', '-', '8']) == Some(seq!['-', '0', '8', ':', '0', '0']),
        zone_of(seq!['U', 'T', 'C', '+', '0', '2', ':', '0', '0']) == Some(
            seq!['+', '0', '2', ':', '0', '0'],
        ),
{
    reveal_strlit("EST");
    reveal_strlit("PST");
    reveal_strlit("MST");
    reveal_strlit("Z");
    reveal_strlit("UTC");
    reveal_strlit("GMT");
    assert("EST"@[0] == 'E' && "PST"@[0] == 'P' && "MST"@[0] == 'M' && "UTC"@[0] == 'U' && "GMT"@[0]
        == 'G');
    reveal_with_fuel(last_digits, 3);
    let gmt = seq!['G', 'M', 'T', '-', '8'];
    assert(gmt.take(3) =~= "GMT"@);
    assert(gmt.skip(3) =~= seq!['-', '8']);
    assert(seq!['-', '8'].skip(1) =~= seq!['8']);
    assert(pair(8) =~= seq!['0', '8']);
    assert(pair(0) =~= seq!['0', '0']);
    assert(offset_zone(seq!['-', '8']) =~= Some(seq!['-', '0', '8', ':', '0', '0']));
    let utc = seq!['U', 'T', 'C', '+', '0', '2', ':', '0', '0'];
    assert(utc.take(3) =~= "UTC"@);
    assert(utc.skip(3) =~= seq!['+', '0', '2', ':', '0', '0']);
    assert(utc.skip(3).skip(1) =~= seq!['0', '2', ':', '0', '0']);
    assert(pair(2) =~= seq!['0', '2']);
    assert(offset_zone(utc.skip(3)) =~= Some(seq!['+', '0', '2', ':', '0', '0']));
}

/// "a week belongs to the year that has its Thursday": 2021-01-01, a Friday,
/// is in week 53; 2024-12-30 in week 1; 2023-01-01 in week 52. The days are
/// those since the epoch.
proof fn fact_weeks_go_with_their_thursday()
    ensures
        week_of_year(18628) == 53,
        week_of_year(20087) == 1,
        week_of_year(19358) == 52,
{
    assert(week_of_year(18628) == 53) by (compute_only);
    assert(week_of_year(20087) == 1) by (compute_only);
    assert(week_of_year(19358) == 52) by (compute_only);
}

/// "parts of a time": a second after 2026 began is in its first month and day,
/// a Thursday, the first day of its year.
proof fn fact_the_parts_of_the_first_second_of_2026()
    ensures
        part_of(TimePart::Year, 1767225601000, "UTC"@) == Value::Int(2026),
        part_of(TimePart::Month, 1767225601000, "UTC"@) == Value::Int(1),
        part_of(TimePart::Day, 1767225601000, "UTC"@) == Value::Int(1),
        part_of(TimePart::Hour, 1767225601000, "UTC"@) == Value::Int(0),
        part_of(TimePart::Minute, 1767225601000, "UTC"@) == Value::Int(0),
        part_of(TimePart::Second, 1767225601000, "UTC"@) == Value::Int(1),
        part_of(TimePart::Weekday, 1767225601000, "UTC"@) == Value::Int(4),
        part_of(TimePart::Yearday, 1767225601000, "UTC"@) == Value::Int(1),
{
    assert(date(20454) == (2026int, 1int, 1int)) by (compute_only);
    assert(day_number(2026, 1, 1) == 20454) by (compute_only);
    let c = civil("UTC"@, 1767225601000int * 1_000_000int);
    assert(c.year == 2026 && c.month == 1 && c.day == 1 && c.second == 1);
}

/// "day and month names of the sample time": a Wednesday in August, 312
/// milliseconds after its second, in week 35.
proof fn fact_the_names_of_the_sample_time()
    ensures
        part_of(TimePart::DayName, 1756284711312, "UTC"@) == Value::Str("Wednesday"@),
        part_of(TimePart::MonthName, 1756284711312, "UTC"@) == Value::Str("August"@),
        part_of(TimePart::Millisecond, 1756284711312, "UTC"@) == Value::Int(312),
        part_of(TimePart::Week, 1756284711312, "UTC"@) == Value::Int(35),
{
    hide(opentide_semantics::text::date);
    hide(week_of_year);
    assert(date(20327) == (2025int, 8int, 27int)) by (compute_only);
    assert(day_number(2025, 8, 27) == 20327) by (compute_only);
    assert(week_of_year(20327) == 35) by (compute_only);
    let c = civil("UTC"@, 1756284711312int * 1_000_000int);
    assert(c.year == 2025 && c.month == 8 && c.day == 27);
}

/// "parse a time in seconds": 5 is 5000, and a missing field gives none.
proof fn fact_seconds_are_thousands()
    ensures
        special_time("seconds"@, Value::Int(5)) == Some(Value::Int(5000)),
        special_time("seconds"@, Value::Missing) == Some(Value::Missing),
{
    reveal_strlit("seconds");
    reveal_strlit("millis");
    reveal_strlit("milliseconds");
    reveal_strlit("unixtimemillis");
    reveal_strlit("nanos");
    assert("seconds"@[0] == 's' && "millis"@[0] == 'm' && "nanos"@[0] == 'n');
    assert("seconds"@.len() == 7 && "milliseconds"@.len() == 12);
    assert("seconds"@.len() != "unixtimemillis"@.len());
    reveal(int_value);
    assert(down(5000, 1) == 5000) by (nonlinear_arith);
}

/// "parseTimestamp reads the name of a month and one or two spaces": the
/// optional part of `[ ]d` is taken first, then left out.
proof fn fact_an_optional_space()
    ensures
        java_formats(seq!['[', ' ', ']', 'd']) matches Some(of) && of.len() == 2 && of[0] == seq![
            ' ',
            '%',
            '-',
            'd',
        ] && of[1] == seq!['%', '-', 'd'],
{
    let f = seq!['[', ' ', ']', 'd'];
    let inner = seq![' '];
    let rest = seq!['d'];
    let none = Seq::<char>::empty();
    let day = seq!['%', '-', 'd'];
    assert(java_formats(none) matches Some(of) && of =~= seq![none]);
    assert(run_length(rest) == 1) by {
        reveal_with_fuel(run_length, 2);
    }
    assert(rest.skip(1) =~= none);
    assert(java_formats(rest) matches Some(of) && of =~= seq![day]) by {
        reveal_with_fuel(java_formats, 2);
    }
    assert(inner.skip(1) =~= none);
    assert(java_formats(inner) matches Some(of) && of =~= seq![inner]) by {
        reveal_with_fuel(java_formats, 2);
        reveal_with_fuel(literal_letters, 2);
        assert(literal_letters(seq![' ']) =~= inner);
    }
    assert(find(f, seq![']'], 1) == Some(2nat)) by {
        reveal_with_fuel(find, 3);
        assert(f.skip(1).take(1)[0] == ' ');
        assert(f.skip(2).take(1) =~= seq![']']);
    }
    assert(f.subrange(1, 2) =~= inner);
    assert(!inner.contains('['));
    assert(f.skip(3) =~= rest);
    // The optional part taken, then left out.
    assert(java_formats(f) matches Some(of) && of.len() == 2 && of[0] =~= inner + day && of[1]
        =~= day) by {
        assert(f[0] == '[');
        assert(java_formats(f.subrange(1, 2)) == Some(seq![inner]));
        assert(java_formats(f.skip(3)) == Some(seq![day]));
        // One format of each part, so one product.
        let taken = seq![inner];
        let after = seq![day];
        assert(taken.len() * after.len() == 1) by (nonlinear_arith)
            requires
                taken.len() == 1,
                after.len() == 1,
        ;
        assert(0int / 1int == 0 && 0int % 1int == 0);
    }
    assert(inner + day =~= seq![' ', '%', '-', 'd']);
}

/// "a text that is no time makes no field": `soon`.
proof fn fact_a_word_is_no_time()
    ensures
        iso_time(seq!['s', 'o', 'o', 'n'], None) == Value::Missing,
{
}

} // verus!
