//! The functions of times: `formatTime()`, `parseTimestamp()` and `time:*` (see
//! [`super::values`] for what `x_given` is). Rows are of `functions.toml`,
//! pages `functions-<name>.html`. LogScale's times are milliseconds since the
//! epoch; the module's are nanoseconds.
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, arg_written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::dated::{Piece, day_name, month_name, parse_time, pieces, twelve};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::taken;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{between, date_part, length};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::{Choice, Open};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{cast, down, fraction, int_value, number, real_times, whole};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    Civil, ascii_lower, civil, date, day_number, decimal, find, fits, fixed_offset, int_text,
    last_digits, read_time,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::DatePart;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::TextUnit;
#[cfg(verus_keep_ghost)]
use opentide_semantics::zone::{ahead, shown_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::stages::read::fields::held_number;
#[cfg(verus_keep_ghost)]
use super::numbers::double;
#[cfg(verus_keep_ghost)]
use super::values::{field_value, literal_or, named_value};
#[cfg(verus_keep_ghost)]
use super::{Asked, argument, counted, field, flag, literal_of, open_name};
#[cfg(verus_keep_ghost)]
use crate::told::there;

verus! {

// ---- Zones
/// The zone of the query: "The time zone is the query's, which the text does
/// not state" (profile, `time_zone`). It is the text that the environment names
/// for that open value, as the module reads it.
pub open spec fn query_zone(q: Asked) -> Text {
    taken(q.env, Choice::Open(Open::<Text> { id: open_name("time_zone"@), candidates: None }))
}

/// Two digits.
pub open spec fn pair(n: int) -> Text {
    last_digits(n, 2)
}

/// What the written name of a zone stands for, as the module writes a zone:
/// UTC and its other names (`Z`, `GMT`), an offset from UTC with or without `UTC`
/// or `GMT` before it, the abbreviations that syntax-time-timezones maps to
/// another ("Timezone ID", "Mapped Timezone"), a name of the IANA database; none
/// for anything else, as `CDT`. Which texts these are is the code's reading of
/// that page (`zone_of` of `times.rs`, held by its test); nothing proves it.
pub uninterp spec fn zone_text(s: Text) -> Option<Text>;

/// The zone that a query or a field names; none for a text that is no zone.
pub open spec fn zone_of(s: Text) -> Option<Text> {
    match zone_text(s) {
        Some(zone) if zone.len() > 0 => Some(zone),
        _ => None,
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

/// A format on the clocks of a zone at a time.
pub open spec fn stamped_at(f: Text, zone: Text, at: int) -> Option<Text> {
    stamped(f, civil(zone, at), zone, at)
}

/// The time, in nanoseconds, that `formatTime` reads in a value: a whole number
/// of the unit, whose time fits 64 bits. No page says what the vendor does with
/// another number.
pub open spec fn time_at(v: Value, unit: Text) -> Option<int> {
    match time_millis(v) {
        Some(n) => match as_millis(n, unit) {
            Some(millis) => if fits(millis * 1_000_000) {
                Some(millis * 1_000_000)
            } else {
                None
            },
            None => None,
        },
        None => None,
    }
}

/// `formatTime()` of a value: no value for what is no number, and the vendor's
/// answer for a format with a letter that is not said, for a number with a
/// fraction and for one beyond the times of 64 bits.
pub open spec fn format_time_of(f: Text, unit: Text, zone: Text, v: Value) -> Option<Value> {
    if stamped_at(f, zone, 0) is None {
        None
    } else {
        match time_at(v, unit) {
            Some(at) => match stamped_at(f, zone, at) {
                Some(t) => Some(Value::Str(t)),
                None => None,
            },
            None => if double(v) is Missing {
                Some(Value::Missing)
            } else {
                None
            },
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

/// The text of a parameter that the query writes, or what it is when left out.
pub open spec fn written_or_left(args: Seq<(Text, Arg)>, name: Text, left_out: Text) -> Option<
    Text,
> {
    if argument(args, name) is Some {
        written_literal(args, name)
    } else {
        Some(left_out)
    }
}

/// Whether `formatTime`'s `locale` is one that writes English: "such as US or
/// en_GB", and the `en` and `en_US` of its examples. What another writes is not
/// said here.
pub open spec fn writes_english(args: Seq<(Text, Arg)>) -> bool {
    argument(args, "locale"@) is Some ==> {
        ||| written_literal(args, "locale"@) == Some("en"@)
        ||| written_literal(args, "locale"@) == Some("en_US"@)
        ||| written_literal(args, "locale"@) == Some("en_GB"@)
        ||| written_literal(args, "locale"@) == Some("US"@)
    }
}

/// The `formatTime()` function: on `@timestamp`, in UTC and with the unit
/// `auto` when it says none. A `format`, `unit`, `timezone` or `locale` that a
/// parameter gives is the vendor's. A `locale` other than English has no
/// meaning, and neither has the name of a zone that the call writes otherwise
/// than `UTC`: the page's `%Z` is `UTC` and its `%c` writes `Z`, so what
/// `timezone=Z` or `GMT` is called is not said.
pub open spec fn format_time_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match (
        written_literal(args, "format"@),
        written_or_left(args, "unit"@, "auto"@),
        written_or_left(args, "timezone"@, "UTC"@),
        field_value(q, args, "field"@, "@timestamp"@),
    ) {
        (Some(f), Some(unit), Some(written), Some(v)) => match zone_of(written) {
            Some(zone) => if writes_english(args) && (unit == "auto"@ || unit == "seconds"@ || unit
                == "milliseconds"@) && (!names_the_zone(f) || written == "UTC"@) {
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

/// The zone that a call of a `time:` function writes: `timezone`, as the call writes
/// it, or none for the zone of the query (`Some(None)`). None where the zone has no
/// meaning: a `timezone` that is no literal (a parameter's value is the vendor's) or
/// no zone, and a `timezoneField`, which names a field that only the vendor reads.
pub open spec fn zone_written(args: Seq<(Text, Arg)>) -> Option<Option<Text>> {
    if argument(args, "timezone"@) is Some {
        match written_literal(args, "timezone"@) {
            Some(s) => match zone_of(s) {
                Some(zone) => Some(Some(zone)),
                None => None,
            },
            None => None,
        }
    } else if argument(args, "timezoneField"@) is Some {
        None
    } else {
        Some(None)
    }
}

/// The zone of a `time:` function. Where the call writes none, it is the query's, but
/// for the field `@timezone` where it is there (the default of `timezoneField`, but
/// not for `time:dayOfMonth`, whose page gives it no such default), which only the
/// vendor reads: none. A millisecond is the same in every zone, whose offsets are
/// whole seconds, so `time:millisecond` does not ask that field.
pub open spec fn zone_asked(q: Asked, part: TimePart, args: Seq<(Text, Arg)>) -> Option<Text> {
    match zone_written(args) {
        Some(Some(zone)) => Some(zone),
        Some(None) => if !(part is Day) && !(part is Millisecond) && there(field(q, "@timezone"@)) {
            None
        } else {
            Some(query_zone(q))
        },
        None => None,
    }
}

/// The text of a parameter's argument where the query writes it, which a
/// parameter's value (`?p`) is not.
pub open spec fn written_literal(args: Seq<(Text, Arg)>, name: Text) -> Option<Text> {
    match argument(args, name) {
        Some(arg) => arg_written(arg),
        None => None,
    }
}

/// The whole milliseconds that a value is: a number with no fraction, whose time
/// in nanoseconds fits 64 bits. A value that is no number, or has a fraction, or
/// is out of range, gives none: no page says what the vendor does then. A boolean
/// is 1 or 0 here, as in a comparison (`counted`).
pub open spec fn time_millis(v: Value) -> Option<int> {
    match counted(v) {
        Some(x) => {
            let (n, d) = fraction(x);
            if d > 0 && n % d == 0 && fits(n / d) && fits(n / d * 1_000_000) {
                Some(n / d)
            } else {
                None
            }
        },
        None => None,
    }
}

/// The time, in nanoseconds, of the whole milliseconds that a value is: no value where
/// it is none.
pub open spec fn nanos_of(v: Value) -> Value {
    match time_millis(v) {
        Some(millis) => Value::Time(millis * 1_000_000),
        None => Value::Missing,
    }
}

/// What a part of a time is, in a zone: no value where there is no time.
pub open spec fn part_value(v: Value, part: DatePart, zone: Text) -> Value {
    match v {
        Value::Time(at) => Value::Int(date_part(at, part, zone)),
        _ => Value::Missing,
    }
}

/// A part of the time that a value holds; none for a value that is no whole
/// number of milliseconds.
pub open spec fn time_value(part: TimePart, zone: Text, v: Value) -> Option<Value> {
    match time_millis(v) {
        Some(millis) => Some(part_of(part, millis, zone)),
        None => None,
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

/// The nanoseconds that one of the numbers of a special format counts: a
/// millisecond, a nanosecond, else a second.
pub open spec fn special_unit(format: Text) -> int {
    if format == "millis"@ || format == "milliseconds"@ || format == "unixtimemillis"@ {
        1_000_000
    } else if format == "nanos"@ {
        1
    } else {
        1_000_000_000
    }
}

/// The milliseconds that a number is in the unit of a special format; no value
/// for what is no number. The number is the decimal that is written: "1690480444.589
/// means 2023-07-27 19:54:04 and 589 milliseconds". "Seconds" may have a
/// fraction, "for the special formats that specify seconds", and nanoseconds are
/// cut to milliseconds. None for a number of milliseconds with a fraction, for
/// one whose time does not fit the 64 bits of nanoseconds, and for a boolean: no
/// page says what the vendor does with them.
pub open spec fn special_time(format: Text, v: Value) -> Option<Value> {
    if double(v) is Missing {
        Some(Value::Missing)
    } else {
        let unit = special_unit(format);
        let at = match number(v) {
            Some(Value::Int(n)) => Some(n * unit),
            Some(Value::Real(r)) => Some(real_times(r, unit)),
            _ => None,
        };
        match at {
            Some(at) => if fits(at) && (unit != 1_000_000 || at % 1_000_000 == 0) {
                Some(Value::Int(at / 1_000_000))
            } else {
                None
            },
            None => None,
        }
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
/// time is read there. A text without a `T` is no time. Any other text that does
/// not read as one is the vendor's, and so is a time that does not fit the 64 bits
/// of nanoseconds (before 1677 or after 2262): "a subset of Java's
/// DateTimeFormatter" does not say which other forms it takes.
pub open spec fn iso_time(s: Text, zone: Option<Text>) -> Option<Value> {
    if !s.contains('T') {
        Some(Value::Missing)
    } else {
        match (read_time(s), written_offset(s)) {
            (Some(at), Some(offset)) => {
                let read = match zone {
                    Some(zone) => {
                        let wall = at + offset * 1_000_000_000;
                        shown_at(zone, wall / 1_000_000_000) * 1_000_000_000 + wall % 1_000_000_000
                    },
                    None => at,
                };
                if s.len() > 10 && s[10] == 'T' && fits(at) && fits(read) {
                    Some(epoch_millis(read))
                } else {
                    None
                }
            },
            _ => None,
        }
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

/// Whether a pattern of Java's can begin with a number. A letter without padding
/// directly before one takes as many digits as it finds in the module's reading,
/// and Java's may take fewer: that is the vendor's.
pub open spec fn digits_first(f: Text) -> bool
    decreases f.len(),
{
    if f.len() == 0 {
        false
    } else if f[0] == 'y' || f[0] == 'd' || f[0] == 'H' || f[0] == 'm' || f[0] == 's' || f[0]
        == 'S' {
        true
    } else if f[0] == 'M' {
        run_length(f) < 3
    } else if f[0] == '[' {
        // The optional part may be taken or left out.
        digits_first(f.skip(1)) || match find(f, seq![']'], 1) {
            Some(end) => 1 <= end < f.len() && digits_first(f.skip(end + 1int)),
            None => false,
        }
    } else {
        '0' <= f[0] <= '9'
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
            Some(part) => if 0 < many <= f.len() && !(part.len() == 3 && part[1] == '-'
                && digits_first(f.skip(many as int))) {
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
/// `timezone`. `Some(None)` where the call names none and the field `@timezone`
/// is not there, and then "the timestamp will not be parsed". None where the
/// zone has no meaning: what only the field gives is read by the vendor, as for
/// `time:`.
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
        if there(field(q, "@timezone"@)) {
            None
        } else {
            Some(None)
        }
    }
}

/// Whether a format has a year, and with a day also its month: a day of no month is
/// no date, and no page says what the vendor makes of it.
pub open spec fn dates(f: Text) -> bool {
    &&& has_piece(f, Piece::Year)
    &&& has_piece(f, Piece::Day { short: true }) || has_piece(f, Piece::Day { short: false }) ==> {
        ||| has_piece(f, Piece::Month { short: true })
        ||| has_piece(f, Piece::Month { short: false })
        ||| has_piece(f, Piece::MonthName { short: true })
        ||| has_piece(f, Piece::MonthName { short: false })
    }
}

/// The characters that the parts of a format before its year take, where each of
/// them takes the same of every text; none where one does not, and without a year.
pub open spec fn before_year(ps: Seq<Piece>) -> Option<int>
    decreases ps.len(),
{
    if ps.len() == 0 {
        None
    } else if ps[0] is Year {
        Some(0int)
    } else {
        match (width(ps[0]), before_year(ps.skip(1))) {
            (Some(w), Some(b)) => Some(w + b),
            _ => None,
        }
    }
}

/// The characters that the parts of a format behind its year take, on the same
/// terms.
pub open spec fn after_year(ps: Seq<Piece>) -> Option<int>
    decreases ps.len(),
{
    if ps.len() == 0 {
        None
    } else if ps.last() is Year {
        Some(0int)
    } else {
        match (width(ps.last()), after_year(ps.drop_last())) {
            (Some(w), Some(a)) => Some(w + a),
            _ => None,
        }
    }
}

/// How many characters a part of a format reads, where that is one number.
pub open spec fn width(p: Piece) -> Option<int> {
    match p {
        Piece::Plain(_) => Some(1int),
        Piece::Year => Some(4int),
        Piece::Month { short } => if short {
            None
        } else {
            Some(2int)
        },
        Piece::Day { short } => if short {
            None
        } else {
            Some(2int)
        },
        Piece::Hour { short } => if short {
            None
        } else {
            Some(2int)
        },
        Piece::Minute | Piece::Second => Some(2int),
        Piece::MonthName { short } => if short {
            Some(3int)
        } else {
            None
        },
        Piece::Milli => Some(3int),
        Piece::Micro => Some(6int),
        Piece::Nano => Some(9int),
        _ => None,
    }
}

/// The four characters of a text where a format has its year, counted from the
/// start, else from the end; none where the format has it at no fixed place.
pub open spec fn written_year(ps: Seq<Piece>, s: Text) -> Option<Text> {
    match (before_year(ps), after_year(ps)) {
        (Some(b), _) => Some(between(s, TextUnit::Char, b, b + 4)),
        (None, Some(a)) => {
            let from = length(s, TextUnit::Char) - (a + 4);
            Some(between(s, TextUnit::Char, from, from + 4))
        },
        _ => None,
    }
}

/// Whether the first and the last month of a year of four digits start within
/// 64 bits of nanoseconds: 1678 to 2261.
pub open spec fn near_year(year: Text) -> bool {
    &&& parse_time("%Y"@, "UTC"@, year) matches Some(at) && fits(at)
    &&& parse_time("%Y%m"@, "UTC"@, year + "12"@) matches Some(at) && fits(at)
}

/// Whether a text that is read as no time may be a date of the format that does not
/// fit: the format has its year at no fixed place, or the number there is a year
/// outside 1678 to 2261. A text of more characters than a value can count, whose
/// year would be counted from its end, is no date of a pattern and is not one of these.
pub open spec fn far_year(f: Text, s: Text) -> bool {
    match pieces(f) {
        Some(ps) => !(before_year(ps) is None && after_year(ps) is Some && !fits(
            length(s, TextUnit::Char) as int,
        )) && match written_year(ps, s) {
            Some(year) => held_number(Value::Str(year)) is Some && !near_year(year),
            None => true,
        },
        None => true,
    }
}

/// `parseTimestamp()` of a value by a pattern of Java's: a year is needed, "a
/// pattern with another letter or without a year … the vendor guesses"
/// (`parseTimestamp`). An offset in the pattern with a `timezone` beside it has
/// no meaning here, nor one in an optional part, which a time may lack.
///
/// A date outside 64 bits of nanoseconds (before 1677 or after 2262) is the
/// vendor's. A module's reader of times gives nothing for such a date, as for a text
/// that is no date of the pattern, so a text that is read as no time is the vendor's
/// too where its year is outside 1678 to 2261 (`far_year`): an invalid date of such
/// a year is asked of the vendor with the rest.
pub open spec fn custom_time(q: Asked, args: Seq<(Text, Arg)>, format: Text, v: Value) -> Option<
    Value,
> {
    match java_formats(format) {
        None => None,
        Some(formats) => if !(forall|i: int|
            0 <= i < formats.len() ==> dates(#[trigger] formats[i])) {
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
                    Some(s) => match first_read(formats, zone, s) {
                        Some(at) if fits(at) => Some(epoch_millis(at)),
                        _ => if exists|i: int|
                            0 <= i < formats.len() && far_year(#[trigger] formats[i], s) {
                            None
                        } else {
                            Some(Value::Missing)
                        },
                    },
                    None => Some(Value::Missing),
                },
                Some(None) => Some(Value::Missing),
                None => None,
            }
        },
    }
}

/// Whether a word stands in a text from a place.
pub open spec fn stands_at(s: Text, i: int, word: Text) -> bool {
    0 <= i && i + word.len() <= s.len() && s.subrange(i, i + word.len()) == word
}

/// Whether a query reads, from a place, what `parseTimestamp()` writes beside its
/// value: it names `@timezone` or `@error`, or has a function of a part of a
/// time, whose zone is the former's (`time:dayOfMonth()` has none).
pub open spec fn stamp_read_at(query: Text, i: int) -> bool {
    let small = query.map_values(|c: char| ascii_lower(c));
    ||| stands_at(query, i, "@timezone"@)
    ||| stands_at(query, i, "@error"@)
    ||| stands_at(small, i, "time:"@) && !stands_at(small, i + 5, "dayofmonth"@)
}

/// This looks at the query's text alone. A saved search that the query calls has a
/// text of its own (`saved_search`, `stages/read/saved.rs`), but nothing says that
/// the texts that the lowering looked at are all of them, so a meaning that named
/// them could not be proved of the module. A query whose saved search alone reads the
/// two fields gets the box, though a value is said here.
pub open spec fn reads_stamps(query: Text) -> bool {
    exists|i: int| #[trigger] stamp_read_at(query, i)
}

/// The `parseTimestamp()` function: `field` is needed; `format` is ISO 8601
/// when left out. Without the case of letters it has no meaning here.
///
/// Beside its value it also writes `@timezone` and an error field: "If the
/// timestamp is parsed it will create a field @timestamp containing the parsed
/// timestamp in UTC milliseconds and a @timezone field containing the original
/// timezone", and `addErrors` says "Whether to add an error field to the event,
/// if it was not possible to find a timestamp". The value here is that of the
/// field of `as` alone, so a call that says how those two are written
/// (`addErrors`, `timezoneAs`, `timezoneField`), and a call in a query that reads
/// them, are the vendor's.
pub open spec fn parse_timestamp_given(q: Asked, args: Seq<(Text, Arg)>) -> Option<Value> {
    match (
        named_value(q, args, "field"@),
        literal_or(q, args, "format"@, default_format()),
        flag(q, args, "caseSensitive"@, true),
        argument(args, "addErrors"@) is None && argument(args, "timezoneAs"@) is None && argument(
            args,
            "timezoneField"@,
        ) is None && !reads_stamps(q.query),
    ) {
        (Some(v), Some(format), Some(true), true) => {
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
                        Some(s) => iso_time(s, zone),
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
    reveal(cast);
    assert(!(double(Value::Int(5)) is Missing)) by (compute);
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
        iso_time(seq!['s', 'o', 'o', 'n'], None) == Some(Value::Missing),
{
}

} // verus!
