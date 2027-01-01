//! Dates in a format (specs/mir.md, "Dates in a format"): the letters,
//! what `format_time` writes for each, and what `parse_time` reads.
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]
use vstd::prelude::*;

use crate::text::*;
use crate::value::Text;

verus! {

/// A part of a format. `%F`, `%T`, `%R` and `%D` are several.
#[derive(Clone, Copy)]
pub enum Piece {
    /// A character that stands for itself.
    Plain(char),
    /// `%Y`.
    Year,
    /// `%y`.
    ShortYear,
    /// `%m`, and `%-m` when it is short.
    Month {
        /// Whether it takes one digit where that is enough.
        short: bool,
    },
    /// `%d` and `%-d`.
    Day {
        /// Whether it takes one digit where that is enough.
        short: bool,
    },
    /// `%H` and `%-H`.
    Hour {
        /// Whether it takes one digit where that is enough.
        short: bool,
    },
    /// `%I` and `%-I`.
    Twelve {
        /// Whether it takes one digit where that is enough.
        short: bool,
    },
    /// `%M`.
    Minute,
    /// `%S`.
    Second,
    /// `%p`.
    Half,
    /// `%B`, and `%b` when it is short.
    MonthName {
        /// Whether it is its first three letters.
        short: bool,
    },
    /// `%3f`.
    Milli,
    /// `%6f`.
    Micro,
    /// `%9f`.
    Nano,
    /// `%z`.
    Offset,
    /// `%D`, one part because `parse_time` does not take it, and does take each
    /// of the letters it stands for.
    Slashed,
    /// `%e`.
    PaddedDay,
    /// `%A`, and `%a` when it is short.
    DayName {
        /// Whether it is its first three letters.
        short: bool,
    },
    /// `%j`.
    YearDay,
    /// `%u`.
    FromMonday,
    /// `%w`.
    FromSunday,
    /// `%U`.
    SundayWeek,
    /// `%W`.
    MondayWeek,
}

/// The parts that the letters after a `%` are, and how many letters.
pub open spec fn lettered(s: Text) -> Option<(Seq<Piece>, int)> {
    if s.len() == 0 {
        None
    } else if s[0] == '-' {
        if s.len() < 2 {
            None
        } else if s[1] == 'm' {
            Some((seq![Piece::Month { short: true }], 2))
        } else if s[1] == 'd' {
            Some((seq![Piece::Day { short: true }], 2))
        } else if s[1] == 'H' {
            Some((seq![Piece::Hour { short: true }], 2))
        } else if s[1] == 'I' {
            Some((seq![Piece::Twelve { short: true }], 2))
        } else {
            None
        }
    } else if s[0] == '3' || s[0] == '6' || s[0] == '9' {
        if s.len() < 2 || s[1] != 'f' {
            None
        } else if s[0] == '3' {
            Some((seq![Piece::Milli], 2))
        } else if s[0] == '6' {
            Some((seq![Piece::Micro], 2))
        } else {
            Some((seq![Piece::Nano], 2))
        }
    } else {
        let c = s[0];
        let (month, day) = (Piece::Month { short: false }, Piece::Day { short: false });
        let hour = Piece::Hour { short: false };
        let made = if c == '%' {
            seq![Piece::Plain('%')]
        } else if c == 'Y' {
            seq![Piece::Year]
        } else if c == 'y' {
            seq![Piece::ShortYear]
        } else if c == 'm' {
            seq![month]
        } else if c == 'd' {
            seq![day]
        } else if c == 'H' {
            seq![hour]
        } else if c == 'I' {
            seq![Piece::Twelve { short: false }]
        } else if c == 'M' {
            seq![Piece::Minute]
        } else if c == 'S' {
            seq![Piece::Second]
        } else if c == 'p' {
            seq![Piece::Half]
        } else if c == 'B' {
            seq![Piece::MonthName { short: false }]
        } else if c == 'b' {
            seq![Piece::MonthName { short: true }]
        } else if c == 'z' {
            seq![Piece::Offset]
        } else if c == 'F' {
            seq![Piece::Year, Piece::Plain('-'), month, Piece::Plain('-'), day]
        } else if c == 'T' {
            seq![hour, Piece::Plain(':'), Piece::Minute, Piece::Plain(':'), Piece::Second]
        } else if c == 'R' {
            seq![hour, Piece::Plain(':'), Piece::Minute]
        } else if c == 'D' {
            seq![Piece::Slashed]
        } else if c == 'e' {
            seq![Piece::PaddedDay]
        } else if c == 'A' {
            seq![Piece::DayName { short: false }]
        } else if c == 'a' {
            seq![Piece::DayName { short: true }]
        } else if c == 'j' {
            seq![Piece::YearDay]
        } else if c == 'u' {
            seq![Piece::FromMonday]
        } else if c == 'w' {
            seq![Piece::FromSunday]
        } else if c == 'U' {
            seq![Piece::SundayWeek]
        } else if c == 'W' {
            seq![Piece::MondayWeek]
        } else {
            seq![]
        };
        if made.len() == 0 {
            None
        } else {
            Some((made, 1))
        }
    }
}

/// The parts of a format. "Every other character stands for itself." One with
/// another letter, or that ends in a single `%`, has none.
#[verifier::opaque]
pub open spec fn pieces(format: Text) -> Option<Seq<Piece>>
    decreases format.len(),
{
    if format.len() == 0 {
        Some(seq![])
    } else if format[0] != '%' {
        match pieces(format.skip(1)) {
            Some(rest) => Some(seq![Piece::Plain(format[0])] + rest),
            None => None,
        }
    } else {
        match lettered(format.skip(1)) {
            Some((made, many)) if many > 0 => match pieces(format.skip(1 + many)) {
                Some(rest) => Some(made + rest),
                None => None,
            },
            _ => None,
        }
    }
}

/// Whether `parse_time` takes a part.
pub open spec fn is_read(p: Piece) -> bool {
    match p {
        Piece::Slashed
        | Piece::PaddedDay
        | Piece::DayName { .. }
        | Piece::YearDay
        | Piece::FromMonday
        | Piece::FromSunday
        | Piece::SundayWeek
        | Piece::MondayWeek => false,
        _ => true,
    }
}

/// Whether a format is one of `format_time`'s: "a module whose format has
/// another letter after a `%`, or ends in a single `%`, is refused".
#[verifier::opaque]
pub open spec fn is_format(format: Text) -> bool {
    pieces(format) is Some
}

/// Whether it is one of `parse_time`'s: "so is a `parse_time` with a letter
/// that only `format_time` takes".
#[verifier::opaque]
pub open spec fn is_read_format(format: Text) -> bool {
    pieces(format) matches Some(ps) && forall|i: int|
        0 <= i < ps.len() ==> is_read(#[trigger] ps[i])
}

/// "The month in English."
pub open spec fn month_name(month: int, short: bool) -> Text {
    let name = if month == 1 {
        "January"@
    } else if month == 2 {
        "February"@
    } else if month == 3 {
        "March"@
    } else if month == 4 {
        "April"@
    } else if month == 5 {
        "May"@
    } else if month == 6 {
        "June"@
    } else if month == 7 {
        "July"@
    } else if month == 8 {
        "August"@
    } else if month == 9 {
        "September"@
    } else if month == 10 {
        "October"@
    } else if month == 11 {
        "November"@
    } else {
        "December"@
    };
    if short {
        name.take(3)
    } else {
        name
    }
}

/// "The day of the week in English"; 1 is Monday.
pub open spec fn day_name(weekday: int, short: bool) -> Text {
    let name = if weekday == 1 {
        "Monday"@
    } else if weekday == 2 {
        "Tuesday"@
    } else if weekday == 3 {
        "Wednesday"@
    } else if weekday == 4 {
        "Thursday"@
    } else if weekday == 5 {
        "Friday"@
    } else if weekday == 6 {
        "Saturday"@
    } else {
        "Sunday"@
    };
    if short {
        name.take(3)
    } else {
        name
    }
}

/// Two digits, or "the same without a zero before it".
pub open spec fn two(n: int, short: bool) -> Text {
    if short && n < 10 {
        last_digits(n, 1)
    } else {
        last_digits(n, 2)
    }
}

/// "The hour from 01 to 12."
pub open spec fn twelve(hour: int) -> int {
    (hour + 11) % 12 + 1
}

/// What `format_time` writes for a part, on clocks that show `c` and are so
/// many seconds ahead of UTC.
pub open spec fn written(p: Piece, c: Civil, ahead: int) -> Text {
    let hour = c.second / 3600;
    let day = day_number(c.year, c.month, c.day);
    // Monday is 1, as `date_part` has it.
    let weekday = (day + 3) % 7 + 1;
    let yearday = day - day_number(c.year, 1, 1) + 1;
    match p {
        Piece::Plain(c) => seq![c],
        Piece::Year => last_digits(c.year, 4),
        Piece::ShortYear => last_digits(c.year, 2),
        Piece::Month { short } => two(c.month, short),
        Piece::Day { short } => two(c.day, short),
        Piece::Hour { short } => two(hour, short),
        Piece::Twelve { short } => two(twelve(hour), short),
        Piece::Minute => last_digits(c.second / 60 % 60, 2),
        Piece::Second => last_digits(c.second % 60, 2),
        Piece::Half => if hour < 12 {
            seq!['A', 'M']
        } else {
            seq!['P', 'M']
        },
        Piece::MonthName { short } => month_name(c.month, short),
        // "The rest cut off."
        Piece::Milli => last_digits(c.nano / 1_000_000, 3),
        Piece::Micro => last_digits(c.nano / 1000, 6),
        Piece::Nano => last_digits(c.nano, 9),
        // "Its seconds are cut off."
        Piece::Offset => {
            let much = if ahead < 0 {
                -ahead
            } else {
                ahead
            };
            seq![
                if ahead < 0 {
                    '-'
                } else {
                    '+'
                },
            ] + last_digits(much / 3600, 2) + last_digits(much / 60 % 60, 2)
        },
        // "`%m/%d/%y`."
        Piece::Slashed => last_digits(c.month, 2) + seq!['/'] + last_digits(c.day, 2) + seq!['/']
            + last_digits(c.year, 2),
        // "A space before a single digit."
        Piece::PaddedDay => if c.day < 10 {
            seq![' '] + last_digits(c.day, 1)
        } else {
            last_digits(c.day, 2)
        },
        Piece::DayName { short } => day_name(weekday, short),
        Piece::YearDay => last_digits(yearday, 3),
        Piece::FromMonday => last_digits(weekday, 1),
        Piece::FromSunday => last_digits(weekday % 7, 1),
        // "From the first Sunday or the first Monday; the days before it are in
        // week 00."
        Piece::SundayWeek => last_digits((yearday + 6 - weekday % 7) / 7, 2),
        Piece::MondayWeek => last_digits((yearday + 6 - (weekday - 1)) / 7, 2),
    }
}

/// What it writes for the first `n` parts.
pub open spec fn all_written(ps: Seq<Piece>, n: nat, c: Civil, ahead: int) -> Text
    decreases n,
{
    if n == 0 {
        seq![]
    } else {
        all_written(ps, (n - 1) as nat, c, ahead) + written(ps[n - 1], c, ahead)
    }
}

/// A date in a format's letters. A module has no other format than those that
/// have parts.
#[verifier::opaque]
pub open spec fn format_time(format: Text, zone: Text, at: int) -> Text {
    match pieces(format) {
        Some(ps) => all_written(
            ps,
            ps.len(),
            civil(zone, at),
            crate::zone::ahead(zone, at / second()),
        ),
        None => seq![],
    }
}

/// What a text says of a time, as far as it was read.
pub ghost struct Said {
    /// `%Y`.
    pub year: Option<int>,
    /// `%y`.
    pub short_year: Option<int>,
    /// The month.
    pub month: Option<int>,
    /// The day.
    pub day: Option<int>,
    /// `%H`.
    pub hour: Option<int>,
    /// `%I`.
    pub twelve: Option<int>,
    /// `%p`: 0 or 1.
    pub half: Option<int>,
    /// The minute.
    pub minute: Option<int>,
    /// The second.
    pub second: Option<int>,
    /// `%3f`.
    pub milli: Option<int>,
    /// `%6f`.
    pub micro: Option<int>,
    /// `%9f`.
    pub nano: Option<int>,
    /// `%z`, in seconds.
    pub offset: Option<int>,
}

/// Nothing yet.
pub open spec fn unsaid() -> Said {
    Said {
        year: None,
        short_year: None,
        month: None,
        day: None,
        hour: None,
        twelve: None,
        half: None,
        minute: None,
        second: None,
        milli: None,
        micro: None,
        nano: None,
        offset: None,
    }
}

/// Where the digits that start here end, at most `most` of them.
pub open spec fn digits_end(s: Text, at: int, most: nat) -> int
    decreases most,
{
    if most > 0 && at < s.len() && '0' <= s[at] <= '9' {
        digits_end(s, at + 1, (most - 1) as nat)
    } else {
        at
    }
}

/// The number of `least` to `most` digits that stands here, and where it ends:
/// "it takes a second digit wherever there is one".
pub open spec fn number_here(s: Text, at: int, least: nat, most: nat) -> Option<(int, int)> {
    let to = digits_end(s, at, most);
    if to < at + least {
        None
    } else {
        Some((digits_value(s.subrange(at, to)) as int, to))
    }
}

/// Whether a text stands here.
pub open spec fn stands(s: Text, at: int, what: Text) -> bool {
    at + what.len() <= s.len() && s.subrange(at, at + what.len()) == what
}

/// The month whose name stands here, from this one on, and where it ends.
pub open spec fn month_here(s: Text, at: int, short: bool, from: int) -> Option<(int, int)>
    decreases 13 - from,
{
    if from > 12 {
        None
    } else if stands(s, at, month_name(from, short)) {
        Some((from, at + month_name(from, short).len()))
    } else {
        month_here(s, at, short, from + 1)
    }
}

/// `+hhmm` or `-hhmm` in seconds, and where it ends. "An offset of 24 hours or
/// 60 minutes" fails.
pub open spec fn offset_here(s: Text, at: int) -> Option<(int, int)> {
    if at >= s.len() || (s[at] != '+' && s[at] != '-') {
        None
    } else {
        match number_here(s, at + 1, 2, 2) {
            Some((hours, to)) => match number_here(s, to, 2, 2) {
                Some((minutes, to)) => if hours < 24 && minutes < 60 {
                    let much = 3600 * hours + 60 * minutes;
                    Some(
                        (
                            if s[at] == '-' {
                                -much
                            } else {
                                much
                            },
                            to,
                        ),
                    )
                } else {
                    None
                },
                None => None,
            },
            None => None,
        }
    }
}

/// The number a part of a format reads here, and where it ends.
pub open spec fn value_here(p: Piece, s: Text, at: int) -> Option<(int, int)> {
    match p {
        Piece::Plain(c) => if at < s.len() && s[at] == c {
            Some((0, at + 1))
        } else {
            None
        },
        Piece::Year => number_here(s, at, 4, 4),
        Piece::ShortYear | Piece::Minute | Piece::Second => number_here(s, at, 2, 2),
        Piece::Month { short }
        | Piece::Day { short }
        | Piece::Hour { short }
        | Piece::Twelve { short } => number_here(
            s,
            at,
            if short {
                1
            } else {
                2
            },
            2,
        ),
        Piece::Half => if at + 1 < s.len() && s[at + 1] == 'M' && s[at] == 'A' {
            Some((0, at + 2))
        } else if at + 1 < s.len() && s[at + 1] == 'M' && s[at] == 'P' {
            Some((1, at + 2))
        } else {
            None
        },
        Piece::MonthName { short } => month_here(s, at, short, 1),
        Piece::Milli => number_here(s, at, 3, 3),
        Piece::Micro => number_here(s, at, 6, 6),
        Piece::Nano => number_here(s, at, 9, 9),
        Piece::Offset => offset_here(s, at),
        // "No": `is_read_format` has none of the others.
        _ => None,
    }
}

/// What was said with one thing more: "a letter that stands twice with two
/// values" fails.
pub open spec fn also(before: Option<int>, n: int) -> Option<Option<int>> {
    match before {
        Some(m) if m != n => None,
        _ => Some(Some(n)),
    }
}

/// What a text says with what one part more has read.
pub open spec fn say(f: Said, p: Piece, n: int) -> Option<Said> {
    match p {
        Piece::Year => match also(f.year, n) {
            Some(year) => Some(Said { year, ..f }),
            None => None,
        },
        Piece::ShortYear => match also(f.short_year, n) {
            Some(short_year) => Some(Said { short_year, ..f }),
            None => None,
        },
        Piece::Month { .. } | Piece::MonthName { .. } => match also(f.month, n) {
            Some(month) => Some(Said { month, ..f }),
            None => None,
        },
        Piece::Day { .. } => match also(f.day, n) {
            Some(day) => Some(Said { day, ..f }),
            None => None,
        },
        Piece::Hour { .. } => match also(f.hour, n) {
            Some(hour) => Some(Said { hour, ..f }),
            None => None,
        },
        Piece::Twelve { .. } => match also(f.twelve, n) {
            Some(twelve) => Some(Said { twelve, ..f }),
            None => None,
        },
        Piece::Half => match also(f.half, n) {
            Some(half) => Some(Said { half, ..f }),
            None => None,
        },
        Piece::Minute => match also(f.minute, n) {
            Some(minute) => Some(Said { minute, ..f }),
            None => None,
        },
        Piece::Second => match also(f.second, n) {
            Some(second) => Some(Said { second, ..f }),
            None => None,
        },
        Piece::Milli => match also(f.milli, n) {
            Some(milli) => Some(Said { milli, ..f }),
            None => None,
        },
        Piece::Micro => match also(f.micro, n) {
            Some(micro) => Some(Said { micro, ..f }),
            None => None,
        },
        Piece::Nano => match also(f.nano, n) {
            Some(nano) => Some(Said { nano, ..f }),
            None => None,
        },
        Piece::Offset => match also(f.offset, n) {
            Some(offset) => Some(Said { offset, ..f }),
            None => None,
        },
        _ => Some(f),
    }
}

/// What a text says from here on, read by the parts from the `i`th: "from its
/// first character to its last".
#[verifier::opaque]
pub open spec fn said(ps: Seq<Piece>, i: int, s: Text, at: int, f: Said) -> Option<Said>
    decreases ps.len() - i,
{
    if i >= ps.len() {
        if at == s.len() {
            Some(f)
        } else {
            None
        }
    } else {
        match value_here(ps[i], s, at) {
            Some((n, to)) => match say(f, ps[i], n) {
                Some(f) => said(ps, i + 1, s, to, f),
                None => None,
            },
            None => None,
        }
    }
}

/// The value, or what stands for one that is not there.
pub open spec fn or(n: Option<int>, other: int) -> int {
    match n {
        Some(n) => n,
        None => other,
    }
}

/// The year. "`%y` is 1969 to 2068, as in POSIX."
pub open spec fn year_of(f: Said) -> int {
    match (f.year, f.short_year) {
        (Some(year), _) => year,
        (None, Some(year)) => if year > 68 {
            1900 + year
        } else {
            2000 + year
        },
        _ => 1970,
    }
}

/// The hour. "`%I` without `%p` is before noon, and `%p` without an hour is
/// midnight or noon."
pub open spec fn hour_of(f: Said) -> int {
    match f.hour {
        Some(hour) => hour,
        None => or(f.twelve, 12) % 12 + 12 * or(f.half, 0),
    }
}

/// The nanosecond, from the longest fraction there is.
pub open spec fn nano_of(f: Said) -> int {
    match (f.nano, f.micro, f.milli) {
        (Some(nano), _, _) => nano,
        (None, Some(micro), _) => micro * 1000,
        (None, None, Some(milli)) => milli * 1_000_000,
        _ => 0,
    }
}

/// Whether there is such a time: no part "has no such value", and no "two parts
/// disagree".
pub open spec fn is_time(f: Said) -> bool {
    let (year, month, day) = (year_of(f), or(f.month, 1), or(f.day, 1));
    let (hour, nano) = (hour_of(f), nano_of(f));
    &&& 1 <= month <= 12
    &&& 1 <= day <= month_days(year, month)
    &&& hour < 24
    &&& or(f.minute, 0) < 60
    &&& or(f.second, 0) < 60
    &&& f.short_year matches Some(short) ==> year == if short > 68 {
        1900 + short
    } else {
        2000 + short
    }
    &&& f.twelve matches Some(n) ==> 1 <= n <= 12 && twelve(hour) == n
    &&& f.half matches Some(half) ==> hour / 12 == half
    &&& f.micro matches Some(micro) ==> nano / 1000 == micro
    &&& f.milli matches Some(milli) ==> nano / 1_000_000 == milli
}

/// The time. "A part that the format does not have is that of
/// 1970-01-01T00:00:00", and with `%z` "`zone` then says nothing".
pub open spec fn time_said(f: Said, zone: Text) -> int {
    let wall = day_number(year_of(f), or(f.month, 1), or(f.day, 1)) * 86400 + hour_of(f) * 3600
        + or(f.minute, 0) * 60 + or(f.second, 0);
    let at = match f.offset {
        Some(ahead) => wall - ahead,
        None => crate::zone::shown_at(zone, wall),
    };
    at * second() + nano_of(f)
}

/// The time a text in a format writes.
#[verifier::opaque]
pub open spec fn parse_time(format: Text, zone: Text, s: Text) -> Option<int> {
    match pieces(format) {
        Some(ps) => match said(ps, 0, s, 0, unsaid()) {
            Some(f) if is_time(f) => Some(time_said(f, zone)),
            _ => None,
        },
        None => None,
    }
}

} // verus!
