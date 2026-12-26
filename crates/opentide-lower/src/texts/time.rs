//! Times in the texts of a query, and moves of the time of the run.

use vstd::prelude::*;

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
        match (day_in(text.take(at as int)), clock_in(time.take(zone)), offset_in(time.skip(zone))) {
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
    } else if !(text[0] == '+' || text[0] == '-') || many + 1 >= text.len() || count
        > 0x7fff_ffff {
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

/// What moves the time of the run in `now-5m-30s`. None for a text that does not begin so,
/// and nothing in it where that is not read: a calendar's months, and rounding (`now/d`).
pub closed spec fn moves_in(text: Text) -> Option<Option<Seq<(bool, int)>>> {
    if text.len() >= 3 && text.take(3) == "now"@ {
        Some(moves_after(text.skip(3)))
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
