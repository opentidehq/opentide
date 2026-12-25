//! Time zones: how far a zone's clocks are ahead of UTC at a time (specs/mir.md,
//! "Time zones").
//!
//! The IANA database publishes a file for each zone. Which bytes it holds is
//! data and no definition, so [`zone_file`] is only a name for them. What the
//! bytes say is defined here, from RFC 9636 ("TZif").
use vstd::prelude::*;

use crate::value::Text;

verus! {

/// The file that the IANA time zone database publishes for a name; none when
/// the evaluator's copy has no such name.
pub uninterp spec fn zone_file(zone: Text) -> Option<Seq<u8>>;

/// What a zone with a name is ahead when its file is not known. Nothing says,
/// and an evaluator refuses the name.
pub uninterp spec fn unknown_zone(zone: Text, at: int) -> int;

// ---- The file ----
/// "Four-octet unsigned integer, in network octet order."
pub open spec fn four(f: Seq<u8>, at: int) -> int {
    0x100_0000 * f[at] + 0x1_0000 * f[at + 1] + 0x100 * f[at + 2] + f[at + 3]
}

/// The same with a sign, in two's complement.
pub open spec fn four_signed(f: Seq<u8>, at: int) -> int {
    if four(f, at) < 0x8000_0000 {
        four(f, at)
    } else {
        four(f, at) - 0x1_0000_0000
    }
}

/// "Eight-octet" with a sign.
pub open spec fn eight_signed(f: Seq<u8>, at: int) -> int {
    0x1_0000_0000 * four_signed(f, at) + four(f, at + 4)
}

/// Whether a header starts here: "the four-octet ASCII sequence `TZif`", a
/// version of at least 2, 15 octets for later use and six counts.
pub open spec fn has_header(f: Seq<u8>, at: int) -> bool {
    &&& at + 44 <= f.len()
    &&& f[at] == 'T' as u8 && f[at + 1] == 'Z' as u8 && f[at + 2] == 'i' as u8 && f[at + 3]
        == 'f' as u8
    &&& f[at + 4] >= '2' as u8
}

/// How long the block of data after a header is, where a time takes `wide`
/// octets.
pub open spec fn data_length(f: Seq<u8>, at: int, wide: int) -> int {
    let isutcnt = four(f, at + 20);
    let isstdcnt = four(f, at + 24);
    let leapcnt = four(f, at + 28);
    let timecnt = four(f, at + 32);
    let typecnt = four(f, at + 36);
    let charcnt = four(f, at + 40);
    timecnt * wide + timecnt + typecnt * 6 + charcnt + leapcnt * (wide + 4) + isstdcnt + isutcnt
}

/// Where the second header starts: the first block of data has times of 4
/// octets, for older readers.
pub open spec fn second_header(f: Seq<u8>) -> int {
    44 + data_length(f, 0, 4)
}

/// "timecnt": how many changes the file lists.
pub open spec fn changes(f: Seq<u8>) -> int {
    four(f, second_header(f) + 32)
}

/// "typecnt": how many kinds of local time.
pub open spec fn kinds(f: Seq<u8>) -> int {
    four(f, second_header(f) + 36)
}

/// Where the second block of data starts.
pub open spec fn data(f: Seq<u8>) -> int {
    second_header(f) + 44
}

/// Where the footer starts.
pub open spec fn footer_at(f: Seq<u8>) -> int {
    data(f) + data_length(f, second_header(f), 8)
}

/// "Transition times": the second since the epoch at which a change is.
pub open spec fn change_at(f: Seq<u8>, i: int) -> int {
    eight_signed(f, data(f) + 8 * i)
}

/// "Transition types": the kind of local time from a change on.
pub open spec fn kind_from(f: Seq<u8>, i: int) -> int {
    f[data(f) + 8 * changes(f) + i] as int
}

/// "utoff": how many seconds a kind of local time is ahead of UTC.
pub open spec fn ahead_in(f: Seq<u8>, kind: int) -> int {
    four_signed(f, data(f) + 9 * changes(f) + 6 * kind)
}

// ---- The footer ----
/// A day of the year in a rule: "the d'th day of week w of month m".
pub ghost struct Day {
    /// The month, from 1.
    pub month: int,
    /// The week, from 1; 5 is the last one with such a day.
    pub week: int,
    /// The day of the week; 0 is Sunday.
    pub weekday: int,
    /// The second of the day on the clock before the change.
    pub second: int,
}

/// The rule after the last change.
pub ghost struct Rule {
    /// How far standard time is ahead of UTC.
    pub standard: int,
    /// How far summer time is, when it starts and when it ends.
    pub summer: Option<(int, Day, Day)>,
}

/// Where the digits that start here end, at most `most` of them.
pub open spec fn digits_end(f: Seq<u8>, at: int, most: nat) -> int
    decreases most,
{
    if most > 0 && at < f.len() && '0' as u8 <= f[at] <= '9' as u8 {
        digits_end(f, at + 1, (most - 1) as nat)
    } else {
        at
    }
}

/// The number they write.
pub open spec fn digits_value(f: Seq<u8>, from: int, to: int) -> int
    decreases to - from,
{
    if to <= from {
        0
    } else {
        10 * digits_value(f, from, to - 1) + (f[to - 1] - '0' as u8)
    }
}

/// A number of one to three digits, and where it ends.
pub open spec fn number(f: Seq<u8>, at: int) -> Option<(int, int)> {
    let to = digits_end(f, at, 3);
    if to == at {
        None
    } else {
        Some((digits_value(f, at, to), to))
    }
}

/// Whether this octet is here.
pub open spec fn is_at(f: Seq<u8>, at: int, c: char) -> bool {
    at < f.len() && f[at] == c as u8
}

/// A number after a `:`, or 0 when no `:` is here.
pub open spec fn after_colon(f: Seq<u8>, at: int) -> Option<(int, int)> {
    if is_at(f, at, ':') {
        number(f, at + 1)
    } else {
        Some((0, at))
    }
}

/// `[+-]hh[:mm[:ss]]` in seconds, and where it ends.
pub open spec fn time_of(f: Seq<u8>, at: int) -> Option<(int, int)> {
    let from = if is_at(f, at, '-') || is_at(f, at, '+') {
        at + 1
    } else {
        at
    };
    match number(f, from) {
        Some((hours, to)) => match after_colon(f, to) {
            Some((minutes, to)) => match after_colon(f, to) {
                Some((seconds, to)) => {
                    let much = 3600 * hours + 60 * minutes + seconds;
                    Some(
                        (
                            if is_at(f, at, '-') {
                                -much
                            } else {
                                much
                            },
                            to,
                        ),
                    )
                },
                None => None,
            },
            None => None,
        },
        None => None,
    }
}

/// Where the letters that start here end.
pub open spec fn letters_end(f: Seq<u8>, at: int) -> int
    decreases f.len() - at,
{
    if at < f.len() && ('A' as u8 <= f[at] <= 'Z' as u8 || 'a' as u8 <= f[at] <= 'z' as u8) {
        letters_end(f, at + 1)
    } else {
        at
    }
}

/// Where the next `>` is, or the end.
pub open spec fn bracket_end(f: Seq<u8>, at: int) -> int
    decreases f.len() - at,
{
    if at < f.len() && f[at] != '>' as u8 {
        bracket_end(f, at + 1)
    } else {
        at
    }
}

/// Where a name ends: letters, or anything between `<` and `>`.
pub open spec fn name_end(f: Seq<u8>, at: int) -> Option<int> {
    if is_at(f, at, '<') {
        let to = bracket_end(f, at + 1);
        if to < f.len() {
            Some(to + 1)
        } else {
            None
        }
    } else {
        let to = letters_end(f, at);
        if to == at {
            None
        } else {
            Some(to)
        }
    }
}

/// `,Mm.w.d[/time]`, at 02:00:00 when no time is given, and where it ends.
/// The database writes no other form of a day.
pub open spec fn day_of(f: Seq<u8>, at: int) -> Option<(Day, int)> {
    if !is_at(f, at, ',') || !is_at(f, at + 1, 'M') {
        None
    } else {
        match number(f, at + 2) {
            Some((month, to)) if is_at(f, to, '.') => match number(f, to + 1) {
                Some((week, to)) if is_at(f, to, '.') => match number(f, to + 1) {
                    Some((weekday, to)) if 1 <= month <= 12 && 1 <= week <= 5 && weekday
                        <= 6 => if is_at(f, to, '/') {
                        match time_of(f, to + 1) {
                            Some((second, to)) => Some((Day { month, week, weekday, second }, to)),
                            None => None,
                        }
                    } else {
                        Some((Day { month, week, weekday, second: 7200 }, to))
                    },
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }
}

/// The rule between the two line ends of the footer, in the form of POSIX's
/// `TZ`: `std offset[dst[offset],start,end]`. There an offset is how far UTC is
/// ahead of the clock, and summer time is an hour ahead of standard time when
/// it has no offset of its own.
pub open spec fn rule_of(f: Seq<u8>, at: int) -> Option<Rule> {
    if !is_at(f, at, '\n') {
        None
    } else {
        match name_end(f, at + 1) {
            None => None,
            Some(to) => match time_of(f, to) {
                None => None,
                Some((behind, to)) => if is_at(f, to, '\n') {
                    Some(Rule { standard: -behind, summer: None })
                } else {
                    match name_end(f, to) {
                        None => None,
                        Some(to) => match if is_at(f, to, ',') {
                            Some((behind - 3600, to))
                        } else {
                            time_of(f, to)
                        } {
                            None => None,
                            Some((summer, to)) => match day_of(f, to) {
                                None => None,
                                Some((start, to)) => match day_of(f, to) {
                                    None => None,
                                    Some((end, to)) => if is_at(f, to, '\n') {
                                        Some(
                                            Rule {
                                                standard: -behind,
                                                summer: Some((-summer, start, end)),
                                            },
                                        )
                                    } else {
                                        None
                                    },
                                },
                            },
                        },
                    }
                },
            },
        }
    }
}

/// Whether so many seconds are less than a day either way.
pub open spec fn within_a_day(ahead: int) -> bool {
    -86400 < ahead < 86400
}

/// Whether a file can be read: both headers, the data and the rule are there,
/// each change names a kind of time that the file has, and no clock is a day or
/// more from UTC.
#[verifier::opaque]
pub open spec fn is_readable(f: Seq<u8>) -> bool {
    &&& has_header(f, 0)
    &&& has_header(f, second_header(f))
    &&& footer_at(f) <= f.len()
    &&& forall|i: int| 0 <= i < changes(f) ==> #[trigger] kind_from(f, i) < kinds(f)
    &&& kinds(f) > 0
    &&& forall|i: int| 0 <= i < kinds(f) ==> within_a_day(#[trigger] ahead_in(f, i))
    &&& rule_of(f, footer_at(f)) matches Some(rule) && within_a_day(rule.standard) && (
    rule.summer matches Some((ahead, _, _)) ==> within_a_day(ahead))
}

// ---- What it says ----
/// The day of the epoch on which a rule's day falls in a year.
pub open spec fn day_in(year: int, day: Day) -> int {
    let first = crate::text::day_number(year, day.month, 1);
    let next = if day.month == 12 {
        crate::text::day_number(year + 1, 1, 1)
    } else {
        crate::text::day_number(year, day.month + 1, 1)
    };
    // 1970-01-01 was a Thursday.
    let found = first + (day.weekday - (first + 4)) % 7 + 7 * (day.week - 1);
    if found >= next {
        found - 7
    } else {
        found
    }
}

/// How far the clocks are ahead at a second by the rule. Summer time starts by
/// the clock of standard time and ends by its own; south of the equator it ends
/// first in a year.
pub open spec fn ahead_by(rule: Rule, at: int) -> int {
    match rule.summer {
        None => rule.standard,
        Some((summer, start, end)) => {
            let year = crate::text::date((at + rule.standard) / 86400).0;
            let from = day_in(year, start) * 86400 + start.second - rule.standard;
            let to = day_in(year, end) * 86400 + end.second - summer;
            let is_summer = if from < to {
                from <= at < to
            } else {
                !(to <= at < from)
            };
            if is_summer {
                summer
            } else {
                rule.standard
            }
        },
    }
}

/// How many of the first `n` changes are left when those at the end that are
/// after a second are taken away.
pub open spec fn passed(f: Seq<u8>, at: int, n: nat) -> nat
    decreases n,
{
    if n > 0 && change_at(f, n - 1) > at {
        passed(f, at, (n - 1) as nat)
    } else {
        n
    }
}

/// "The last change at or before the time, the file's first kind of time before
/// every change, and after the last one the rule in its footer."
#[verifier::opaque]
pub open spec fn ahead_of(f: Seq<u8>, at: int) -> int {
    let n = passed(f, at, changes(f) as nat);
    if n == changes(f) {
        match rule_of(f, footer_at(f)) {
            Some(rule) => ahead_by(rule, at),
            None => 0,
        }
    } else if n == 0 {
        ahead_in(f, 0)
    } else {
        ahead_in(f, kind_from(f, n - 1))
    }
}

/// How far a named zone's clocks are ahead of UTC at a second of the epoch.
pub open spec fn named_ahead(zone: Text, at: int) -> int {
    match zone_file(zone) {
        Some(f) if is_readable(f) => ahead_of(f, at),
        _ => unknown_zone(zone, at),
    }
}

/// How far any zone's clocks are.
pub open spec fn ahead(zone: Text, at: int) -> int {
    if zone == "UTC"@ {
        0
    } else {
        match crate::text::fixed_offset(zone) {
            Some(ahead) => ahead,
            None => named_ahead(zone, at),
        }
    }
}

/// The second of the epoch at which a zone's clocks show a date and time, given
/// as the seconds since 1970-01-01T00:00:00 on that clock. "One that they show
/// twice is the first of the two, and one that they skip is read with the
/// offset from before the change."
///
/// No zone has two changes within two days, so the clocks of a day before and a
/// day after are the only two there are.
#[verifier::opaque]
pub open spec fn shown_at(zone: Text, wall: int) -> int {
    let before = ahead(zone, wall - 86400);
    let after = ahead(zone, wall + 86400);
    if ahead(zone, wall - before) != before && ahead(zone, wall - after) == after {
        wall - after
    } else {
        wall - before
    }
}

} // verus!
