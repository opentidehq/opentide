//! Dates in a format: `format_time` and `parse_time`, equal to
//! `opentide_semantics::dated` (specs/mir.md, "Dates in a format").
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::dated as formal;
use opentide_semantics::dated::Piece;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    civil as formal_civil, day_number, digits_value, fits, last_digits, month_days, second,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

use crate::as_text::{last, parted, seconds};
use crate::dates::{Civil, civil, number_of};
#[cfg(verus_keep_ghost)]
use crate::dates::{means, small};
use crate::hours::days_in;
use crate::read::characters;
use crate::zone::{Clocks, ahead, shown_at};
#[cfg(verus_keep_ghost)]
use crate::zone::{clock_ahead, is_clock, lemma_bounded, lemma_clock};

/// The parts that the letters after a `%` are, put behind the others; how many
/// letters, and `None` when they are no part.
#[verus_spec(r =>
    requires
        from <= s@.len() <= usize::MAX,
    ensures
        match r {
            Some(many) => formal::lettered(s@.skip(from as int)) matches Some((made, n)) && n == many
                && final(out)@ == old(out)@ + made && 0 < many && from + many <= s@.len(),
            None => formal::lettered(s@.skip(from as int)) is None,
        },
)]
#[expect(clippy::too_many_lines, reason = "each letter has an arm")]
fn lettered(out: &mut Vec<Piece>, s: &[char], from: usize) -> Option<usize> {
    let left = s.len() - from;
    proof_decl! { let ghost before = out@; }
    proof! {
        assert(s@.skip(from as int).len() == left);
        if left > 0 { assert(s@.skip(from as int)[0] == s@[from as int]); }
        if left > 1 { assert(s@.skip(from as int)[1] == s@[from + 1]); }
    }
    if left == 0 {
        return None;
    }
    let first = s[from];
    if first == '-' || first == '3' || first == '6' || first == '9' {
        if left < 2 {
            return None;
        }
        let made = match (first, s[from + 1]) {
            ('-', 'm') => Piece::Month { short: true },
            ('-', 'd') => Piece::Day { short: true },
            ('-', 'H') => Piece::Hour { short: true },
            ('-', 'I') => Piece::Twelve { short: true },
            ('3', 'f') => Piece::Milli,
            ('6', 'f') => Piece::Micro,
            ('9', 'f') => Piece::Nano,
            _ => return None,
        };
        out.push(made);
        proof! { assert(out@ =~= before + seq![made]); }
        return Some(2);
    }
    let (month, day) = (Piece::Month { short: false }, Piece::Day { short: false });
    let hour = Piece::Hour { short: false };
    match first {
        'F' => {
            out.push(Piece::Year);
            out.push(Piece::Plain('-'));
            out.push(month);
            out.push(Piece::Plain('-'));
            out.push(day);
            proof! {
                let made = seq![Piece::Year, Piece::Plain('-'), month, Piece::Plain('-'), day];
                assert(out@ =~= before + made);
            }
        }
        'T' => {
            out.push(hour);
            out.push(Piece::Plain(':'));
            out.push(Piece::Minute);
            out.push(Piece::Plain(':'));
            out.push(Piece::Second);
            proof! {
                let made = seq![hour, Piece::Plain(':'), Piece::Minute, Piece::Plain(':'), Piece::Second];
                assert(out@ =~= before + made);
            }
        }
        'R' => {
            out.push(hour);
            out.push(Piece::Plain(':'));
            out.push(Piece::Minute);
            proof! { assert(out@ =~= before + seq![hour, Piece::Plain(':'), Piece::Minute]); }
        }
        'D' => {
            out.push(month);
            out.push(Piece::Plain('/'));
            out.push(day);
            out.push(Piece::Plain('/'));
            out.push(Piece::ShortYear);
            proof! {
                let made = seq![month, Piece::Plain('/'), day, Piece::Plain('/'), Piece::ShortYear];
                assert(out@ =~= before + made);
            }
        }
        _ => {
            let made = match first {
                '%' => Piece::Plain('%'),
                'Y' => Piece::Year,
                'y' => Piece::ShortYear,
                'm' => month,
                'd' => day,
                'H' => hour,
                'I' => Piece::Twelve { short: false },
                'M' => Piece::Minute,
                'S' => Piece::Second,
                'p' => Piece::Half,
                'B' => Piece::MonthName { short: false },
                'b' => Piece::MonthName { short: true },
                'z' => Piece::Offset,
                'e' => Piece::PaddedDay,
                'A' => Piece::DayName { short: false },
                'a' => Piece::DayName { short: true },
                'j' => Piece::YearDay,
                'u' => Piece::FromMonday,
                'w' => Piece::FromSunday,
                'U' => Piece::SundayWeek,
                'W' => Piece::MondayWeek,
                _ => return None,
            };
            out.push(made);
            proof! { assert(out@ =~= before + seq![made]); }
        }
    }
    Some(1)
}

/// The parts of a format; `None` when it has a letter that no format has.
#[verus_spec(r =>
    ensures
        match r {
            Some(r) => formal::pieces(format@) == Some(r@),
            None => formal::pieces(format@) is None,
        },
)]
fn pieces(format: &str) -> Option<Vec<Piece>> {
    let s = characters(format);
    let size = s.len();
    let mut out: Vec<Piece> = Vec::new();
    let mut at: usize = 0;
    proof! {
        assert(s@.skip(0) =~= s@);
        assert(forall|x: Seq<Piece>| Seq::<Piece>::empty() + x =~= x);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= size == s@.len(),
            s@ == format@,
            formal::pieces(s@) == match formal::pieces(s@.skip(at as int)) {
                Some(rest) => Some(out@ + rest),
                None => None,
            },
        decreases size - at,
    ))]
    while at < size {
        proof! { reveal_with_fuel(formal::pieces, 1); }
        proof_decl! { let ghost before = out@; let ghost rest = s@.skip(at as int); }
        proof! { assert(rest.skip(1) =~= s@.skip(at + 1)); }
        if s[at] == '%' {
            let many = lettered(&mut out, s.as_slice(), at + 1)?;
            proof! {
                let made = formal::lettered(rest.skip(1))->Some_0.0;
                assert(rest.skip(1 + many) =~= s@.skip(at + 1 + many));
                assert(forall|x: Seq<Piece>| before + (made + x) =~= out@ + x);
            }
            at += 1 + many;
        } else {
            out.push(Piece::Plain(s[at]));
            proof! {
                assert(forall|x: Seq<Piece>| before + (seq![Piece::Plain(s@[at as int])] + x) =~= out@ + x);
            }
            at += 1;
        }
    }
    proof! {
        reveal_with_fuel(formal::pieces, 1);
        assert(out@ + Seq::<Piece>::empty() =~= out@);
    }
    Some(out)
}

/// Whether `format_time` takes a format.
#[verus_spec(r =>
    ensures
        r == formal::is_format(format@),
)]
pub fn is_format(format: &str) -> bool {
    proof! { reveal(formal::is_format); }
    pieces(format).is_some()
}

/// Whether `parse_time` does.
#[verus_spec(r =>
    ensures
        r == formal::is_read_format(format@),
)]
pub fn is_read_format(format: &str) -> bool {
    proof! { reveal(formal::is_read_format); }
    let Some(ps) = pieces(format) else {
        return false;
    };
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ps@.len(),
            formal::pieces(format@) == Some(ps@),
            forall|j: int| 0 <= j < i ==> formal::is_read(#[trigger] ps@[j]),
        decreases ps@.len() - i,
    ))]
    while i < ps.len() {
        if matches!(
            ps[i],
            Piece::PaddedDay
                | Piece::DayName { .. }
                | Piece::YearDay
                | Piece::FromMonday
                | Piece::FromSunday
                | Piece::SundayWeek
                | Piece::MondayWeek
        ) {
            proof! {
                reveal(formal::is_read_format);
                assert(!formal::is_read(ps@[i as int]));
                let all = formal::pieces(format@)->0;
                assert(all == ps@);
                assert(!formal::is_read(all[i as int]));
            }
            return false;
        }
        i += 1;
    }
    true
}

/// The name of a month.
#[verus_spec(r =>
    ensures
        r@ == formal::month_name(month as int, false),
        r@.len() >= 3,
)]
fn month_name(month: i64) -> &'static str {
    proof! {
        reveal_strlit("January");
        reveal_strlit("February");
        reveal_strlit("March");
        reveal_strlit("April");
        reveal_strlit("May");
        reveal_strlit("June");
        reveal_strlit("July");
        reveal_strlit("August");
        reveal_strlit("September");
        reveal_strlit("October");
        reveal_strlit("November");
        reveal_strlit("December");
    }
    match month {
        1 => "January",
        2 => "February",
        3 => "March",
        4 => "April",
        5 => "May",
        6 => "June",
        7 => "July",
        8 => "August",
        9 => "September",
        10 => "October",
        11 => "November",
        _ => "December",
    }
}

/// The name of a day of the week.
#[verus_spec(r =>
    ensures
        r@ == formal::day_name(weekday as int, false),
        r@.len() >= 3,
)]
fn day_name(weekday: i64) -> &'static str {
    proof! {
        reveal_strlit("Monday");
        reveal_strlit("Tuesday");
        reveal_strlit("Wednesday");
        reveal_strlit("Thursday");
        reveal_strlit("Friday");
        reveal_strlit("Saturday");
        reveal_strlit("Sunday");
    }
    match weekday {
        1 => "Monday",
        2 => "Tuesday",
        3 => "Wednesday",
        4 => "Thursday",
        5 => "Friday",
        6 => "Saturday",
        _ => "Sunday",
    }
}

/// Writes a name, or its first three letters.
#[verus_spec(
    requires
        name@.len() >= 3,
    ensures
        final(out)@ == old(out)@ + if short { name@.take(3) } else { name@ },
)]
fn put_name(out: &mut String, name: &str, short: bool) {
    if short {
        let letters = characters(name);
        out.push(letters[0]);
        out.push(letters[1]);
        out.push(letters[2]);
        proof! { assert(out@ =~= old(out)@ + name@.take(3)); }
    } else {
        out.push_str(name);
    }
}

/// Writes so many digits of a number.
#[verus_spec(
    requires
        0 <= n,
    ensures
        final(out)@ == old(out)@ + last_digits(n as int, many as nat),
)]
#[expect(clippy::cast_sign_loss, reason = "it is not below 0")]
fn put(out: &mut String, n: i64, many: u32) {
    last(out, n as u64, many);
}

/// Writes two digits, or one where the number has no more.
#[verus_spec(
    requires
        0 <= n,
    ensures
        final(out)@ == old(out)@ + formal::two(n as int, short),
)]
fn put_two(out: &mut String, n: i64, short: bool) {
    put(out, n, if short && n < 10 { 1 } else { 2 });
}

/// Writes the offset from UTC.
#[verus_spec(
    with
        Ghost(c): Ghost<opentide_semantics::text::Civil>,
    requires
        opentide_semantics::zone::within_a_day(ahead as int),
    ensures
        final(out)@ == old(out)@ + formal::written(Piece::Offset, c, ahead as int),
)]
fn put_offset(out: &mut String, ahead: i64) {
    let much = if ahead < 0 { -ahead } else { ahead };
    out.push(if ahead < 0 { '-' } else { '+' });
    put(out, much / 3600, 2);
    put(out, much / 60 % 60, 2);
    proof! { assert(out@ =~= old(out)@ + formal::written(Piece::Offset, c, ahead as int)); }
}

/// Writes the parts that count the days of a year or a week.
#[verus_spec(
    with
        Ghost(ahead): Ghost<i64>,
    requires
        small(*c),
        !formal::is_read(p),
        1 <= c.month <= 12,
        1 <= c.day <= 31,
    ensures
        final(out)@ == old(out)@ + formal::written(p, means(*c), ahead as int),
)]
#[expect(clippy::cast_possible_wrap, reason = "a week has seven days")]
fn put_day(out: &mut String, p: Piece, c: &Civil) {
    let day = number_of(c.year, c.month, c.day);
    let weekday = parted(day + 3, 7).1 as i64 + 1;
    let yearday = day - number_of(c.year, 1, 1) + 1;
    proof! { lemma_year_day(c.year as int, c.month as int, c.day as int); }
    match p {
        Piece::PaddedDay => {
            if c.day < 10 {
                out.push(' ');
                put(out, c.day, 1);
                proof! { assert(out@ =~= old(out)@ + formal::written(p, means(*c), ahead as int)); }
            } else {
                put(out, c.day, 2);
            }
        }
        Piece::DayName { short } => put_name(out, day_name(weekday), short),
        Piece::YearDay => put(out, yearday, 3),
        Piece::FromMonday => put(out, weekday, 1),
        Piece::FromSunday => put(out, weekday % 7, 1),
        Piece::SundayWeek => put(out, (yearday + 6 - weekday % 7) / 7, 2),
        _ => put(out, (yearday + 6 - (weekday - 1)) / 7, 2),
    }
}

/// Writes a part of a format.
#[verus_spec(
    requires
        small(*c),
        1 <= c.month <= 12,
        1 <= c.day <= 31,
        opentide_semantics::zone::within_a_day(ahead as int),
    ensures
        final(out)@ == old(out)@ + formal::written(p, means(*c), ahead as int),
)]
fn put_piece(out: &mut String, p: Piece, c: &Civil, ahead: i64) {
    let hour = c.second / 3600;
    match p {
        Piece::Plain(x) => {
            out.push(x);
            proof! { assert(out@ =~= old(out)@ + seq![x]); }
        }
        Piece::Year => put(out, c.year, 4),
        Piece::ShortYear => put(out, c.year, 2),
        Piece::Month { short } => put_two(out, c.month, short),
        Piece::Day { short } => put_two(out, c.day, short),
        Piece::Hour { short } => put_two(out, hour, short),
        Piece::Twelve { short } => put_two(out, (hour + 11) % 12 + 1, short),
        Piece::Minute => put(out, c.second / 60 % 60, 2),
        Piece::Second => put(out, c.second % 60, 2),
        Piece::Half => {
            out.push(if hour < 12 { 'A' } else { 'P' });
            out.push('M');
            proof! { assert(out@ =~= old(out)@ + formal::written(p, means(*c), ahead as int)); }
        }
        Piece::MonthName { short } => put_name(out, month_name(c.month), short),
        Piece::Milli => put(out, c.nano / 1_000_000, 3),
        Piece::Micro => put(out, c.nano / 1000, 6),
        Piece::Nano => put(out, c.nano, 9),
        Piece::Offset => {
            proof_with! { Ghost(means(*c)) }
            put_offset(out, ahead);
        }
        _ => {
            proof_with! { Ghost(ahead) }
            put_day(out, p, c);
        }
    }
}

/// A time in a format.
#[verus_spec(r =>
    requires
        exists|zone: Text| is_clock(zone, *clock),
    ensures
        forall|zone: Text| #[trigger] is_clock(zone, *clock) ==> r@ == formal::format_time(format@, zone, at as int),
)]
pub fn format_time(format: &str, clock: &Clocks, at: i64) -> String {
    proof! { reveal(formal::format_time); }
    let mut out = String::new();
    let Some(ps) = pieces(format) else {
        proof! { assert(out@ =~= seq![]); }
        return out;
    };
    let c = civil(at, clock);
    let ahead = ahead(clock, seconds(at).0);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ps@.len(),
            small(c),
            1 <= c.month <= 12,
            1 <= c.day <= 31,
            opentide_semantics::zone::within_a_day(ahead as int),
            out@ == formal::all_written(ps@, i as nat, means(c), ahead as int),
        decreases ps@.len() - i,
    ))]
    while i < ps.len() {
        put_piece(&mut out, ps[i], &c, ahead);
        i += 1;
    }
    proof! { broadcast use lemma_clock; }
    out
}

/// What a text says of a time, as far as it was read.
#[derive(Clone, Copy)]
#[verus_verify]
struct Said {
    /// `%Y`.
    year: Option<i64>,
    /// `%y`.
    short_year: Option<i64>,
    /// The month.
    month: Option<i64>,
    /// The day.
    day: Option<i64>,
    /// `%H`.
    hour: Option<i64>,
    /// `%I`.
    twelve: Option<i64>,
    /// `%p`: 0 or 1.
    half: Option<i64>,
    /// The minute.
    minute: Option<i64>,
    /// The second.
    second: Option<i64>,
    /// `%3f`.
    milli: Option<i64>,
    /// `%6f`.
    micro: Option<i64>,
    /// `%9f`.
    nano: Option<i64>,
    /// `%z`, in seconds.
    offset: Option<i64>,
}

verus! {

/// A number that may be missing, to the definition.
spec fn whole(n: Option<i64>) -> Option<int> {
    match n {
        Some(n) => Some(n as int),
        None => None,
    }
}

/// What it is to the definition.
spec fn said_means(f: Said) -> formal::Said {
    formal::Said {
        year: whole(f.year),
        short_year: whole(f.short_year),
        month: whole(f.month),
        day: whole(f.day),
        hour: whole(f.hour),
        twelve: whole(f.twelve),
        half: whole(f.half),
        minute: whole(f.minute),
        second: whole(f.second),
        milli: whole(f.milli),
        micro: whole(f.micro),
        nano: whole(f.nano),
        offset: whole(f.offset),
    }
}

/// Whether a number that may be missing is below another and not negative.
spec fn below(n: Option<i64>, most: int) -> bool {
    n matches Some(n) ==> 0 <= n < most
}

/// How large what was read is.
spec fn small_said(f: Said) -> bool {
    &&& below(f.year, 10_000)
    &&& below(f.short_year, 100)
    &&& below(f.month, 100)
    &&& below(f.day, 100)
    &&& below(f.hour, 100)
    &&& below(f.twelve, 100)
    &&& below(f.half, 2)
    &&& below(f.minute, 100)
    &&& below(f.second, 100)
    &&& below(f.milli, 1000)
    &&& below(f.micro, 1_000_000)
    &&& below(f.nano, 1_000_000_000)
    &&& f.offset matches Some(n) ==> -86400 < n < 86400
}

/// How large the number is that a part reads.
spec fn is_small(p: Piece, n: int) -> bool {
    match p {
        Piece::Year => 0 <= n < 10_000,
        Piece::Half => 0 <= n < 2,
        Piece::Milli => 0 <= n < 1000,
        Piece::Micro => 0 <= n < 1_000_000,
        Piece::Nano => 0 <= n < 1_000_000_000,
        Piece::Offset => -86400 < n < 86400,
        _ => 0 <= n < 100,
    }
}

/// Ten to a power.
spec fn ten(n: nat) -> int
    decreases n,
{
    if n == 0 {
        1
    } else {
        10 * ten((n - 1) as nat)
    }
}

/// The day of the year is from 1 to 366.
proof fn lemma_year_day(year: int, month: int, day: int)
    requires
        1000 <= year <= 3000,
        1 <= month <= 12,
        1 <= day <= 31,
    ensures
        1 <= day_number(year, month, day) - day_number(year, 1, 1) + 1 <= 400,
{
}

} // verus!
/// A number of `least` to `most` digits, and where it ends.
#[verus_spec(r =>
    requires
        at <= s@.len() <= usize::MAX,
        1 <= least <= most <= 9,
    ensures
        match r {
            Some((n, to)) => formal::number_here(s@, at as int, least as nat, most as nat) == Some(
                (n as int, to as int),
            ) && 0 <= n < ten(most as nat) && at < to <= s@.len(),
            None => formal::number_here(s@, at as int, least as nat, most as nat) is None,
        },
)]
fn number_here(s: &[char], at: usize, least: usize, most: usize) -> Option<(i64, usize)> {
    let mut to = at;
    let mut n: i64 = 0;
    proof! {
        reveal_with_fuel(ten, 10);
        assert(s@.subrange(at as int, at as int) =~= Seq::<char>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= to <= s@.len() <= usize::MAX,
            to - at <= most <= 9,
            0 <= n < ten((to - at) as nat) <= 1_000_000_000,
            ten((to - at) as nat) <= ten(most as nat) <= 1_000_000_000,
            n == digits_value(s@.subrange(at as int, to as int)),
            formal::digits_end(s@, at as int, most as nat) == formal::digits_end(
                s@,
                to as int,
                (most - (to - at)) as nat,
            ),
        ensures
            to == formal::digits_end(s@, at as int, most as nat),
        decreases most - (to - at),
    ))]
    while to - at < most && to < s.len() && '0' <= s[to] && s[to] <= '9' {
        proof! {
            reveal_with_fuel(ten, 10);
            let longer = s@.subrange(at as int, to + 1);
            assert(longer.drop_last() =~= s@.subrange(at as int, to as int));
            assert(longer.last() == s@[to as int]);
        }
        n = 10 * n + (i64::from(s[to] as u32) - 48);
        to += 1;
    }
    if to - at < least { None } else { Some((n, to)) }
}

/// Whether a name stands here.
#[verus_spec(r =>
    requires
        at <= s@.len() <= usize::MAX,
        name@.len() >= 3,
    ensures
        match r {
            Some(to) => formal::stands(s@, at as int, if short { name@.take(3) } else { name@ }) && to == at
                + (if short { 3 } else { name@.len() as int }) && to <= s@.len(),
            None => !formal::stands(s@, at as int, if short { name@.take(3) } else { name@ }),
        },
)]
fn name_here(s: &[char], at: usize, name: &str, short: bool) -> Option<usize> {
    let letters = characters(name);
    let many = if short { 3 } else { letters.len() };
    proof_decl! { let ghost what = if short { name@.take(3) } else { name@ }; }
    if s.len() - at < many {
        return None;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= many == what.len() <= letters@.len(),
            at + many <= s@.len() <= usize::MAX,
            letters@ == name@,
            name@.len() >= 3,
            what == if short { name@.take(3) } else { name@ },
            forall|j: int| 0 <= j < i ==> s@[at + j] == #[trigger] what[j],
        decreases many - i,
    ))]
    while i < many {
        proof! { assert(what[i as int] == letters@[i as int]); }
        if s[at + i] != letters[i] {
            proof! {
                assert(s@.subrange(at as int, at + what.len())[i as int] != what[i as int]);
            }
            return None;
        }
        i += 1;
    }
    proof! { assert(s@.subrange(at as int, at + what.len()) =~= what); }
    Some(at + many)
}

/// The month whose name stands here, and where it ends.
#[verus_spec(r =>
    requires
        at <= s@.len() <= usize::MAX,
    ensures
        match r {
            Some((n, to)) => formal::month_here(s@, at as int, short, 1) == Some((n as int, to as int))
                && 1 <= n <= 12 && at < to <= s@.len(),
            None => formal::month_here(s@, at as int, short, 1) is None,
        },
)]
fn month_here(s: &[char], at: usize, short: bool) -> Option<(i64, usize)> {
    let mut month: i64 = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= month <= 13,
            at <= s@.len() <= usize::MAX,
            formal::month_here(s@, at as int, short, 1) == formal::month_here(s@, at as int, short, month as int),
        decreases 13 - month,
    ))]
    while month <= 12 {
        if let Some(to) = name_here(s, at, month_name(month), short) {
            return Some((month, to));
        }
        month += 1;
    }
    None
}

/// `+hhmm` or `-hhmm` in seconds, and where it ends.
#[verus_spec(r =>
    requires
        at <= s@.len() <= usize::MAX,
    ensures
        match r {
            Some((n, to)) => formal::offset_here(s@, at as int) == Some((n as int, to as int)) && -86400 < n
                < 86400 && at < to <= s@.len(),
            None => formal::offset_here(s@, at as int) is None,
        },
)]
fn offset_here(s: &[char], at: usize) -> Option<(i64, usize)> {
    if at >= s.len() || (s[at] != '+' && s[at] != '-') {
        return None;
    }
    let (hours, to) = number_here(s, at + 1, 2, 2)?;
    let (minutes, to) = number_here(s, to, 2, 2)?;
    if hours >= 24 || minutes >= 60 {
        return None;
    }
    let much = 3600 * hours + 60 * minutes;
    Some((if s[at] == '-' { -much } else { much }, to))
}

/// The number a part of a format reads here, and where it ends.
#[verus_spec(r =>
    requires
        at <= s@.len() <= usize::MAX,
    ensures
        match r {
            Some((n, to)) => formal::value_here(p, s@, at as int) == Some((n as int, to as int)) && is_small(
                p,
                n as int,
            ) && at < to <= s@.len(),
            None => formal::value_here(p, s@, at as int) is None,
        },
)]
fn value_here(p: Piece, s: &[char], at: usize) -> Option<(i64, usize)> {
    proof! { reveal_with_fuel(ten, 10); }
    match p {
        Piece::Plain(c) => {
            if at < s.len() && s[at] == c {
                Some((0, at + 1))
            } else {
                None
            }
        }
        Piece::Year => number_here(s, at, 4, 4),
        Piece::ShortYear | Piece::Minute | Piece::Second => number_here(s, at, 2, 2),
        Piece::Month { short }
        | Piece::Day { short }
        | Piece::Hour { short }
        | Piece::Twelve { short } => number_here(s, at, if short { 1 } else { 2 }, 2),
        Piece::Half => {
            if s.len() - at < 2 || s[at + 1] != 'M' {
                None
            } else if s[at] == 'A' {
                Some((0, at + 2))
            } else if s[at] == 'P' {
                Some((1, at + 2))
            } else {
                None
            }
        }
        Piece::MonthName { short } => month_here(s, at, short),
        Piece::Milli => number_here(s, at, 3, 3),
        Piece::Micro => number_here(s, at, 6, 6),
        Piece::Nano => number_here(s, at, 9, 9),
        Piece::Offset => offset_here(s, at),
        _ => None,
    }
}

/// What was said with one thing more.
#[verus_spec(r =>
    ensures
        match r {
            Some(r) => r == Some(n) && formal::also(whole(before), n as int) == Some(whole(r)),
            None => formal::also(whole(before), n as int) is None,
        },
)]
#[expect(
    clippy::option_option,
    reason = "the outer one says that two values disagree"
)]
fn also(before: Option<i64>, n: i64) -> Option<Option<i64>> {
    match before {
        Some(m) if m != n => None,
        _ => Some(Some(n)),
    }
}

/// What a text says with what one part more has read.
#[verus_spec(r =>
    requires
        small_said(f),
        is_small(p, n as int),
    ensures
        match r {
            Some(r) => formal::say(said_means(f), p, n as int) == Some(said_means(r)) && small_said(r),
            None => formal::say(said_means(f), p, n as int) is None,
        },
)]
fn say(mut f: Said, p: Piece, n: i64) -> Option<Said> {
    match p {
        Piece::Year => f.year = also(f.year, n)?,
        Piece::ShortYear => f.short_year = also(f.short_year, n)?,
        Piece::Month { .. } | Piece::MonthName { .. } => f.month = also(f.month, n)?,
        Piece::Day { .. } => f.day = also(f.day, n)?,
        Piece::Hour { .. } => f.hour = also(f.hour, n)?,
        Piece::Twelve { .. } => f.twelve = also(f.twelve, n)?,
        Piece::Half => f.half = also(f.half, n)?,
        Piece::Minute => f.minute = also(f.minute, n)?,
        Piece::Second => f.second = also(f.second, n)?,
        Piece::Milli => f.milli = also(f.milli, n)?,
        Piece::Micro => f.micro = also(f.micro, n)?,
        Piece::Nano => f.nano = also(f.nano, n)?,
        Piece::Offset => f.offset = also(f.offset, n)?,
        _ => {}
    }
    Some(f)
}

/// What a text says, read by the parts of a format.
#[verus_spec(r =>
    ensures
        match r {
            Some(r) => formal::said(ps@, 0, s@, 0, formal::unsaid()) == Some(said_means(r)) && small_said(r),
            None => formal::said(ps@, 0, s@, 0, formal::unsaid()) is None,
        },
)]
fn said(ps: &[Piece], s: &[char]) -> Option<Said> {
    let mut f = Said {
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
    };
    let mut i: usize = 0;
    let mut at: usize = 0;
    let size = s.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ps@.len(),
            at <= size == s@.len(),
            small_said(f),
            formal::said(ps@, 0, s@, 0, formal::unsaid()) == formal::said(
                ps@,
                i as int,
                s@,
                at as int,
                said_means(f),
            ),
        decreases ps@.len() - i,
    ))]
    while i < ps.len() {
        proof! { reveal_with_fuel(formal::said, 1); }
        let (n, to) = value_here(ps[i], s, at)?;
        f = say(f, ps[i], n)?;
        at = to;
        i += 1;
    }
    proof! { reveal_with_fuel(formal::said, 1); }
    if at == size { Some(f) } else { None }
}

/// The value, or what stands for one that is not there.
#[verus_spec(r =>
    ensures
        r == formal::or(whole(n), other as int),
)]
fn or(n: Option<i64>, other: i64) -> i64 {
    match n {
        Some(n) => n,
        None => other,
    }
}

/// The year that `%y` writes.
#[verus_spec(r =>
    requires
        0 <= short < 100,
    ensures
        r == if short > 68 { 1900 + short } else { 2000 + short },
)]
fn century(short: i64) -> i64 {
    if short > 68 {
        1900 + short
    } else {
        2000 + short
    }
}

/// The year.
#[verus_spec(r =>
    requires
        small_said(*f),
    ensures
        r == formal::year_of(said_means(*f)),
        0 <= r < 10_000,
)]
fn year_of(f: &Said) -> i64 {
    match (f.year, f.short_year) {
        (Some(year), _) => year,
        (None, Some(short)) => century(short),
        _ => 1970,
    }
}

/// The hour.
#[verus_spec(r =>
    requires
        small_said(*f),
    ensures
        r == formal::hour_of(said_means(*f)),
        0 <= r < 100,
)]
fn hour_of(f: &Said) -> i64 {
    match f.hour {
        Some(hour) => hour,
        None => or(f.twelve, 12) % 12 + 12 * or(f.half, 0),
    }
}

/// The nanosecond.
#[verus_spec(r =>
    requires
        small_said(*f),
    ensures
        r == formal::nano_of(said_means(*f)),
        0 <= r < 1_000_000_000,
)]
fn nano_of(f: &Said) -> i64 {
    match (f.nano, f.micro, f.milli) {
        (Some(nano), _, _) => nano,
        (None, Some(micro), _) => micro * 1000,
        (None, None, Some(milli)) => milli * 1_000_000,
        _ => 0,
    }
}

/// Whether a number that may be missing is this one.
#[verus_spec(r =>
    ensures
        r == (whole(said) matches Some(m) ==> m == n),
)]
fn agrees(said: Option<i64>, n: i64) -> bool {
    match said {
        Some(m) => m == n,
        None => true,
    }
}

/// Whether there is such a time.
#[verus_spec(r =>
    requires
        small_said(*f),
    ensures
        r == formal::is_time(said_means(*f)),
)]
#[expect(
    clippy::cast_sign_loss,
    clippy::cast_possible_wrap,
    reason = "each is small and not below 0"
)]
fn is_time(f: &Said) -> bool {
    let (year, month, day) = (year_of(f), or(f.month, 1), or(f.day, 1));
    let (hour, nano) = (hour_of(f), nano_of(f));
    let of_century = match f.short_year {
        Some(short) => year == century(short),
        None => true,
    };
    1 <= month
        && month <= 12
        && 1 <= day
        && day <= days_in(year as u64, month as u64) as i64
        && hour < 24
        && or(f.minute, 0) < 60
        && or(f.second, 0) < 60
        && of_century
        && agrees(f.twelve, (hour + 11) % 12 + 1)
        && agrees(f.half, hour / 12)
        && agrees(f.micro, nano / 1000)
        && agrees(f.milli, nano / 1_000_000)
}

/// The time that was said; `None` when it does not fit.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        exists|zone: Text| is_clock(zone, *clock),
        small_said(*f),
        formal::is_time(said_means(*f)),
    ensures
        forall|zone: Text| #[trigger] is_clock(zone, *clock) ==> match r {
            Some(at) => formal::time_said(said_means(*f), zone) == at,
            None => !fits(formal::time_said(said_means(*f), zone)),
        },
)]
fn time_said(f: &Said, clock: &Clocks) -> Option<i64> {
    let (year, month, day) = (year_of(f), or(f.month, 1), or(f.day, 1));
    let of_day = hour_of(f) * 3600 + or(f.minute, 0) * 60 + or(f.second, 0);
    let nano = nano_of(f);
    proof_decl! {
        let ghost wall = day_number(year as int, month as int, day as int) * 86400 + of_day;
    }
    proof! {
        lemma_month_days(year as int, month as int);
        lemma_far(year as int, month as int, day as int);
        assert(0 <= of_day < 86400);
        assert forall|zone: Text| #[trigger] is_clock(zone, *clock) implies wall - 86400
            < opentide_semantics::zone::shown_at(zone, wall) < wall + 86400 by {
            lemma_bounded(zone, *clock, wall);
        }
    }
    // No time in 64 bits is in another year.
    if year < 1670 || year > 2280 {
        return None;
    }
    let wall = number_of(year, month, day) * 86400 + of_day;
    let at = match f.offset {
        Some(ahead) => wall - ahead,
        None => shown_at(clock, wall),
    };
    let nanos = i128::from(at) * 1_000_000_000 + i128::from(nano);
    i64::try_from(nanos).ok()
}

/// The time a text in a format writes; `None` also when it does not fit.
#[verus_spec(r =>
    requires
        exists|zone: Text| is_clock(zone, *clock),
    ensures
        forall|zone: Text| #[trigger] is_clock(zone, *clock) ==> match r {
            Some(at) => formal::parse_time(format@, zone, s@) == Some(at as int),
            None => formal::parse_time(format@, zone, s@) matches Some(at) ==> !fits(at),
        },
)]
pub fn parse_time(format: &str, clock: &Clocks, s: &str) -> Option<i64> {
    proof! { reveal(formal::parse_time); }
    let ps = pieces(format)?;
    let letters = characters(s);
    let f = said(ps.as_slice(), letters.as_slice())?;
    if is_time(&f) {
        time_said(&f, clock)
    } else {
        None
    }
}

verus! {

/// A time whose year is far away does not fit 64 bits of nanoseconds.
proof fn lemma_far(year: int, month: int, day: int)
    requires
        0 <= year < 10_000,
        1 <= month <= 12,
        1 <= day <= 31,
    ensures
        year < 1670 ==> day_number(year, month, day) * 86400 < -9_400_000_000,
        year > 2280 ==> day_number(year, month, day) * 86400 > 9_800_000_000,
        1670 <= year <= 2280 ==> -9_500_000_000 < day_number(year, month, day) * 86400
            < 9_830_000_000,
{
}

/// No month has more than 31 days.
proof fn lemma_month_days(year: int, month: int)
    ensures
        month_days(year, month) <= 31,
{
}

} // verus!
