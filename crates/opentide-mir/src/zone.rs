//! Time zones (specs/mir.md, "Time zones"): the reader of the files that the
//! IANA database publishes, equal to `opentide_semantics::zone`, and the clock
//! of a zone. The files are in `opentide-zones`.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fixed_offset, second};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::zone as formal;

use crate::as_text::{date_of, parted};
use crate::dates::{fixed_zone, number_of};

/// A day of the year in a rule.
#[derive(Clone, Copy, Debug)]
#[verus_verify]
struct Day {
    /// The month, from 1.
    month: i64,
    /// The week, from 1; 5 is the last one.
    week: i64,
    /// The day of the week; 0 is Sunday.
    weekday: i64,
    /// The second of the day.
    second: i64,
}

/// The rule after the last change.
#[derive(Clone, Copy, Debug)]
#[verus_verify]
struct Rule {
    /// How far standard time is ahead of UTC.
    standard: i64,
    /// How far summer time is, when it starts and when it ends.
    summer: Option<(i64, Day, Day)>,
}

/// A zone's file that was found readable, and where its parts are.
#[derive(Clone, Copy, Debug)]
#[verus_verify]
pub struct ZoneFile {
    /// All of it.
    bytes: &'static [u8],
    /// Where the second block of data starts.
    data: usize,
    /// How many changes it lists.
    changes: usize,
    /// The rule in its footer.
    rule: Rule,
}

/// The clocks of a zone.
#[derive(Clone, Copy, Debug)]
#[verus_verify]
pub enum Clocks {
    /// So many seconds ahead of UTC at every time.
    Fixed(i64),
    /// As the zone's file says.
    Named(ZoneFile),
}

verus! {

/// What a day is to the definition.
spec fn day_means(of: Day) -> formal::Day {
    formal::Day {
        month: of.month as int,
        week: of.week as int,
        weekday: of.weekday as int,
        second: of.second as int,
    }
}

/// What a rule is.
spec fn rule_means(of: Rule) -> formal::Rule {
    formal::Rule {
        standard: of.standard as int,
        summer: match of.summer {
            Some((ahead, start, end)) => Some((ahead as int, day_means(start), day_means(end))),
            None => None,
        },
    }
}

/// How large the parts of a day are.
spec fn small_day(of: Day) -> bool {
    &&& 1 <= of.month <= 12
    &&& 1 <= of.week <= 5
    &&& 0 <= of.weekday <= 6
    &&& -4_000_000 < of.second < 4_000_000
}

/// How large those of a rule are.
spec fn small_rule(of: Rule) -> bool {
    &&& formal::within_a_day(of.standard as int)
    &&& of.summer matches Some((ahead, start, end)) ==> formal::within_a_day(ahead as int)
        && small_day(start) && small_day(end)
}

/// Whether the parts of a file are where it has them.
pub closed spec fn is_opened(of: ZoneFile) -> bool {
    let f = of.bytes@;
    &&& formal::is_readable(f)
    &&& of.data == formal::data(f)
    &&& of.changes == formal::changes(f)
    &&& formal::rule_of(f, formal::footer_at(f)) == Some(rule_means(of.rule))
    &&& small_rule(of.rule)
}

/// Whether these are the clocks of a zone.
pub open spec fn is_clock(zone: Text, clock: Clocks) -> bool {
    match clock {
        Clocks::Fixed(ahead) => crate::dates::is_ahead(zone, ahead) && formal::within_a_day(
            ahead as int,
        ),
        Clocks::Named(of) => zone != "UTC"@ && fixed_offset(zone) is None && formal::zone_file(zone)
            == Some(file_bytes(of)) && is_opened(of),
    }
}

/// The bytes of a file.
pub closed spec fn file_bytes(of: ZoneFile) -> Seq<u8> {
    of.bytes@
}

/// Whether a zone's file is known and can be read.
pub open spec fn is_known(zone: Text) -> bool {
    ||| zone == "UTC"@
    ||| fixed_offset(zone) is Some
    ||| formal::zone_file(zone) matches Some(f) && formal::is_readable(f)
}

/// What the clocks say, to the definition.
pub closed spec fn clock_ahead(clock: Clocks, at: int) -> int {
    match clock {
        Clocks::Fixed(ahead) => ahead as int,
        Clocks::Named(of) => formal::ahead_of(of.bytes@, at),
    }
}

/// The clocks of a zone say what the zone's do.
pub(crate) broadcast proof fn lemma_clock(zone: Text, clock: Clocks, at: int)
    requires
        #[trigger] is_clock(zone, clock),
    ensures
        #[trigger] formal::ahead(zone, at) == clock_ahead(clock, at),
{
}

/// What is left of the changes is no more than there are.
proof fn lemma_passed(f: Seq<u8>, at: int, n: nat)
    ensures
        formal::passed(f, at, n) <= n,
    decreases n,
{
    if n > 0 && formal::change_at(f, n - 1) > at {
        lemma_passed(f, at, (n - 1) as nat);
    }
}

/// No clock is a day or more from UTC, at any time.
proof fn lemma_within(clock: Clocks, at: int)
    requires
        exists|zone: Text| is_clock(zone, clock),
    ensures
        formal::within_a_day(clock_ahead(clock, at)),
{
    if let Clocks::Named(of) = clock {
        reveal(formal::is_readable);
        reveal(formal::ahead_of);
        let f = of.bytes@;
        let n = formal::passed(f, at, formal::changes(f) as nat);
        lemma_passed(f, at, formal::changes(f) as nat);
        assert(formal::within_a_day(formal::ahead_in(f, 0)));
        if 0 < n < formal::changes(f) {
            let kind = formal::kind_from(f, n - 1);
            assert(kind < formal::kinds(f));
            assert(formal::within_a_day(formal::ahead_in(f, kind)));
        }
    }
}

/// So a clock shows a date and time within a day of when UTC does.
pub(crate) proof fn lemma_bounded(zone: Text, clock: Clocks, wall: int)
    requires
        is_clock(zone, clock),
    ensures
        wall - 86400 < formal::shown_at(zone, wall) < wall + 86400,
{
    reveal(formal::shown_at);
    lemma_clock(zone, clock, wall - 86400);
    lemma_clock(zone, clock, wall + 86400);
    lemma_within(clock, wall - 86400);
    lemma_within(clock, wall + 86400);
}

} // verus!
/// Whether an octet is here.
#[verus_spec(r =>
    ensures
        r == formal::is_at(f@, at as int, c as char),
        r ==> at < f@.len() <= usize::MAX,
)]
fn is_at(f: &[u8], at: usize, c: u8) -> bool {
    at < f.len() && f[at] == c
}

/// A number of 32 bits.
#[verus_spec(r =>
    requires
        at + 4 <= f@.len() <= usize::MAX,
    ensures
        r == formal::four(f@, at as int),
        r < 0x1_0000_0000,
)]
fn four(f: &[u8], at: usize) -> u64 {
    0x100_0000 * u64::from(f[at])
        + 0x1_0000 * u64::from(f[at + 1])
        + 0x100 * u64::from(f[at + 2])
        + u64::from(f[at + 3])
}

/// The same with a sign.
#[verus_spec(r =>
    requires
        at + 4 <= f@.len() <= usize::MAX,
    ensures
        r == formal::four_signed(f@, at as int),
        -0x8000_0000 <= r < 0x8000_0000,
)]
#[expect(clippy::cast_possible_wrap, reason = "it has 32 bits")]
fn four_signed(f: &[u8], at: usize) -> i64 {
    let n = four(f, at) as i64;
    if n < 0x8000_0000 {
        n
    } else {
        n - 0x1_0000_0000
    }
}

/// A number of 64 bits with a sign.
#[verus_spec(r =>
    requires
        at + 8 <= f@.len() <= usize::MAX,
    ensures
        r == formal::eight_signed(f@, at as int),
)]
#[expect(clippy::cast_possible_wrap, reason = "it has 32 bits")]
fn eight_signed(f: &[u8], at: usize) -> i64 {
    let high = four_signed(f, at);
    0x1_0000_0000 * high + four(f, at + 4) as i64
}

/// Whether a header starts here.
#[verus_spec(r =>
    ensures
        r == formal::has_header(f@, at as int),
)]
fn has_header(f: &[u8], at: usize) -> bool {
    at < f.len()
        && f.len() - at >= 44
        && f[at] == b'T'
        && f[at + 1] == b'Z'
        && f[at + 2] == b'i'
        && f[at + 3] == b'f'
        && f[at + 4] >= b'2'
}

/// How long the block of data after a header is.
#[verus_spec(r =>
    requires
        at + 44 <= f@.len() <= usize::MAX,
        wide == 4 || wide == 8,
    ensures
        r == formal::data_length(f@, at as int, wide as int),
        r < 0x100_0000_0000,
)]
fn data_length(f: &[u8], at: usize, wide: u64) -> u64 {
    let universal = four(f, at + 20);
    let standard = four(f, at + 24);
    let leap = four(f, at + 28);
    let times = four(f, at + 32);
    let types = four(f, at + 36);
    let chars = four(f, at + 40);
    if wide == 4 {
        times * 4 + times + types * 6 + chars + leap * 8 + standard + universal
    } else {
        times * 8 + times + types * 6 + chars + leap * 12 + standard + universal
    }
}

/// A number of one to three digits, and where it ends.
#[verus_spec(r =>
    ensures
        match r {
            Some((n, to)) => formal::number(f@, at as int) == Some((n as int, to as int)) && 0 <= n < 1000
                && at < to <= f@.len() <= usize::MAX,
            None => formal::number(f@, at as int) is None,
        },
)]
fn number(f: &[u8], at: usize) -> Option<(i64, usize)> {
    let size = f.len();
    let mut to = at;
    let mut n: i64 = 0;
    let mut most: usize = 3;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            size == f@.len(),
            most <= 3,
            to == at + (3 - most),
            most < 3 ==> to <= f@.len(),
            0 <= n,
            most == 3 ==> n < 1,
            most == 2 ==> n < 10,
            most == 1 ==> n < 100,
            most == 0 ==> n < 1000,
            n == formal::digits_value(f@, at as int, to as int),
            formal::digits_end(f@, at as int, 3) == formal::digits_end(f@, to as int, most as nat),
        ensures
            to == formal::digits_end(f@, at as int, 3),
        decreases most,
    ))]
    while most > 0 && to < size && f[to] >= b'0' && f[to] <= b'9' {
        n = 10 * n + i64::from(f[to] - b'0');
        to += 1;
        most -= 1;
    }
    if to == at { None } else { Some((n, to)) }
}

/// A number after a `:`, or 0.
#[verus_spec(r =>
    requires
        at <= f@.len() <= usize::MAX,
    ensures
        match r {
            Some((n, to)) => formal::after_colon(f@, at as int) == Some((n as int, to as int)) && 0 <= n < 1000
                && at <= to <= f@.len() <= usize::MAX,
            None => formal::after_colon(f@, at as int) is None,
        },
)]
fn after_colon(f: &[u8], at: usize) -> Option<(i64, usize)> {
    if is_at(f, at, b':') {
        number(f, at + 1)
    } else {
        Some((0, at))
    }
}

/// `[+-]hh[:mm[:ss]]` in seconds, and where it ends.
#[verus_spec(r =>
    ensures
        match r {
            Some((n, to)) => formal::time_of(f@, at as int) == Some((n as int, to as int))
                && -3_700_000 < n < 3_700_000 && at < to <= f@.len() <= usize::MAX,
            None => formal::time_of(f@, at as int) is None,
        },
)]
fn time_of(f: &[u8], at: usize) -> Option<(i64, usize)> {
    let minus = is_at(f, at, b'-');
    let from = if minus || is_at(f, at, b'+') {
        at + 1
    } else {
        at
    };
    let (hours, to) = number(f, from)?;
    let (minutes, to) = after_colon(f, to)?;
    let (seconds, to) = after_colon(f, to)?;
    let much = 3600 * hours + 60 * minutes + seconds;
    Some((if minus { -much } else { much }, to))
}

/// Where a name ends.
#[verus_spec(r =>
    ensures
        match r {
            Some(to) => formal::name_end(f@, at as int) == Some(to as int) && at < to <= f@.len() <= usize::MAX,
            None => formal::name_end(f@, at as int) is None,
        },
)]
fn name_end(f: &[u8], at: usize) -> Option<usize> {
    let size = f.len();
    let mut to = at;
    if is_at(f, at, b'<') {
        to += 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                at < to <= size == f@.len(),
                formal::bracket_end(f@, at + 1) == formal::bracket_end(f@, to as int),
            ensures
                to == formal::bracket_end(f@, at + 1),
            decreases f@.len() - to,
        ))]
        while to < size && f[to] != b'>' {
            to += 1;
        }
        return if to < size { Some(to + 1) } else { None };
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            size == f@.len(),
            at <= to,
            to > at ==> to <= f@.len(),
            formal::letters_end(f@, at as int) == formal::letters_end(f@, to as int),
        ensures
            to == formal::letters_end(f@, at as int),
        decreases f@.len() - to,
    ))]
    while to < size && ((f[to] >= b'A' && f[to] <= b'Z') || (f[to] >= b'a' && f[to] <= b'z')) {
        to += 1;
    }
    if to == at { None } else { Some(to) }
}

/// `,Mm.w.d[/time]`, and where it ends.
#[verus_spec(r =>
    ensures
        match r {
            Some((day, to)) => formal::day_of(f@, at as int) == Some((day_means(day), to as int))
                && small_day(day) && at < to <= f@.len() <= usize::MAX,
            None => formal::day_of(f@, at as int) is None,
        },
)]
fn day_of(f: &[u8], at: usize) -> Option<(Day, usize)> {
    if !is_at(f, at, b',') || !is_at(f, at + 1, b'M') {
        return None;
    }
    let (month, to) = number(f, at + 2)?;
    if !is_at(f, to, b'.') {
        return None;
    }
    let (week, to) = number(f, to + 1)?;
    if !is_at(f, to, b'.') {
        return None;
    }
    let (weekday, to) = number(f, to + 1)?;
    if !(1 <= month && month <= 12 && 1 <= week && week <= 5 && weekday <= 6) {
        return None;
    }
    let (second, to) = if is_at(f, to, b'/') {
        time_of(f, to + 1)?
    } else {
        (7200, to)
    };
    Some((
        Day {
            month,
            week,
            weekday,
            second,
        },
        to,
    ))
}

/// The rule in the footer.
#[verus_spec(r =>
    ensures
        match r {
            Some(r) => formal::rule_of(f@, at as int) == Some(rule_means(r)) && (r.summer matches Some(
                (_, start, end),
            ) ==> small_day(start) && small_day(end)),
            None => formal::rule_of(f@, at as int) is None,
        },
)]
fn rule_of(f: &[u8], at: usize) -> Option<Rule> {
    if !is_at(f, at, b'\n') {
        return None;
    }
    let to = name_end(f, at + 1)?;
    let (behind, to) = time_of(f, to)?;
    if is_at(f, to, b'\n') {
        return Some(Rule {
            standard: -behind,
            summer: None,
        });
    }
    let to = name_end(f, to)?;
    let (summer, to) = if is_at(f, to, b',') {
        (behind - 3600, to)
    } else {
        time_of(f, to)?
    };
    let (start, to) = day_of(f, to)?;
    let (end, to) = day_of(f, to)?;
    if !is_at(f, to, b'\n') {
        return None;
    }
    Some(Rule {
        standard: -behind,
        summer: Some((-summer, start, end)),
    })
}

/// Whether so many seconds are less than a day either way.
#[verus_spec(r =>
    ensures
        r == formal::within_a_day(ahead as int),
)]
fn within_a_day(ahead: i64) -> bool {
    -86400 < ahead && ahead < 86400
}

/// A zone's file with its parts found; `None` when it can't be read.
#[verus_spec(r =>
    ensures
        match r {
            Some(r) => is_opened(r) && file_bytes(r) == f@,
            None => !formal::is_readable(f@),
        },
)]
#[expect(
    clippy::cast_possible_truncation,
    reason = "it is no more than the length"
)]
fn opened(f: &'static [u8]) -> Option<ZoneFile> {
    proof! { reveal(formal::is_readable); }
    if !has_header(f, 0) {
        return None;
    }
    let size = f.len() as u64;
    let second = 44 + data_length(f, 0, 4);
    if second >= size || !has_header(f, second as usize) {
        return None;
    }
    let second = second as usize;
    let data = second + 44;
    let footer = data as u64 + data_length(f, second, 8);
    if footer > size {
        return None;
    }
    let changes = four(f, second + 32) as usize;
    let kinds = four(f, second + 36) as usize;
    if kinds == 0 {
        return None;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= changes == formal::changes(f@),
            data == formal::data(f@),
            kinds == formal::kinds(f@),
            data + 9 * changes <= f@.len() <= usize::MAX,
            forall|j: int| 0 <= j < i ==> #[trigger] formal::kind_from(f@, j) < kinds,
        decreases changes - i,
    ))]
    while i < changes {
        proof! {
            reveal(formal::is_readable);
            assert(f[(data + 8 * changes + i) as int] == formal::kind_from(f@, i as int));
        }
        if usize::from(f[data + 8 * changes + i]) >= kinds {
            return None;
        }
        i += 1;
    }
    i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= kinds == formal::kinds(f@),
            changes == formal::changes(f@),
            data == formal::data(f@),
            data + 9 * changes + 6 * kinds <= f@.len() <= usize::MAX,
            forall|j: int| 0 <= j < i ==> formal::within_a_day(#[trigger] formal::ahead_in(f@, j)),
        decreases kinds - i,
    ))]
    while i < kinds {
        if !within_a_day(four_signed(f, data + 9 * changes + 6 * i)) {
            proof! {
                reveal(formal::is_readable);
                assert(!formal::within_a_day(formal::ahead_in(f@, i as int)));
            }
            return None;
        }
        i += 1;
    }
    let rule = rule_of(f, footer as usize)?;
    if !within_a_day(rule.standard) {
        return None;
    }
    if let Some((ahead, _, _)) = rule.summer {
        if !within_a_day(ahead) {
            return None;
        }
    }
    Some(ZoneFile {
        bytes: f,
        data,
        changes,
        rule,
    })
}

/// The day of the epoch on which a rule's day falls in a year.
#[verus_spec(r =>
    requires
        1000 <= year < 3000,
        small_day(day),
    ensures
        r == formal::day_in(year as int, day_means(day)),
        -2_000_000 < r < 2_000_000,
)]
#[expect(clippy::cast_possible_wrap, reason = "a week has seven days")]
fn day_in(year: i64, day: Day) -> i64 {
    let first = number_of(year, day.month, 1);
    let next = if day.month == 12 {
        number_of(year + 1, 1, 1)
    } else {
        number_of(year, day.month + 1, 1)
    };
    let to_go = parted(day.weekday - (first + 4), 7).1 as i64;
    let found = first + to_go + 7 * (day.week - 1);
    if found >= next { found - 7 } else { found }
}

/// How far the clocks are ahead by the rule.
#[verus_spec(r =>
    requires
        small_rule(*rule),
        -10_000_000_000 < at < 10_000_000_000,
    ensures
        r == formal::ahead_by(rule_means(*rule), at as int),
        formal::within_a_day(r as int),
)]
#[expect(clippy::cast_possible_wrap, reason = "a year is small")]
fn ahead_by(rule: &Rule, at: i64) -> i64 {
    let Some((summer, start, end)) = rule.summer else {
        return rule.standard;
    };
    let day = parted(at + rule.standard, 86400).0;
    proof! {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(at + rule.standard, 86400);
        vstd::arithmetic::div_mod::lemma_mod_bound(at + rule.standard, 86400);
    }
    let year = date_of(day).0 as i64;
    let from = day_in(year, start) * 86400 + start.second - rule.standard;
    let to = day_in(year, end) * 86400 + end.second - summer;
    let is_summer = if from < to {
        from <= at && at < to
    } else {
        !(to <= at && at < from)
    };
    if is_summer { summer } else { rule.standard }
}

/// How far a file's clocks are ahead at a second.
#[verus_spec(r =>
    requires
        is_opened(*of),
        -10_000_000_000 < at < 10_000_000_000,
    ensures
        r == formal::ahead_of(of.bytes@, at as int),
        formal::within_a_day(r as int),
)]
fn ahead_of(of: &ZoneFile, at: i64) -> i64 {
    proof! { reveal(formal::is_readable); reveal(formal::ahead_of); }
    let f = of.bytes;
    let _ = f.len();
    let mut n = of.changes;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= of.changes == formal::changes(f@),
            of.data == formal::data(f@),
            of.data + 9 * of.changes <= f@.len() <= usize::MAX,
            formal::passed(f@, at as int, of.changes as nat) == formal::passed(f@, at as int, n as nat),
        ensures
            n == formal::passed(f@, at as int, of.changes as nat),
        decreases n,
    ))]
    while n > 0 && eight_signed(f, of.data + 8 * (n - 1)) > at {
        n -= 1;
    }
    if n == of.changes {
        return ahead_by(&of.rule, at);
    }
    let kind = if n == 0 {
        0
    } else {
        proof! { assert(f[of.data + 8 * of.changes + (n - 1)] == formal::kind_from(f@, n - 1)); }
        usize::from(f[of.data + 8 * of.changes + (n - 1)])
    };
    proof! { assert(formal::within_a_day(formal::ahead_in(f@, kind as int))); }
    four_signed(f, of.data + 9 * of.changes + 6 * kind)
}

/// The clocks of a zone; `None` when its name is not known.
#[verus_spec(r =>
    ensures
        match r {
            Some(r) => is_clock(zone@, r),
            None => !is_known(zone@),
        },
)]
pub fn clock_of(zone: &str) -> Option<Clocks> {
    if let Some(ahead) = fixed_zone(zone) {
        return Some(Clocks::Fixed(ahead));
    }
    let file = opentide_zones::file(zone)?;
    let file = opened(file)?;
    Some(Clocks::Named(file))
}

/// How far clocks are ahead of UTC at a second of the epoch.
#[verus_spec(r =>
    requires
        exists|zone: Text| is_clock(zone, *clock),
        -10_000_000_000 < at < 10_000_000_000,
    ensures
        r == clock_ahead(*clock, at as int),
        formal::within_a_day(r as int),
)]
pub(crate) fn ahead(clock: &Clocks, at: i64) -> i64 {
    match clock {
        Clocks::Fixed(ahead) => *ahead,
        Clocks::Named(of) => ahead_of(of, at),
    }
}

/// The second of the epoch at which clocks show a date and time.
#[verus_spec(r =>
    requires
        exists|zone: Text| is_clock(zone, *clock),
        -9_900_000_000 < wall < 9_900_000_000,
    ensures
        forall|zone: Text| #[trigger] is_clock(zone, *clock) ==> r == formal::shown_at(zone, wall as int),
        wall - 86400 < r < wall + 86400,
)]
pub(crate) fn shown_at(clock: &Clocks, wall: i64) -> i64 {
    proof! { reveal(formal::shown_at); broadcast use lemma_clock; }
    let before = ahead(clock, wall - 86400);
    let after = ahead(clock, wall + 86400);
    if ahead(clock, wall - before) != before && ahead(clock, wall - after) == after {
        wall - after
    } else {
        wall - before
    }
}
