//! Durations and times as a module writes them (specs/mir.md, "JSON form").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    day_number, digits_at, digits_value, fits, leading, letters, month_days, number_at,
    read_duration, read_fraction, read_time, read_units, read_zone, second, unit_size, units,
};

use crate::read::{characters, digits, whole};

/// More than 64 bits hold: a sum that reaches it stays there.
#[verus_verify]
const MOST: u128 = 0x1_0000_0000_0000_0000;

verus! {

/// A number, or the most one counts to.
spec fn capped(n: int) -> int {
    if n < MOST {
        n
    } else {
        MOST as int
    }
}

/// A sum of what is capped is the sum, capped.
proof fn lemma_capped(sum: int, many: int, size: int)
    requires
        0 <= sum,
        0 <= many,
        1 <= size,
    ensures
        capped(capped(sum) + capped(many) * size) == capped(sum + many * size),
        0 <= many * size,
        capped(many) <= capped(many) * size,
{
    assert(0 <= many * size && many <= many * size) by (nonlinear_arith)
        requires
            0 <= many,
            1 <= size,
    ;
    assert(capped(many) <= capped(many) * size) by (nonlinear_arith)
        requires
            0 <= capped(many),
            1 <= size,
    ;
}

/// The units by their names.
proof fn lemma_unit(s: Seq<char>)
    ensures
        unit_size(s) == if s.len() == 1 {
            if s[0] == 'w' {
                Some(604800 * second())
            } else if s[0] == 'd' {
                Some(86400 * second())
            } else if s[0] == 'h' {
                Some(3600 * second())
            } else if s[0] == 'm' {
                Some(60 * second())
            } else if s[0] == 's' {
                Some(second())
            } else {
                None
            }
        } else if s.len() == 2 && s[1] == 's' {
            if s[0] == 'm' {
                Some(1_000_000)
            } else if s[0] == 'u' {
                Some(1_000)
            } else if s[0] == 'n' {
                Some(1)
            } else {
                None
            }
        } else {
            None
        },
{
    reveal_strlit("w");
    reveal_strlit("d");
    reveal_strlit("h");
    reveal_strlit("m");
    reveal_strlit("s");
    reveal_strlit("ms");
    reveal_strlit("us");
    reveal_strlit("ns");
    let all = units();
    assert(all.len() == 7);
    assert(all[0].0 == "d"@ && all[1].0 == "h"@ && all[2].0 == "m"@ && all[3].0 == "s"@);
    assert(all[4].0 == "ms"@ && all[5].0 == "us"@ && all[6].0 == "ns"@);
    if s.len() == 1 {
        assert(s[0] == 'w' ==> s =~= "w"@);
        assert(s[0] == 'd' ==> s =~= "d"@);
        assert(s[0] == 'h' ==> s =~= "h"@);
        assert(s[0] == 'm' ==> s =~= "m"@);
        assert(s[0] == 's' ==> s =~= "s"@);
    } else if s.len() == 2 && s[1] == 's' {
        assert(s[0] == 'm' ==> s =~= "ms"@);
        assert(s[0] == 'u' ==> s =~= "us"@);
        assert(s[0] == 'n' ==> s =~= "ns"@);
    }
}

} // verus!

/// The nanoseconds of the unit that some characters name.
#[verus_spec(r =>
    requires
        from < to <= s@.len(),
    ensures
        match r {
            Some(n) => unit_size(s@.subrange(from as int, to as int)) == Some(n as int)
                && 1 <= n <= 604_800_000_000_000,
            None => unit_size(s@.subrange(from as int, to as int)) is None,
        },
)]
fn unit(s: &[char], from: usize, to: usize) -> Option<u128> {
    proof! { lemma_unit(s@.subrange(from as int, to as int)); }
    if to - from == 1 {
        return match s[from] {
            'w' => Some(604_800_000_000_000),
            'd' => Some(86_400_000_000_000),
            'h' => Some(3_600_000_000_000),
            'm' => Some(60_000_000_000),
            's' => Some(1_000_000_000),
            _ => None,
        };
    }
    if to - from != 2 || s[from + 1] != 's' {
        return None;
    }
    match s[from] {
        'm' => Some(1_000_000),
        'u' => Some(1_000),
        'n' => Some(1),
        _ => None,
    }
}

/// Where the next digit stands.
#[verus_spec(r =>
    requires
        at <= s@.len(),
    ensures
        at <= r <= s@.len(),
        letters(s@.skip(at as int)) == r - at,
)]
fn name_end(s: &[char], at: usize) -> usize {
    let mut i = at;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= i <= s@.len(),
            letters(s@.skip(at as int)) == i - at + letters(s@.skip(i as int)),
        decreases s@.len() - i,
    ))]
    while i < s.len() && !s[i].is_ascii_digit() {
        proof! { assert(s@.skip(i as int).skip(1) =~= s@.skip(i as int + 1)); }
        i += 1;
    }
    i
}

/// The sum of numbers with their units, at most [`MOST`].
#[verus_spec(r =>
    requires
        from <= s@.len(),
    ensures
        match r {
            Some(n) => read_units(s@.skip(from as int)) matches Some(sum) && 0 <= sum && n == capped(sum),
            None => read_units(s@.skip(from as int)) is None,
        },
)]
fn sum(s: &[char], from: usize) -> Option<u128> {
    let mut total: u128 = 0;
    let mut i = from;
    proof_decl! { let ghost mut sum: int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= s@.len(),
            0 <= sum,
            total == capped(sum),
            read_units(s@.skip(from as int)) == match read_units(s@.skip(i as int)) {
                Some(more) => Some(sum + more),
                None => None,
            },
        decreases s@.len() - i,
    ))]
    loop {
        let name = digits(s, i);
        if name == i {
            return None;
        }
        let end = name_end(s, name);
        proof! {
            let rest = s@.skip(i as int);
            assert(rest.skip(name - i) =~= s@.skip(name as int));
            assert(rest.take(name - i) =~= s@.subrange(i as int, name as int));
            assert(s@.skip(name as int).take(end - name) =~= s@.subrange(name as int, end as int));
            assert(s@.skip(name as int).skip(end - name) =~= s@.skip(end as int));
        }
        if end == name {
            return None;
        }
        let size = unit(s, name, end)?;
        let many = match whole(s, i, name) {
            Some(n) => u128::from(n),
            None => MOST,
        };
        proof! {
            let written = digits_value(s@.subrange(i as int, name as int)) as int;
            lemma_capped(sum, written, size as int);
            assert(many * size <= MOST * size) by (nonlinear_arith)
                requires many <= MOST;
            sum = sum + written * size;
        }
        total += many * size;
        if total > MOST {
            total = MOST;
        }
        if end == s.len() {
            return Some(total);
        }
        i = end;
    }
}

/// Whether a text starts with a minus.
#[verus_spec(r =>
    ensures
        r == (text@.len() > 0 && text@[0] == '-'),
)]
pub(crate) fn is_negative(text: &str) -> bool {
    let s = characters(text);
    is_first(s.as_slice(), '-')
}

/// The nanoseconds of a duration such as `1h30m`; `None` when the text writes
/// none, or one that 64 bits do not hold.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => read_duration(text@) == Some(n as int),
            None => read_duration(text@) matches Some(n) ==> !fits(n),
        },
)]
pub fn duration(text: &str) -> Option<i64> {
    let s = characters(text);
    let s = s.as_slice();
    let minus = is_first(s, '-');
    proof! { assert(s@.skip(0) =~= s@); }
    let n = if minus { sum(s, 1)? } else { sum(s, 0)? };
    signed(minus, n)
}

/// Whether a text starts with this character.
#[verus_spec(r =>
    ensures
        r == (s@.len() > 0 && s@[0] == c),
)]
fn is_first(s: &[char], c: char) -> bool {
    !s.is_empty() && s[0] == c
}

/// A number with its sign, when 64 bits hold it.
#[verus_spec(r =>
    requires
        n <= MOST,
    ensures
        match r {
            Some(m) => m == if minus { -(n as int) } else { n as int },
            None => !fits(if minus { -(n as int) } else { n as int }),
        },
)]
fn signed(minus: bool, n: u128) -> Option<i64> {
    let n = i128::try_from(n).ok()?;
    i64::try_from(if minus { -n } else { n }).ok()
}

/// The number that two digits write at a place.
#[verus_spec(r =>
    requires
        at + 2 <= s@.len(),
    ensures
        match r {
            Some(n) => digits_at(s@, at as int, 2) && n == number_at(s@, at as int, 2) && n <= 99,
            None => !digits_at(s@, at as int, 2),
        },
)]
fn two(s: &[char], at: usize) -> Option<u32> {
    let (a, b) = (s[at], s[at + 1]);
    proof! {
        reveal_with_fuel(digits_value, 3);
        let both = s@.subrange(at as int, at as int + 2);
        assert(both.drop_last() =~= seq![a]);
        assert(both.drop_last().drop_last() =~= Seq::empty());
        assert(s@[at as int] == a && s@[at as int + 1] == b);
    }
    if a.is_ascii_digit() && b.is_ascii_digit() {
        Some(10 * (a as u32 - 48) + (b as u32 - 48))
    } else {
        None
    }
}

/// The number that four digits write at the start.
#[verus_spec(r =>
    requires
        4 <= s@.len(),
    ensures
        match r {
            Some(n) => digits_at(s@, 0, 4) && n == number_at(s@, 0, 4) && n <= 9999,
            None => !digits_at(s@, 0, 4),
        },
)]
fn year_of(s: &[char]) -> Option<u32> {
    proof! {
        reveal_with_fuel(digits_value, 3);
        let all = s@.subrange(0, 4);
        assert(all.drop_last().drop_last() =~= s@.subrange(0, 2));
        let last = s@.subrange(2, 4);
        assert(last.drop_last().drop_last() =~= Seq::empty());
        assert(digits_value(all) == 10 * (10 * digits_value(all.drop_last().drop_last())
            + (all.drop_last().last() as nat - 48) as nat) + (all.last() as nat - 48) as nat);
        assert(digits_value(last) == 10 * (10 * digits_value(last.drop_last().drop_last())
            + (last.drop_last().last() as nat - 48) as nat) + (last.last() as nat - 48) as nat);
        assert(digits_at(s@, 0, 4) ==> digits_at(s@, 0, 2) && digits_at(s@, 2, 2));
    }
    let century = two(s, 0)?;
    let year = two(s, 2)?;
    Some(100 * century + year)
}

/// How many days a month has.
#[verus_spec(r =>
    ensures
        r == month_days(year as int, month as int),
        r <= 31,
)]
pub fn days_of(year: u32, month: u32) -> u32 {
    let leap = match (year % 400, year % 100, year % 4) {
        (0, _, _) => true,
        (_, 0, _) => false,
        (_, _, past) => past == 0,
    };
    match month {
        2 if leap => 29,
        2 => 28,
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    }
}

verus! {

/// 400 years later, the same leap days and 97 more.
proof fn lemma_cycle(y: int)
    requires
        -1 <= y <= 9999,
    ensures
        (y + 400) / 4 == y / 4 + 100,
        (y + 400) / 100 == y / 100 + 4,
        (y + 400) / 400 == y / 400 + 1,
        -1 <= y / 4 <= 2499,
        -1 <= y / 100 <= 99,
        -1 <= y / 400 <= 24,
{
}

} // verus!

/// The day of the epoch a date is.
#[verus_spec(r =>
    requires
        year <= 9999,
        1 <= month <= 12,
        1 <= day <= 31,
    ensures
        r == day_number(year as int, month as int, day as int),
        -1_000_000 < r < 4_000_000,
)]
pub fn day_of(year: u32, month: u32, day: u32) -> i64 {
    // 400 years more, so that no part is below 0: they are 146097 days.
    let y = i64::from(if month <= 2 { year + 399 } else { year + 400 });
    let since_march = i64::from((month + 9) % 12);
    proof! {
        lemma_cycle(y - 400);
        assert(0 <= (153 * since_march + 2) / 5 <= 337);
    }
    365 * y + y / 4 - y / 100 + y / 400 + (153 * since_march + 2) / 5 + i64::from(day)
        - 1
        - 719_468
        - 146_097
}

/// How far ahead of UTC a zone is, in minutes.
#[verus_spec(r =>
    requires
        at <= s@.len(),
    ensures
        match r {
            Some(n) => read_zone(s@.skip(at as int)) == Some(n as int) && -1440 < n < 1440,
            None => read_zone(s@.skip(at as int)) is None,
        },
)]
fn zone(s: &[char], at: usize) -> Option<i64> {
    proof! {
        let rest = s@.skip(at as int);
        if rest.len() == 6 {
            assert(rest.subrange(1, 3) =~= s@.subrange(at as int + 1, at as int + 3));
            assert(rest.subrange(4, 6) =~= s@.subrange(at as int + 4, at as int + 6));
            assert(rest[1] == s@[at as int + 1] && rest[2] == s@[at as int + 2]);
            assert(rest[4] == s@[at as int + 4] && rest[5] == s@[at as int + 5]);
            assert(digits_at(rest, 1, 2) <==> digits_at(s@, at as int + 1, 2));
            assert(digits_at(rest, 4, 2) <==> digits_at(s@, at as int + 4, 2));
        }
    }
    let long = s.len() - at;
    if long == 1 && matches!(s[at], 'Z' | 'z') {
        return Some(0);
    }
    if long != 6 || !matches!(s[at], '+' | '-') || s[at + 3] != ':' {
        return None;
    }
    let (hours, minutes) = (two(s, at + 1)?, two(s, at + 4)?);
    if hours >= 24 || minutes >= 60 {
        return None;
    }
    let ahead = i64::from(60 * hours + minutes);
    Some(if s[at] == '-' { -ahead } else { ahead })
}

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

/// The nanoseconds that the digits after the point of a second write.
#[verus_spec(r =>
    requires
        from < to <= s@.len(),
        to - from <= 9,
        forall|i: int| from <= i < to ==> '0' <= #[trigger] s@[i] && s@[i] <= '9',
    ensures
        r == read_fraction(s@.subrange(from as int, to as int)),
        r < 1_000_000_000,
)]
fn nanos(s: &[char], from: usize, to: usize) -> u32 {
    let mut n: u32 = 0;
    let mut i: usize = 0;
    let many = to - from;
    proof_decl! {
        let ghost all = s@.subrange(from as int, to as int);
        let ghost mut read = Seq::<char>::empty();
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from < to <= s@.len(),
            many == to - from,
            many <= 9,
            i <= 9,
            all == s@.subrange(from as int, to as int),
            forall|i: int| from <= i < to ==> '0' <= #[trigger] s@[i] && s@[i] <= '9',
            read.len() == i,
            i <= many ==> read == all.take(i as int),
            i >= many ==> read_fraction(read) == read_fraction(all),
            digits_value(read) == n,
            n < tens(i as nat),
        decreases 9 - i,
    ))]
    while i < 9 {
        let digit = if i < many { s[from + i] as u32 - 48 } else { 0 };
        proof! {
            reveal_with_fuel(tens, 10);
            let next = read.push(if i < many { s@[from + i] } else { '0' });
            assert(next.drop_last() =~= read);
            if i < many {
                assert(next =~= all.take(i + 1));
                assert(all.take(many as int) =~= all);
            }
            read = next;
        }
        n = 10 * n + digit;
        i += 1;
    }
    proof! { reveal_with_fuel(tens, 10); }
    n
}

/// The same for a time with nothing but `Z` for its zone.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => {
                &&& text@.len() >= 20 && text@[10] == 'T' && text@[text@.len() - 1] == 'Z'
                &&& read_time(text@) == Some(n as int)
            },
            None => text@.len() >= 20 && text@[10] == 'T' && text@[text@.len() - 1] == 'Z'
                && read_time(text@) is Some ==> !fits(read_time(text@)->0),
        },
)]
pub(crate) fn utc_time(text: &str) -> Option<i64> {
    let s = characters(text);
    if s.len() < 20 || s[10] != 'T' || s[s.len() - 1] != 'Z' {
        return None;
    }
    time_of(s.as_slice())
}

/// The nanoseconds since the epoch at which UTC's clock shows a time that
/// names no zone.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => {
                &&& text@.len() == 19 && text@[10] == 'T'
                &&& read_time(text@.push('Z')) == Some(n as int)
            },
            None => text@.len() == 19 && text@[10] == 'T' && read_time(text@.push('Z')) is Some
                ==> !fits(read_time(text@.push('Z'))->0),
        },
)]
pub(crate) fn clock_time(text: &str) -> Option<i64> {
    let mut s = characters(text);
    if s.len() != 19 || s[10] != 'T' {
        return None;
    }
    s.push('Z');
    time_of(s.as_slice())
}

/// The nanoseconds since the epoch of an RFC 3339 time; `None` when the text
/// writes none, or one that 64 bits do not hold.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => read_time(text@) == Some(n as int),
            None => read_time(text@) matches Some(n) ==> !fits(n),
        },
)]
pub fn time(text: &str) -> Option<i64> {
    let s = characters(text);
    time_of(s.as_slice())
}

/// The same, letter by letter.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => read_time(s@) == Some(n as int),
            None => read_time(s@) matches Some(n) ==> !fits(n),
        },
)]
fn time_of(s: &[char]) -> Option<i64> {
    if s.len() < 20
        || s[4] != '-'
        || s[7] != '-'
        || !matches!(s[10], 'T' | 't' | ' ')
        || s[13] != ':'
        || s[16] != ':'
    {
        return None;
    }
    let (year, month, day) = (year_of(s)?, two(s, 5)?, two(s, 8)?);
    let (hour, minute, second) = (two(s, 11)?, two(s, 14)?, two(s, 17)?);
    if !(1..=12).contains(&month)
        || !(1..=days_of(year, month)).contains(&day)
        || hour >= 24
        || minute >= 60
        || second >= 60
    {
        return None;
    }
    let (nano, end) = if s[19] == '.' {
        let end = digits(s, 20);
        if end == 20 || end > 29 {
            return None;
        }
        (nanos(s, 20, end), end)
    } else {
        (0, 19)
    };
    let ahead = zone(s, end)?;
    let minutes = day_of(year, month, day) * 1440 + i64::from(hour * 60 + minute) - ahead;
    let seconds = minutes * 60 + i64::from(second);
    i64::try_from(i128::from(seconds) * 1_000_000_000 + i128::from(nano)).ok()
}
