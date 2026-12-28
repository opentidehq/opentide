//! What a module writes as a time or a length of time is read back as the same.
//!
//! What is proved: both, for every number of nanoseconds that 64 bits hold.

use opentide_semantics::text::{
    Civil, civil, date, day_number, decimal, digit, digits_at, digits_value, duration_text, fits,
    in_units, last_digits, leading, letters, month_days, no_trailing_zeros, number_at,
    read_duration, read_fraction, read_time, read_units, read_zone, second, time_text, unit_size,
    units,
};
use opentide_semantics::value::Text;
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

verus! {

/// Whether every character is a digit.
pub(crate) open spec fn digits(s: Text) -> bool {
    forall|i: int| 0 <= i < s.len() ==> '0' <= #[trigger] s[i] && s[i] <= '9'
}

pub(crate) open spec fn ten_to(many: nat) -> int
    decreases many,
{
    if many == 0 {
        1
    } else {
        10 * ten_to((many - 1) as nat)
    }
}

/// The last digits of a number that has no more are the number.
pub(crate) proof fn lemma_last_digits(n: int, many: nat)
    requires
        0 <= n < ten_to(many),
    ensures
        last_digits(n, many).len() == many,
        digits(last_digits(n, many)),
        digits_value(last_digits(n, many)) == n,
    decreases many,
{
    if many > 0 {
        lemma_last_digits(n / 10, (many - 1) as nat);
        let last = digit(n % 10);
        assert(last as nat == 48 + n % 10);
        assert(last_digits(n, many).drop_last() =~= last_digits(n / 10, (many - 1) as nat));
    }
}

/// Zeros at the end of a fraction say nothing.
proof fn lemma_fraction(s: Text)
    requires
        digits(s),
        s.len() == 9,
        digits_value(s) > 0,
    ensures
        1 <= no_trailing_zeros(s).len() <= 9,
        digits(no_trailing_zeros(s)),
        read_fraction(no_trailing_zeros(s)) == digits_value(s),
{
    lemma_fraction_of(s, s);
}

proof fn lemma_fraction_of(s: Text, whole: Text)
    requires
        digits(s),
        s.len() <= 9,
        digits_value(s) > 0,
        read_fraction(s) == digits_value(whole),
    ensures
        1 <= no_trailing_zeros(s).len() <= 9,
        digits(no_trailing_zeros(s)),
        read_fraction(no_trailing_zeros(s)) == digits_value(whole),
    decreases s.len(),
{
    if s.len() > 0 && s.last() == '0' {
        let less = s.drop_last();
        assert(less.push('0') =~= s);
        assert(digits(less)) by {
            assert forall|i: int| 0 <= i < less.len() implies '0' <= #[trigger] less[i] && less[i]
                <= '9' by {
                assert(less[i] == s[i]);
            }
        }
        assert(digits_value(s) == 10 * digits_value(less));
        lemma_fraction_of(less, whole);
    }
}

/// As many digits stand at the start of a text as stand before what is none.
proof fn lemma_leading(of: Text, rest: Text)
    requires
        digits(of),
        rest.len() > 0 ==> !('0' <= rest[0] && rest[0] <= '9'),
    ensures
        leading(of + rest) == of.len(),
    decreases of.len(),
{
    if of.len() > 0 {
        let later = of.skip(1);
        assert((of + rest).skip(1) =~= later + rest);
        assert(digits(later)) by {
            assert forall|i: int| 0 <= i < later.len() implies '0' <= #[trigger] later[i]
                && later[i] <= '9' by {
                assert(later[i] == of[i + 1]);
            }
        }
        assert((of + rest)[0] == of[0]);
        lemma_leading(later, rest);
    } else {
        assert(of + rest =~= rest);
    }
}

/// How many days of its 400 years are before a year.
spec fn before_year(y: int) -> int {
    365 * y + y / 4 - y / 100
}

/// The day of 400 years without the leap days before it, so that each year is
/// 365 of them.
spec fn evened(doe: int) -> int {
    doe - doe / 1460 + doe / 36524 - doe / 146096
}

/// The last day of a year of 400.
spec fn last_of(y: int) -> int {
    if y == 399 {
        146096
    } else {
        before_year(y + 1) - 1
    }
}

/// Whether the first and the last day of a year are both found in it.
spec fn year_holds(y: int) -> bool {
    365 * y <= evened(before_year(y)) && evened(last_of(y)) < 365 * (y + 1)
}

spec fn years_hold(many: nat) -> bool
    decreases many,
{
    many == 0 || (year_holds(many - 1) && years_hold((many - 1) as nat))
}

proof fn lemma_years_hold(many: nat, y: int)
    requires
        years_hold(many),
        0 <= y < many,
    ensures
        year_holds(y),
    decreases many,
{
    if y < many - 1 {
        lemma_years_hold((many - 1) as nat, y);
    }
}

/// A later day is never a smaller one once evened.
proof fn lemma_evened_rises(a: int, b: int)
    requires
        0 <= a <= b < 146097,
    ensures
        evened(a) <= evened(b),
    decreases b - a,
{
    if a < b {
        lemma_evened_rises(a, b - 1);
        assert(evened(b - 1) <= evened(b));
    }
}

/// A day from the start of a year on is in that year or in a later one.
proof fn lemma_year_from(doe: int, y: int)
    requires
        0 <= y < 400,
        before_year(y) <= doe < 146097,
    ensures
        ({
            let yoe = evened(doe) / 365;
            &&& 0 <= yoe < 400
            &&& before_year(yoe) <= doe
            &&& doe < before_year(yoe + 1) || (yoe == 399 && doe == 146096)
        }),
    decreases 400 - y,
{
    if doe <= last_of(y) {
        assert(years_hold(400)) by (compute_only);
        lemma_years_hold(400, y);
        lemma_evened_rises(before_year(y), doe);
        lemma_evened_rises(doe, last_of(y));
        assert(evened(doe) / 365 == y);
    } else {
        lemma_year_from(doe, y + 1);
    }
}

/// The year a day of 400 years is in.
proof fn lemma_year(doe: int)
    requires
        0 <= doe < 146097,
    ensures
        ({
            let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
            &&& 0 <= yoe < 400
            &&& before_year(yoe) <= doe
            &&& doe < before_year(yoe + 1) || (yoe == 399 && doe == 146096)
        }),
{
    lemma_year_from(doe, 0);
}

/// The day of the year its month and day are.
proof fn lemma_month(doy: int)
    requires
        0 <= doy <= 365,
    ensures
        ({
            let mp = (5 * doy + 2) / 153;
            let day = doy - (153 * mp + 2) / 5 + 1;
            &&& 0 <= mp <= 11
            &&& 1 <= day <= 31
            &&& mp == 1 || mp == 3 || mp == 6 || mp == 8 ==> day <= 30
            &&& mp == 11 ==> day <= 29 && (doy < 365 ==> day <= 28)
        }),
{
}

/// The date of a day is a date, and that day's.
pub(crate) proof fn lemma_date(days: int)
    requires
        -719468 <= days <= 2_000_000,
    ensures
        ({
            let (year, month, day) = date(days);
            &&& 0 <= year < 10000
            &&& 1 <= month <= 12
            &&& 1 <= day <= month_days(year, month)
            &&& day_number(year, month, day) == days
        }),
{
    let z = days + 719468;
    let (era, doe) = (z / 146097, z % 146097);
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    lemma_year(doe);
    assert(0 <= era <= 18);
    assert(0 <= doy <= 365);
    lemma_month(doy);
    let mp = (5 * doy + 2) / 153;
    let y = yoe + era * 400;
    let (year, month, day) = date(days);
    assert(y / 4 == yoe / 4 + era * 100);
    assert(y / 100 == yoe / 100 + era * 4);
    assert(y / 400 == era);
    assert((month + 9) % 12 == mp);
    if month == 2 && doy == 365 {
        assert(year == y + 1);
        assert(before_year(yoe + 1) - before_year(yoe) == 366 || yoe == 399);
        assert(year % 4 == 0 && (year % 100 != 0 || year % 400 == 0));
    }
}

/// The parts of a time as text, one after the other.
spec fn parts(c: Civil, fraction: Text) -> Text {
    last_digits(c.year, 4) + "-"@ + last_digits(c.month, 2) + "-"@ + last_digits(c.day, 2) + "T"@
        + last_digits(c.second / 3600, 2) + ":"@ + last_digits(c.second / 60 % 60, 2) + ":"@
        + last_digits(c.second % 60, 2) + fraction + "Z"@
}

/// Whether the parts of a time are those of one that is written with four digits
/// of a year.
spec fn sound(c: Civil) -> bool {
    &&& 0 <= c.year < 10000
    &&& 1 <= c.month <= 12
    &&& 1 <= c.day <= month_days(c.year, c.month)
    &&& 0 <= c.second < 86400
    &&& 0 <= c.nano < 1_000_000_000
}

/// The hours, minutes and seconds of a second of a day are, together, that second.
proof fn lemma_of_day(second: int)
    requires
        0 <= second < 86400,
    ensures
        (second / 3600) * 3600 + (second / 60 % 60) * 60 + second % 60 == second,
{
}

/// A time that 64 bits of nanoseconds hold is its day, the second of that day and
/// the nanosecond, and the day is one that has a date.
proof fn lemma_split(at: int)
    requires
        fits(at),
    ensures
        ({
            let wall = at / second();
            &&& -719468 <= wall / 86400 <= 2_000_000
            &&& 0 <= wall % 86400 < 86400
            &&& 0 <= at % second() < 1_000_000_000
            &&& (wall / 86400 * 86400 + wall % 86400) * second() + at % second() == at
        }),
{
}

/// The parts of a time are, together, the time.
proof fn lemma_civil(at: int)
    requires
        fits(at),
    ensures
        ({
            let c = civil("UTC"@, at);
            &&& sound(c)
            &&& (day_number(c.year, c.month, c.day) * 86400 + (c.second / 3600) * 3600 + (c.second
                / 60 % 60) * 60 + c.second % 60) * second() + c.nano == at
        }),
{
    // The calendar is `lemma_date`'s alone: here the date is only passed on.
    hide(date);
    hide(day_number);
    hide(month_days);
    let wall = at / second();
    lemma_split(at);
    lemma_date(wall / 86400);
    lemma_of_day(wall % 86400);
}

/// What the calendar in UTC says of a time that 64 bits of nanoseconds hold.
pub(crate) proof fn lemma_calendar(at: int)
    requires
        fits(at),
    ensures
        ({
            let c = civil("UTC"@, at);
            &&& 0 <= c.year < 10000
            &&& 1 <= c.month <= 12
            &&& 1 <= c.day <= 31
            &&& 0 <= c.second < 86400
            &&& 0 <= c.nano < 1_000_000_000
            &&& (day_number(c.year, c.month, c.day) * 86400 + c.second) * second() + c.nano == at
        }),
{
    lemma_civil(at);
    let c = civil("UTC"@, at);
    lemma_of_day(c.second);
}

/// The digits before the fraction, and what stands between them.
proof fn lemma_front(c: Civil, fraction: Text)
    requires
        sound(c),
    ensures
        ({
            let s = parts(c, fraction);
            &&& s.len() == 20 + fraction.len()
            &&& digits_at(s, 0, 4) && number_at(s, 0, 4) == c.year
            &&& digits_at(s, 5, 2) && number_at(s, 5, 2) == c.month
            &&& digits_at(s, 8, 2) && number_at(s, 8, 2) == c.day
            &&& digits_at(s, 11, 2) && number_at(s, 11, 2) == c.second / 3600
            &&& digits_at(s, 14, 2) && number_at(s, 14, 2) == c.second / 60 % 60
            &&& digits_at(s, 17, 2) && number_at(s, 17, 2) == c.second % 60
            &&& s[4] == '-' && s[7] == '-' && s[10] == 'T' && s[13] == ':' && s[16] == ':'
            &&& s.skip(19) == fraction + "Z"@
        }),
{
    let s = parts(c, fraction);
    let (hour, minute, sec) = (c.second / 3600, c.second / 60 % 60, c.second % 60);
    reveal_with_fuel(ten_to, 5);
    lemma_last_digits(c.year, 4);
    lemma_last_digits(c.month, 2);
    lemma_last_digits(c.day, 2);
    lemma_last_digits(hour, 2);
    lemma_last_digits(minute, 2);
    lemma_last_digits(sec, 2);
    reveal_strlit("-");
    reveal_strlit("T");
    reveal_strlit(":");
    reveal_strlit("Z");
    assert(s.subrange(0, 4) =~= last_digits(c.year, 4));
    assert(s.subrange(5, 7) =~= last_digits(c.month, 2));
    assert(s.subrange(8, 10) =~= last_digits(c.day, 2));
    assert(s.subrange(11, 13) =~= last_digits(hour, 2));
    assert(s.subrange(14, 16) =~= last_digits(minute, 2));
    assert(s.subrange(17, 19) =~= last_digits(sec, 2));
    assert(s.skip(19) =~= fraction + "Z"@);
    lemma_at(s, 0, last_digits(c.year, 4));
    lemma_at(s, 5, last_digits(c.month, 2));
    lemma_at(s, 8, last_digits(c.day, 2));
    lemma_at(s, 11, last_digits(hour, 2));
    lemma_at(s, 14, last_digits(minute, 2));
    lemma_at(s, 17, last_digits(sec, 2));
}

/// A time is read back from its text.
pub proof fn lemma_time(at: int)
    requires
        fits(at),
    ensures
        read_time(time_text(at)) == Some(at),
{
    hide(day_number);
    hide(month_days);
    hide(civil);
    hide(digits_value);
    let c = civil("UTC"@, at);
    lemma_civil(at);
    assert(ten_to(9) == 1_000_000_000) by {
        reveal_with_fuel(ten_to, 10);
    }
    lemma_last_digits(c.nano, 9);
    let nine = last_digits(c.nano, 9);
    let kept = no_trailing_zeros(nine);
    if c.nano == 0 {
        lemma_no_fraction(nine);
    } else {
        lemma_fraction(nine);
    }
    let fraction = if kept.len() == 0 {
        Seq::empty()
    } else {
        "."@ + kept
    };
    lemma_front(c, fraction);
    let s = parts(c, fraction);
    assert(time_text(at) == s);
    reveal_strlit(".");
    reveal_strlit("Z");
    let rest = fraction + "Z"@;
    assert(s[19] == rest[0]) by {
        assert(s.skip(19)[0] == s[19]);
    }
    if c.nano == 0 {
        assert(rest =~= "Z"@);
    } else {
        assert(s.skip(20) =~= rest.skip(1));
        assert(rest.skip(1) =~= kept + "Z"@);
        lemma_leading(kept, "Z"@);
        assert(s.skip(20 + kept.len() as int) =~= s.skip(20).skip(kept.len() as int));
        assert((kept + "Z"@).skip(kept.len() as int) =~= "Z"@);
        assert(s.subrange(20, 20 + kept.len() as int) =~= s.skip(20).take(kept.len() as int));
        assert((kept + "Z"@).take(kept.len() as int) =~= kept);
    }
    assert(read_zone("Z"@) == Some(0int));
}

/// Digits at a place are the digits there.
proof fn lemma_at(s: Text, at: int, of: Text)
    requires
        0 <= at,
        at + of.len() <= s.len(),
        s.subrange(at, at + of.len()) == of,
        digits(of),
    ensures
        digits_at(s, at, of.len()),
        number_at(s, at, of.len()) == digits_value(of),
{
    assert forall|i: int| at <= i < at + of.len() implies '0' <= #[trigger] s[i] && s[i] <= '9' by {
        assert(s[i] == of[i - at]);
    }
}

/// Nothing is left of zeros.
proof fn lemma_no_fraction(s: Text)
    requires
        digits(s),
        digits_value(s) == 0,
    ensures
        no_trailing_zeros(s).len() == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        let less = s.drop_last();
        assert('0' <= s[s.len() - 1]);
        assert(digits(less)) by {
            assert forall|i: int| 0 <= i < less.len() implies '0' <= #[trigger] less[i] && less[i]
                <= '9' by {
                assert(less[i] == s[i]);
            }
        }
        lemma_no_fraction(less);
    }
}

/// The name of a unit has letters alone, and is its own.
proof fn lemma_unit(i: int)
    requires
        0 <= i < 7,
    ensures
        units().len() == 7,
        1 <= units()[i].0.len(),
        forall|k: int|
            0 <= k < units()[i].0.len() ==> !('0' <= #[trigger] units()[i].0[k] && units()[i].0[k]
                <= '9'),
        unit_size(units()[i].0) == Some(units()[i].1),
        units()[i].1 > 0,
        i == 6 ==> units()[i].1 == 1,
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
    assert forall|j: int| 0 <= j < 7 && (#[trigger] all[j]).0 == all[i].0 implies j == i by {
        assert(all[j].0.len() == all[i].0.len());
        assert(all[j].0[0] == all[i].0[0]);
        assert(all[j].0.last() == all[i].0.last());
    }
    assert(all[i].0 != "w"@) by {
        assert(all[i].0[0] != 'w');
    }
}

/// As many letters stand at the start of a text as stand before a digit.
proof fn lemma_letters(of: Text, rest: Text)
    requires
        forall|k: int| 0 <= k < of.len() ==> !('0' <= #[trigger] of[k] && of[k] <= '9'),
        rest.len() > 0 ==> '0' <= rest[0] && rest[0] <= '9',
    ensures
        letters(of + rest) == of.len(),
    decreases of.len(),
{
    if of.len() > 0 {
        let later = of.skip(1);
        assert((of + rest).skip(1) =~= later + rest);
        assert forall|k: int| 0 <= k < later.len() implies !('0' <= #[trigger] later[k] && later[k]
            <= '9') by {
            assert(later[k] == of[k + 1]);
        }
        assert((of + rest)[0] == of[0]);
        lemma_letters(later, rest);
    } else {
        assert(of + rest =~= rest);
    }
}

/// Units are read back, and begin with a digit.
proof fn lemma_units(n: int, i: nat)
    requires
        n >= 0,
        i <= 7,
        i == 7 ==> n == 0,
    ensures
        n == 0 ==> in_units(n, i).len() == 0,
        n > 0 ==> in_units(n, i).len() > 0 && '0' <= in_units(n, i)[0] && in_units(n, i)[0] <= '9'
            && read_units(in_units(n, i)) == Some(n),
    decreases 7 - i,
{
    assert(units().len() == 7);
    if i < 7 {
        lemma_unit(i as int);
        let (name, size) = units()[i as int];
        let (many, less) = (n / size, n % size);
        assert(n == many * size + less && 0 <= less < size && many >= 0) by (nonlinear_arith)
            requires
                n >= 0,
                size > 0,
                many == n / size,
                less == n % size,
        ;
        lemma_units(less, i + 1);
        let after = in_units(less, i + 1);
        if many == 0 {
            assert(in_units(n, i) =~= after);
        } else {
            let of = decimal(many as nat);
            lemma_decimal(many as nat);
            let s = in_units(n, i);
            assert(s =~= of + (name + after));
            lemma_leading(of, name + after);
            assert(s.skip(of.len() as int) =~= name + after);
            assert(s.take(of.len() as int) =~= of);
            lemma_letters(name, after);
            assert((name + after).take(name.len() as int) =~= name);
            assert((name + after).skip(name.len() as int) =~= after);
            assert(n > 0) by (nonlinear_arith)
                requires
                    n == many * size + less,
                    many > 0,
                    size > 0,
                    less >= 0,
            ;
        }
    }
}

/// A length of time is read back from its text.
pub proof fn lemma_length(n: int)
    ensures
        read_duration(duration_text(n)) == Some(n),
{
    if n == 0 {
        reveal_strlit("0s");
        reveal_strlit("s");
        lemma_unit(3);
        let s = "0s"@;
        reveal_strlit("0");
        lemma_leading("0"@, "s"@);
        assert(s =~= "0"@ + "s"@);
        assert(s.skip(1) =~= "s"@);
        assert(s.take(1) =~= seq!['0']);
        lemma_letters("s"@, Seq::empty());
        assert("s"@ + Seq::<char>::empty() =~= "s"@);
        assert("s"@.take(1) =~= "s"@);
        assert("s"@.skip(1).len() == 0);
        assert(seq!['0'].drop_last() =~= Seq::empty());
        reveal_with_fuel(digits_value, 2);
        assert(digits_value(seq!['0']) == 0);
        assert(read_units(s) == Some(0int));
    } else if n < 0 {
        reveal_strlit("-");
        lemma_units(-n, 0);
        assert(duration_text(n).skip(1) =~= in_units(-n, 0));
    } else {
        lemma_units(n, 0);
    }
}

} // verus!
