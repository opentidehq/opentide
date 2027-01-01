//! KQL's calendar: the parts of a time, times moved and counted, and
//! `format_datetime`. All in UTC, as KQL keeps them.
#[cfg(verus_keep_ghost)]
use super::values::{anything, bind, mapped, pair, real_of, year_one};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, just};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{date, day_number, decimal, fold, last_digits, month_days, second};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ times
/// The nanoseconds of a day.
pub(in crate::kql) open spec fn day() -> int {
    86400 * second()
}

/// The year, month and day of a time, in UTC.
pub(in crate::kql) open spec fn date_of(at: int) -> (int, int, int) {
    date(at / day())
}

/// The letters of `format_datetime` for one field, as many as there are.
pub(in crate::kql) open spec fn run(format: Text, letter: char) -> nat
    decreases format.len(),
{
    if format.len() > 0 && format[0] == letter {
        1 + run(format.drop_first(), letter)
    } else {
        0
    }
}

/// One field of a time, written with so many letters.
pub(in crate::kql) open spec fn field(at: int, letter: char, many: nat) -> Option<Text> {
    let (year, month, of_month) = date_of(at);
    let of_day = (at % day()) / second();
    let padded = |n: int|
        if many == 2 {
            Some(last_digits(n, 2))
        } else if many == 1 && n >= 0 {
            Some(decimal(n as nat))
        } else {
            None
        };
    if letter == 'y' {
        if many == 4 {
            Some(last_digits(year, 4))
        } else if many == 2 {
            Some(last_digits(year, 2))
        } else {
            None
        }
    } else if letter == 'M' {
        padded(month)
    } else if letter == 'd' {
        padded(of_month)
    } else if letter == 'H' {
        padded(of_day / 3600)
    } else if letter == 'm' {
        padded((of_day / 60) % 60)
    } else if letter == 's' {
        padded(of_day % 60)
    } else if letter == 'f' && 1 <= many <= 7 {
        // The first digits of the ticks of a second.
        Some(last_digits((at % second()) / 100, 7).take(many as int))
    } else {
        None
    }
}

/// Whether a character of a format stands for itself.
pub(in crate::kql) open spec fn delimiter(c: char) -> bool {
    c == ' ' || c == '/' || c == '-' || c == ':' || c == ',' || c == '.' || c == '_' || c == '['
        || c == ']'
}

/// `format_datetime(t, format)`; `None` for a format that is not said here.
pub(in crate::kql) open spec fn stamp(format: Text, at: int) -> Option<Text>
    decreases format.len(),
{
    if format.len() == 0 {
        Some(Seq::empty())
    } else {
        let (part, many) = if delimiter(format[0]) {
            (Some(seq![format[0]]), 1nat)
        } else {
            let many = run(format, format[0]);
            (field(at, format[0], many), many)
        };
        if part is Some && 0 < many <= format.len() {
            match stamp(format.skip(many as int), at) {
                Some(rest) => Some(part->0 + rest),
                None => None,
            }
        } else {
            None
        }
    }
}

/// The size of a period of a fixed length, in nanoseconds.
pub(in crate::kql) open spec fn period_size(period: Text) -> Option<int> {
    if period == "nanosecond"@ {
        Some(1)
    } else if period == "microsecond"@ {
        Some(1_000)
    } else if period == "millisecond"@ {
        Some(1_000_000)
    } else if period == "second"@ {
        Some(second())
    } else if period == "minute"@ {
        Some(60 * second())
    } else if period == "hour"@ {
        Some(3600 * second())
    } else if period == "day"@ {
        Some(day())
    } else if period == "week"@ {
        Some(7 * day())
    } else {
        None
    }
}

/// How many months a period of the calendar is.
pub(in crate::kql) open spec fn period_months(period: Text) -> Option<int> {
    if period == "month"@ {
        Some(1)
    } else if period == "quarter"@ {
        Some(3)
    } else if period == "year"@ {
        Some(12)
    } else {
        None
    }
}

/// So many months later, on the same day or the month's last.
pub(in crate::kql) open spec fn months_later(at: int, months: int) -> Value {
    let (year, month, of_month) = date_of(at);
    let total = year * 12 + month - 1 + months;
    let (y, m) = (total / 12, total % 12 + 1);
    let d = if of_month < month_days(y, m) {
        of_month
    } else {
        month_days(y, m)
    };
    arithmetic(
        Operation::Add,
        Value::Time(day_number(y, m, d) * day()),
        Value::Duration(at % day()),
    )
}

/// `datetime_add(period, n, t)`.
pub(in crate::kql) open spec fn moved(period: Text, n: int, at: int) -> Option<Value> {
    match period_size(period) {
        Some(size) => Some(arithmetic(Operation::Add, Value::Time(at), Value::Duration(n * size))),
        None => match period_months(period) {
            Some(months) => Some(months_later(at, n * months)),
            None => None,
        },
    }
}

/// The number of the period a time is in. "Weeks start on Sunday", and the
/// epoch was a Thursday.
pub(in crate::kql) open spec fn period_of(period: Text, at: int) -> Option<int> {
    if period == "week"@ {
        Some((at / day() + 4) / 7)
    } else {
        match period_size(period) {
            Some(size) => Some(at / size),
            None => match period_months(period) {
                Some(months) => {
                    let (year, month, _) = date_of(at);
                    Some((year * 12 + month - 1) / months)
                },
                None => None,
            },
        }
    }
}

/// `datetime_part(part, t)`.
pub(in crate::kql) open spec fn part_of(part: Text, at: int) -> Option<int> {
    let (year, month, of_month) = date_of(at);
    let of_day = (at % day()) / second();
    let nanos = at % second();
    if part == "year"@ {
        Some(year)
    } else if part == "quarter"@ {
        Some((month + 2) / 3)
    } else if part == "month"@ {
        Some(month)
    } else if part == "day"@ {
        Some(of_month)
    } else if part == "dayofyear"@ {
        Some(at / day() - day_number(year, 1, 1) + 1)
    } else if part == "hour"@ {
        Some(of_day / 3600)
    } else if part == "minute"@ {
        Some((of_day / 60) % 60)
    } else if part == "second"@ {
        Some(of_day % 60)
    } else if part == "millisecond"@ {
        Some(nanos / 1_000_000)
    } else if part == "microsecond"@ {
        Some(nanos / 1_000)
    } else if part == "nanosecond"@ {
        Some(nanos)
    } else {
        None
    }
}

/// What `make` says of a time; of null null.
pub(in crate::kql) open spec fn of_time(t: Comes, make: spec_fn(int) -> Option<Value>) -> Comes {
    bind(
        t,
        |t: Value|
            match one(t) {
                Value::Time(at) => match make(at) {
                    Some(v) => just(v),
                    None => anything(),
                },
                Value::Missing => just(Value::Missing),
                _ => anything(),
            },
    )
}

/// `now(d)` and `ago(d)`: the time of the run with a length put to it or taken from it.
/// As measured, of a null that the row has null, and of one that the query writes the time
/// of the run itself.
pub(in crate::kql) open spec fn run_moved(
    now: int,
    op: Operation,
    d: Comes,
    c: Option<Value>,
) -> Comes {
    if c == Some(Value::Missing) {
        just(Value::Time(now))
    } else {
        mapped(d, |d: Value| arithmetic(op, Value::Time(now), d))
    }
}

/// The boundaries of a period between two times, those after the second and up to the first.
/// Of weeks a `real`, as measured: `tostring` of 2 weeks is "2.0" and a quarter of them 0.5
/// (`kql.json`). Kusto's analyser 12.4.1 types it as a `long`; the engine's answer wins.
pub(in crate::kql) open spec fn boundaries(period: Text, a: int, b: int) -> Option<Value> {
    let unit = fold(Case::Ascii, period);
    match (period_of(unit, a), period_of(unit, b)) {
        (Some(x), Some(y)) => Some(
            if unit == "week"@ {
                real_of(Value::Int(x - y))
            } else {
                Value::Int(x - y)
            },
        ),
        _ => None,
    }
}

/// `datetime_diff(period, a, b)` of two values.
pub(in crate::kql) open spec fn apart(period: Text, a: Value, b: Value) -> Comes {
    match one(a) {
        Value::Time(a) => of_time(just(b), |b: int| boundaries(period, a, b)),
        Value::Missing => just(Value::Missing),
        _ => anything(),
    }
}

/// `datetime_diff(period, a, b)`: the first less the second, by the boundaries between them.
/// Of two stops either: KQL has none, and a module reports the one of what it reads first.
pub(in crate::kql) open spec fn difference(a: Comes, b: Comes, period: Text) -> Comes {
    |r: Fate<Value>|
        exists|x: Fate<Value>, y: Fate<Value>| #[trigger]
            pair(a, b, x, y) && match (x, y) {
                (Ok(x), Ok(y)) => apart(period, x, y)(r),
                _ => r is Err && (r == x || r == y),
            }
}

/// `datetime_part(name, t)`, of a name in small letters.
pub(in crate::kql) open spec fn part(time: Comes, name: Text) -> Comes {
    of_time(
        time,
        |at: int|
            match part_of(name, at) {
                Some(k) => Some(Value::Int(k)),
                None => None,
            },
    )
}

/// Whether a time starts a bin of this width, where bins are counted from the year 1: it is
/// a whole number of widths from there. "`bin(t, 7d)` is the Monday."
pub(in crate::kql) open spec fn starts_a_bin(at: int, width: Value) -> bool {
    at == year_one() || (width matches Value::Duration(k) && k > 0 && (at - year_one()) % k == 0)
}

} // verus!
