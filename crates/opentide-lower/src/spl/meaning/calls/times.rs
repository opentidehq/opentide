//! The functions of times: `now`, `strftime` and `relative_time`.
//!
//! `time`, `strptime` and the other functions of times are boxes.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::plain as parts;
#[cfg(verus_keep_ghost)]
use super::super::terms::{Unit, moved, nanos, run, seconds_off, snapped, to_second, unit};
#[cfg(verus_keep_ghost)]
use super::super::values::{Made, Ty, as_text_of, written_text};
#[cfg(verus_keep_ghost)]
use super::super::{On, zone_of};
#[cfg(verus_keep_ghost)]
use super::{gone, items, made_number, made_text, many, nothing, several};
#[cfg(verus_keep_ghost)]
use opentide_semantics::dated::{format_time, is_format};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{cast, number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{civil, day_number, digits_value, fold, leading, read_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Fraction, Kind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::zone::shown_at;
use vstd::prelude::*;

verus! {

/// Whether a name is one of this file's.
pub open spec fn is_one(name: Text) -> bool {
    ||| name == "now"@
    ||| name == "strftime"@
    ||| name == "relative_time"@
}

/// A call of one of them.
pub(in crate::spl) open spec fn given(
    on: On,
    name: Text,
    args: Seq<Made>,
    written: Seq<parts::Expr>,
) -> Option<Made> {
    let n = args.len();
    if name == "now"@ && n == 0 {
        // Splunk: `now() % 1` is 0.
        Some(made_number(Value::Time(to_second(on.now))))
    } else if name == "strftime"@ && n == 2 {
        match written_text(written[1]) {
            Some(format) => dated(on, args[0], in_module(format)),
            None => None,
        }
    } else if name == "relative_time"@ && n == 2 {
        match written_text(written[1]) {
            Some(modifier) => shifted(on, args[0], modifier),
            None => None,
        }
    } else {
        None
    }
}

// ---- The time that is given
/// `-?digits`, and a point with digits or none behind it (Splunk: `5.`, `007` and
/// `-5` are times; ` 5`, `+5`, `.5`, `1e3` and `0x1F` are none).
pub open spec fn time_written(s: Text) -> bool {
    let body = if s.len() > 0 && s[0] == '-' {
        s.skip(1)
    } else {
        s
    };
    let digits = leading(body);
    let rest = body.skip(digits as int);
    digits > 0 && (rest.len() == 0 || rest[0] == '.' && leading(rest.skip(1)) == rest.len() - 1)
}

/// The nanoseconds of a time that is given: a time, a number, or a text that writes
/// one. None where it is a box, and inside it none where there is nothing.
pub open spec fn instant(of: Made) -> Option<Option<int>> {
    let seconds = if one(of.v) is Time {
        None
    } else if of.ty is Num {
        number(of.v)
    } else {
        match as_text_of(of) {
            Some(s) if time_written(s) => read_number(s),
            _ => None,
        }
    };
    match one(of.v) {
        Value::Time(at) => Some(Some(at)),
        _ => match seconds {
            Some(x) => match cast(x, Kind::Time, Some(nanos()), Fraction::Cut) {
                Value::Time(at) => Some(Some(at)),
                // Further than a module's times go.
                _ => None,
            },
            None => Some(None),
        },
    }
}

// ---- strftime
/// A format in the module's letters: Splunk's `%3N`, `%Q` and `%3Q` are the three
/// digits of a second, `%6N` and `%6Q` six, and `%9N`, `%9Q` and `%9f` six and three
/// zeros, since Splunk has microseconds.
pub open spec fn in_module(format: Text) -> Text
    decreases format.len(),
{
    let s = format;
    if s.len() == 0 {
        s
    } else if s[0] != '%' || s.len() == 1 {
        seq![s[0]] + in_module(s.skip(1))
    } else if s[1] == 'Q' {
        "%3f"@ + in_module(s.skip(2))
    } else if s.len() >= 3 && s[1] == '3' && (s[2] == 'N' || s[2] == 'Q') {
        "%3f"@ + in_module(s.skip(3))
    } else if s.len() >= 3 && s[1] == '6' && (s[2] == 'N' || s[2] == 'Q') {
        "%6f"@ + in_module(s.skip(3))
    } else if s.len() >= 3 && s[1] == '9' && (s[2] == 'N' || s[2] == 'Q' || s[2] == 'f') {
        "%6f000"@ + in_module(s.skip(3))
    } else {
        s.take(2) + in_module(s.skip(2))
    }
}

/// The text of a time, or none where there is nothing to write.
pub open spec fn date_text(on: On, of: Made, format: Text) -> Option<Value> {
    match instant(of) {
        Some(Some(at)) => Some(Value::Str(format_time(format, zone_of(on), at))),
        _ => None,
    }
}

/// The texts of those values of a list that are times.
pub open spec fn date_texts(on: On, values: Seq<Value>, format: Text) -> Seq<Value>
    decreases values.len(),
{
    if values.len() == 0 {
        Seq::empty()
    } else {
        let rest = date_texts(on, values.skip(1), format);
        match date_text(on, Made { v: values[0], ty: Ty::Field }, format) {
            Some(t) => seq![t] + rest,
            None => rest,
        }
    }
}

/// `strftime(x, format)`, in the zone of the user; of each value of a list, without
/// those that are no time. "A letter that this does not know is a box."
pub open spec fn dated(on: On, of: Made, format: Text) -> Option<Made> {
    if !is_format(format) {
        None
    } else if gone(of) {
        Some(nothing(Ty::Str))
    } else if several(of) {
        if exists|i: int|
            0 <= i < items(of).len() && instant(
                Made { v: #[trigger] items(of)[i], ty: Ty::Field },
            ) is None {
            None
        } else {
            Some(many(date_texts(on, items(of), format), Ty::Str))
        }
    } else {
        match instant(of) {
            Some(Some(at)) => Some(made_text(format_time(format, zone_of(on), at))),
            Some(None) => Some(nothing(Ty::Str)),
            None => None,
        }
    }
}

// ---- relative_time
/// The same date and time of day so many years on, where the user is. The 29th of
/// February is the 1st of March in a year without it.
pub open spec fn years_on(on: On, at: int, many: int) -> int {
    let c = civil(zone_of(on), at);
    let day = day_number(c.year + many, c.month, c.day);
    shown_at(zone_of(on), day * 86400 + c.second) * nanos() + c.nano
}

/// The names that snap: in one number, a plural gives nothing, and weeks and
/// quarters are a box.
pub open spec fn snaps(name: Text) -> bool {
    let s = fold(Case::Ascii, name);
    ||| s == "s"@
    ||| s == "sec"@
    ||| s == "second"@
    ||| s == "m"@
    ||| s == "min"@
    ||| s == "minute"@
    ||| s == "h"@
    ||| s == "hr"@
    ||| s == "hour"@
    ||| s == "d"@
    ||| s == "day"@
    ||| s == "mon"@
    ||| s == "month"@
    ||| s == "y"@
    ||| s == "yr"@
    ||| s == "year"@
}

/// Whether a time on the way is one that is said here.
pub open spec fn near(at: int) -> bool {
    -0x8000_0000 * nanos() < at < 0x1_0000_0000 * nanos()
}

/// A modifier's moves and snaps, one after another from `at`; none where it is a box.
pub open spec fn modified(on: On, s: Text, at: int) -> Option<int>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(at)
    } else if s[0] == '+' || s[0] == '-' {
        let body = s.skip(1);
        let digits = leading(body) as int;
        let many: int = if digits == 0 {
            1
        } else {
            digits_value(body.take(digits)) as int
        };
        let length = run(body.skip(digits)) as int;
        let name = body.skip(digits).take(length);
        let rest = body.skip(digits + length);
        let signed = if s[0] == '-' {
            -many
        } else {
            many
        };
        let next = match unit(name) {
            // A year is twelve months; months alone are a box, as `moved` says.
            Some(Unit::Months(size)) if size == 12 => Some(years_on(on, at, signed)),
            Some(by) => moved(on, at, by, signed),
            None => None,
        };
        match next {
            Some(next) if near(next) && rest.len() < s.len() => modified(on, rest, next),
            _ => None,
        }
    } else if s[0] == '@' {
        let body = s.skip(1);
        let length = run(body) as int;
        let name = body.take(length);
        let rest = body.skip(length);
        let next = if snaps(name) {
            snapped(zone_of(on), at, name)
        } else {
            None
        };
        match next {
            Some(next) if near(next) && rest.len() < s.len() => modified(on, rest, next),
            _ => None,
        }
    } else {
        None
    }
}

/// `relative_time(x, modifier)`: "the time cut to a second, moved and cut down as the
/// modifier says". Its text in Splunk has six digits after the point, a known
/// difference ([`values`](super::super::values)). A number of seconds with a sign moves by them. Nothing for a time
/// that is 2^31 seconds or later, and for a result before 1970 or from 2^31 on.
pub open spec fn shifted(on: On, of: Made, modifier: Text) -> Option<Made> {
    if gone(of) {
        Some(nothing(Ty::Num))
    } else if several(of) || modifier.len() == 0 {
        None
    } else {
        let end = 0x8000_0000 * nanos();
        match instant(of) {
            Some(Some(at)) => if at >= end {
                Some(nothing(Ty::Num))
            } else {
                let from = to_second(at);
                let to = match seconds_off(modifier) {
                    Some(n) => Some(from + n * nanos()),
                    None => modified(on, modifier, from),
                };
                match to {
                    Some(to) => Some(
                        if 0 <= to < end {
                            made_number(Value::Time(to))
                        } else {
                            nothing(Ty::Num)
                        },
                    ),
                    None => None,
                }
            },
            Some(None) => Some(nothing(Ty::Num)),
            None => None,
        }
    }
}

} // verus!
