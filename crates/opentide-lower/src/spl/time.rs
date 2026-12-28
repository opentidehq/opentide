//! Splunk's words for times: `-1d@d`, `now`, `1h`.

use super::Lowering;
use crate::form::{Constant, Duration, Term};

const DAY: i64 = 86_400;

/// A unit, as a length where it always has one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Unit {
    Seconds(i64),
    /// A day of the calendar, or seven.
    Days(i64),
    Month,
    Year,
}

// unproved(pending #5244)
fn unit(of: &str) -> Option<Unit> {
    Some(match of {
        "s" | "sec" | "secs" | "second" | "seconds" => Unit::Seconds(1),
        "m" | "min" | "mins" | "minute" | "minutes" => Unit::Seconds(60),
        "h" | "hr" | "hrs" | "hour" | "hours" => Unit::Seconds(3600),
        "d" | "day" | "days" => Unit::Days(1),
        "w" | "week" | "weeks" => Unit::Days(7),
        "mon" | "month" | "months" => Unit::Month,
        "y" | "yr" | "yrs" | "year" | "years" => Unit::Year,
        _ => return None,
    })
}

/// `15m`: how many, and of what.
// unproved(pending #5244)
fn amount(of: &str) -> Option<(i64, Unit)> {
    let digits = of.len() - of.trim_start_matches(|c: char| c.is_ascii_digit()).len();
    let (many, rest) = of.split_at(digits);
    let many = if many.is_empty() {
        1
    } else {
        many.parse().ok()?
    };
    Some((many, unit(&rest.to_lowercase())?))
}

/// A length of time: `15m`, `1d`, or a number of seconds. A day is of the
/// calendar, which the second value says.
// unproved(pending #5244)
pub(super) fn span(of: &str) -> Option<(Duration, bool)> {
    if let Ok(seconds) = of.parse::<i64>() {
        return (seconds > 0).then(|| (Duration::seconds(seconds), false));
    }
    if !of.starts_with(|c: char| c.is_ascii_digit()) {
        return None;
    }
    match amount(of)? {
        (n @ 1.., Unit::Seconds(each)) => Some((Duration::seconds(n.checked_mul(each)?), false)),
        (n @ 1.., Unit::Days(each)) => Some((
            Duration::seconds(n.checked_mul(each)?.checked_mul(DAY)?),
            true,
        )),
        _ => None,
    }
}

impl Lowering<'_> {
    /// The start of the day, the month or the year a time is in, where the user
    /// is.
    // unproved(pending #5244)
    pub(super) fn day(&self, of: Term, format: &str) -> Term {
        let text = self.zoned(Term::call("format_time", vec![of]).with("format", format));
        self.zoned(Term::call("parse_time", vec![text]).with("format", "%Y-%m-%d"))
    }

    /// A time so many away, and cut down: `-1d@d`. `None` for what this does
    /// not read.
    // unproved(pending #5244)
    pub(super) fn relative(&mut self, from: Term, modifier: &str) -> Option<Term> {
        let mut at = from;
        let mut rest = modifier.trim();
        if rest.is_empty() {
            return None;
        }
        while !rest.is_empty() {
            let (sign, after) = rest.split_at_checked(1)?;
            let end = after.find(['+', '-', '@']).unwrap_or(after.len());
            let (part, next) = after.split_at(end);
            rest = next;
            at = match sign {
                "@" => match unit(&part.to_lowercase())? {
                    Unit::Seconds(each) => {
                        Term::call("bin", vec![at]).with("width", Duration::seconds(each))
                    }
                    Unit::Days(1) => self.day(at, "%Y-%m-%d"),
                    Unit::Month => self.day(at, "%Y-%m-01"),
                    Unit::Year => self.day(at, "%Y-01-01"),
                    Unit::Days(_) => return None,
                },
                "+" | "-" => {
                    let length = match amount(part)? {
                        (n, Unit::Seconds(each)) => n.checked_mul(each)?,
                        (n, Unit::Days(each)) => {
                            if self.zone.as_deref() != Some("UTC") {
                                self.clocks();
                            }
                            n.checked_mul(each)?.checked_mul(DAY)?
                        }
                        _ => return None,
                    };
                    let length = Term::constant(Constant::Duration(Duration::seconds(length)));
                    let way = if sign == "-" { "subtract" } else { "add" };
                    Term::call(way, vec![at, length])
                }
                _ => return None,
            };
        }
        Some(at)
    }

    fn clocks(&mut self) {
        self.note(
            "clock changes",
            0,
            "A day of `-1d` is one of the calendar where the user is: 23 or 25 hours when the \
             clocks change in it (measured over New York's change of November 2026). The module \
             has 24.",
        );
    }

    /// The time `earliest=` or `latest=` gives.
    // unproved(pending #5244)
    pub(super) fn moment(&mut self, of: &str) -> Option<Term> {
        // With a sign and no unit, it is so many seconds from now.
        let signed = of.strip_prefix(['+', '-']);
        if signed.is_some_and(|n| !n.is_empty() && n.bytes().all(|c| c.is_ascii_digit())) {
            return self.relative(Term::now(), &format!("{of}s"));
        }
        if let Ok(seconds) = of.parse::<i64>() {
            // `earliest=1` is the usual way to write "from the start".
            return seconds
                .checked_mul(1_000_000_000)
                .map(|at| Term::constant(Constant::Time(at)));
        }
        match of {
            "now" | "now()" => Some(Term::now()),
            _ => self.relative(Term::now(), of),
        }
    }
}

/// So many seconds.
pub(super) fn length(seconds: i64) -> Term {
    Term::constant(Constant::Duration(Duration::seconds(seconds)))
}

/// A number of seconds as a length of time.
pub(super) fn lasting(of: Term) -> Term {
    Term::call("cast", vec![of])
        .with("to", "duration")
        .with("unit", "1s")
}

/// `strftime`'s format in the module's letters: `None` where it has a letter
/// the module does not, or one Splunk was not asked about.
// unproved(pending #5244)
pub(super) fn format(of: &str) -> Option<String> {
    let mut out = String::new();
    let mut rest = of;
    while let Some(at) = rest.find('%') {
        out.push_str(rest.get(..at)?);
        let after = rest.get(at + 1..)?;
        let (letters, taken) = [
            ("3N", "%3f"),
            ("6N", "%6f"),
            ("9N", "%9f"),
            ("3Q", "%3f"),
            ("6Q", "%6f"),
            ("9Q", "%9f"),
            ("N", "%9f"),
            ("Q", "%3f"),
            ("f", "%6f"),
            ("F", "%Y-%m-%d"),
            ("T", "%H:%M:%S"),
            ("Y", "%Y"),
            ("m", "%m"),
            ("d", "%d"),
            ("H", "%H"),
            ("I", "%I"),
            ("M", "%M"),
            ("S", "%S"),
            ("p", "%p"),
            ("y", "%y"),
            ("j", "%j"),
            ("a", "%a"),
            ("A", "%A"),
            ("b", "%b"),
            ("B", "%B"),
            ("z", "%z"),
            ("%", "%%"),
        ]
        .into_iter()
        .find(|(letters, _)| after.starts_with(letters))?;
        out.push_str(taken);
        rest = after.get(letters.len()..)?;
    }
    out.push_str(rest);
    // A format of no letters has no word in a module.
    if out.is_empty() {
        return None;
    }
    Some(out)
}
