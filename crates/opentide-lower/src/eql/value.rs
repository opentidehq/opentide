//! The literals of EQL, as what each stands for beside a field of a type.
//!
//! Verus: out of scope (rule 3): formats, each with the tests below

use crate::esql::value::{DAY, Ty, address, instant, network, versioned};
use crate::form::{Constant, Duration, Term};

/// A literal the query writes.
#[derive(Debug, Clone, PartialEq)]
pub enum Literal {
    /// `null`.
    Null,
    /// A text.
    Text(String),
    /// A whole number.
    Int(i64),
    /// Any other number, and its text.
    Real(f64, String),
    /// `true` or `false`.
    Bool(bool),
}

/// What a literal may stand for.
pub enum Reading {
    /// A value of the field's type.
    Value(Term),
    /// Every address of a network, or the one it is.
    Network(String),
    /// Every time from one to another, that one left out.
    Span(i64, i64),
    /// The time of the run, moved.
    Moment(Term),
    /// A version, whose order no node has.
    Version,
    /// Something Elasticsearch reads and this lowering does not.
    Unread,
}

impl Literal {
    /// It as a value of its own type.
    pub fn term(&self) -> Term {
        Term::constant(match self {
            Self::Null => Constant::Missing,
            Self::Text(text) => Constant::Text(text.clone()),
            Self::Int(n) => Constant::Int(*n),
            Self::Real(x, _) => Constant::Real(*x),
            Self::Bool(is) => Constant::Bool(*is),
        })
    }

    /// Its type.
    pub const fn ty(&self) -> Ty {
        match self {
            Self::Null => Ty::Null,
            Self::Text(_) => Ty::Text,
            Self::Int(_) => Ty::Long,
            Self::Real(..) => Ty::Double,
            Self::Bool(_) => Ty::Bool,
        }
    }

    /// What it stands for beside a field of a type: Elasticsearch gives the text
    /// of a literal to the field, which reads it as one of its own values.
    pub fn beside(&self, ty: Ty) -> Vec<Reading> {
        let says = match self {
            Self::Null => return Vec::new(),
            Self::Text(text) | Self::Real(_, text) => text.clone(),
            Self::Int(n) => n.to_string(),
            Self::Bool(is) => is.to_string(),
        };
        let text = || Reading::Value(Term::text(&says));
        match ty {
            Ty::Text => vec![text()],
            Ty::Int | Ty::Long | Ty::Double => match self {
                Self::Text(_) => number(&says).map_or_else(|| vec![Reading::Unread], |n| vec![n]),
                _ => vec![Reading::Value(self.term())],
            },
            Ty::Bool => says.parse().map_or_else(
                |_| vec![Reading::Unread],
                |is| vec![Reading::Value(Term::constant(Constant::Bool(is)))],
            ),
            Ty::Time => match self {
                Self::Int(ms) => vec![ms.checked_mul(1_000_000).map_or(Reading::Unread, |at| {
                    Reading::Span(at, at.saturating_add(1_000_000))
                })],
                _ => vec![time(&says).unwrap_or(Reading::Unread)],
            },
            Ty::Ip => vec![if network(&says) || address(&says).is_some() {
                Reading::Network(says)
            } else {
                Reading::Unread
            }],
            Ty::Unknown => {
                let mut all = vec![text()];
                match self {
                    Self::Text(_) => {
                        all.extend(number(&says));
                        all.extend(boolean(&says));
                        // A year alone is far more often a number.
                        if says.contains(['-', '/']) || says == "now" {
                            all.extend(time(&says));
                        }
                        if network(&says) || address(&says).is_some() {
                            all.push(Reading::Network(says.clone()));
                        }
                        if says.contains('.') && versioned(&says) {
                            all.push(Reading::Version);
                        }
                    }
                    _ => all.push(Reading::Value(self.term())),
                }
                // A number is milliseconds beside a date. One before 1973 is far
                // more often a number.
                if let Self::Int(ms @ 100_000_000_000..) = self
                    && let Some(at) = ms.checked_mul(1_000_000)
                {
                    all.push(Reading::Span(at, at.saturating_add(1_000_000)));
                }
                all
            }
            Ty::Version => vec![text(), Reading::Version],
            _ => vec![Reading::Value(self.term())],
        }
    }
}

fn boolean(says: &str) -> Option<Reading> {
    says.parse()
        .ok()
        .map(|is| Reading::Value(Term::constant(Constant::Bool(is))))
}

/// The number a text is.
fn number(says: &str) -> Option<Reading> {
    let digits = says.strip_prefix('-').unwrap_or(says);
    if !digits.starts_with(|c: char| c.is_ascii_digit())
        || !digits.bytes().all(|b| b.is_ascii_digit() || b == b'.')
    {
        return None;
    }
    let of = match says.parse() {
        Ok(n) => Constant::Int(n),
        Err(_) => Constant::Real(says.parse().ok()?),
    };
    Some(Reading::Value(Term::constant(of)))
}

/// The times a text stands for: a date is all of its day, a month its first, and
/// a minute all of its seconds.
fn time(says: &str) -> Option<Reading> {
    if let Some(rest) = says.strip_prefix("now") {
        return moment(rest).map(Reading::Moment);
    }
    let from = instant(says)?;
    let (_, clock) = says.split_once('T').unwrap_or((says, ""));
    let clock = clock.split(['Z', '+', '-']).next().unwrap_or_default();
    let to = if clock.is_empty() {
        // A year or a month alone is its first day.
        from.checked_add(DAY)?
    } else {
        let width = match clock.split_once(['.', ',']) {
            Some((_, fraction)) if fraction.len() == 3 => 1_000_000,
            // How it rounds a fraction of other digits is not known.
            Some(_) => return None,
            None => match clock.matches(':').count() {
                0 => DAY / 24,
                1 => 60_000_000_000,
                _ => 1_000_000_000,
            },
        };
        from.checked_add(width)?
    };
    Some(Reading::Span(from, to))
}

/// `now-5m`, after its `now`. Months, years and rounding (`now/d`) follow a
/// calendar and are not read.
fn moment(rest: &str) -> Option<Term> {
    if rest.is_empty() {
        return Some(Term::now());
    }
    let back = match rest.get(..1)? {
        "-" => true,
        "+" => false,
        _ => return None,
    };
    let (count, unit) = rest
        .get(1..rest.len().checked_sub(1)?)
        .zip(rest.get(rest.len() - 1..))?;
    let unit = match unit {
        "s" => 1_000_000_000,
        "m" => 60_000_000_000,
        "h" | "H" => DAY / 24,
        "d" => DAY,
        "w" => DAY * 7,
        _ => return None,
    };
    let count: i64 = count
        .bytes()
        .all(|b| b.is_ascii_digit())
        .then(|| count.parse().ok())
        .flatten()?;
    let length = Term::constant(Constant::Duration(Duration(count.checked_mul(unit)?)));
    let call = if back { "subtract" } else { "add" };
    Some(Term::call(call, vec![Term::now(), length]))
}

/// A pattern of `:` or `like`, where every `\` is one of the text.
pub fn glob(pattern: &str) -> String {
    pattern.replace('\\', r"\\")
}

/// Whether a pattern has a wildcard.
pub fn wild(pattern: &str) -> bool {
    pattern.contains(['*', '?'])
}

/// A pattern as the regular expression a script makes of it. Its wildcards take
/// no end of a line.
pub fn expression(pattern: &str) -> String {
    const ANY: &str = "[^\\n\\r\u{85}\u{2028}\u{2029}]";
    let mut out = String::new();
    for c in pattern.chars() {
        match c {
            '*' => out.push_str(&format!("{ANY}*")),
            '?' => out.push_str(ANY),
            c => quoted(&mut out, c),
        }
    }
    out
}

/// A text as a regular expression of itself.
pub fn literally(text: &str) -> String {
    let mut out = String::new();
    text.chars().for_each(|c| quoted(&mut out, c));
    out
}

fn quoted(out: &mut String, c: char) {
    if c.is_ascii_punctuation() {
        out.push('\\');
    }
    out.push(c);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn length(says: &str) -> Option<i64> {
        match time(says)? {
            Reading::Span(from, to) => Some((to - from) / 1_000_000),
            _ => None,
        }
    }

    #[test]
    fn a_date_is_all_of_a_day_and_a_time_all_of_what_it_leaves_out() {
        assert_eq!(length("2024"), Some(86_400_000));
        assert_eq!(length("2024-02"), Some(86_400_000));
        assert_eq!(length("2024-03-06"), Some(86_400_000));
        assert_eq!(length("2024-03-06T10"), Some(3_600_000));
        assert_eq!(length("2024-03-06T10:17"), Some(60_000));
        assert_eq!(length("2024-03-06T10:17:36Z"), Some(1_000));
        assert_eq!(length("2024-03-06T10:17:36.123+01:00"), Some(1));
        assert_eq!(length("2024-03-06T10:17:36.1"), None);
        assert_eq!(length("yesterday"), None);
    }

    #[test]
    fn a_moment_has_one_fixed_length() {
        for read in ["", "-5m", "+1d", "-2w"] {
            assert!(moment(read).is_some(), "{read}");
        }
        for not in ["-1M", "/d", "-1d/d", "-m", "5m", "-"] {
            assert!(moment(not).is_none(), "{not}");
        }
    }

    #[test]
    fn a_pattern_is_quoted_but_for_its_wildcards() {
        assert_eq!(glob(r"a\*"), r"a\\*");
        assert_eq!(literally("a.b*"), r"a\.b\*");
        assert!(expression("a?.").starts_with("a[^"));
        assert!(expression("a?.").ends_with(r"]\."));
    }

    #[test]
    fn a_number_is_digits() {
        assert!(number("4624").is_some() && number("-1.5").is_some());
        assert!(number("1e3").is_none() && number("nan").is_none() && number("0x1").is_none());
    }
}
