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
    /// A time after every one a module can write, or before.
    Beyond(bool),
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
                        if dated(&says) {
                            all.push(time(&says).unwrap_or(Reading::Unread));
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
    let digits = |part: &str| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit());
    let unsigned = |part: &'_ str| part.strip_prefix(['-', '+']).unwrap_or(part).to_owned();
    let (of, power) = says.split_once(['e', 'E']).unwrap_or((says, "0"));
    let of = unsigned(of);
    // Java reads `7.` and `.5` too.
    let (whole, part) = of.split_once('.').unwrap_or((&of, ""));
    let mantissa = format!("{whole}{part}");
    if !digits(&mantissa) || !digits(&unsigned(power)) {
        return None;
    }
    let of = match says.parse() {
        Ok(n) => Constant::Int(n),
        Err(_) => Constant::Real(says.parse().ok().filter(|x: &f64| x.is_finite())?),
    };
    Some(Reading::Value(Term::constant(of)))
}

/// Whether a text looks like a date, also one this lowering does not read. A year
/// alone is far more often a number.
fn dated(says: &str) -> bool {
    if let Some(rest) = says.strip_prefix("now") {
        return rest.is_empty() || rest.starts_with(['-', '+', '/', '|']);
    }
    let year = says.bytes().take_while(u8::is_ascii_digit).count();
    let rest = says.get(year..).unwrap_or_default();
    let month = rest.strip_prefix('-').and_then(|rest| rest.get(..2));
    year == 4
        && (rest.starts_with("||")
            || month.is_some_and(|m| m.bytes().all(|b| b.is_ascii_digit()))
                && rest
                    .get(3..)
                    .is_some_and(|r| r.is_empty() || r.starts_with(['-', '|'])))
}

/// The times a text stands for: a date is all of its day, a month its first, and
/// a minute all of its seconds. A fraction is cut to its milliseconds.
fn time(says: &str) -> Option<Reading> {
    if let Some(rest) = says.strip_prefix("now") {
        return moment(rest).map(Reading::Moment);
    }
    let Some(from) = instant(says) else {
        return beyond(says);
    };
    let (_, clock) = says.split_once('T').unwrap_or((says, ""));
    let clock = clock.split(['Z', '+', '-']).next().unwrap_or_default();
    let width = if clock.is_empty() {
        // A year or a month alone is its first day.
        DAY
    } else if clock.contains(['.', ',']) {
        1_000_000
    } else {
        match clock.matches(':').count() {
            0 => DAY / 24,
            1 => 60_000_000_000,
            _ => 1_000_000_000,
        }
    };
    let from = from.checked_sub(from.rem_euclid(1_000_000))?;
    Some(Reading::Span(from, from.checked_add(width)?))
}

/// A date of a year that a module can write no time of.
fn beyond(says: &str) -> Option<Reading> {
    let (year, rest) = says.split_at_checked(4)?;
    let year: i64 = year.parse().ok()?;
    instant(&format!("2024{rest}"))?;
    match year {
        2262.. => Some(Reading::Beyond(true)),
        ..=1677 => Some(Reading::Beyond(false)),
        _ => None,
    }
}

/// `now-5m-30s`, after its `now`. Months, years and rounding (`now/d`) follow a
/// calendar and are not read.
fn moment(says: &str) -> Option<Term> {
    let mut at = Term::now();
    let mut rest = says;
    while !rest.is_empty() {
        let call = match rest.get(..1)? {
            "-" => "subtract",
            "+" => "add",
            _ => return None,
        };
        let step = rest.get(1..)?;
        let digits = step.bytes().take_while(u8::is_ascii_digit).count();
        let count: i64 = step.get(..digits)?.parse().ok()?;
        let unit = match step.get(digits..=digits)? {
            "s" => 1_000_000_000,
            "m" => 60_000_000_000,
            "h" | "H" => DAY / 24,
            "d" => DAY,
            "w" => DAY * 7,
            _ => return None,
        };
        let length = Constant::Duration(Duration(count.checked_mul(unit)?));
        at = Term::call(call, vec![at, Term::constant(length)]);
        rest = step.get(digits + 1..)?;
    }
    Some(at)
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

/// A regular expression that ignores the case of its letters one by one, written
/// out: the index does so for a letter and not for a range of them. `None` where
/// that is the same, since each range has both cases.
pub fn letters_folded(pattern: &str) -> Option<String> {
    let (out, differs) = spelled(pattern);
    differs.then_some(out)
}

/// A pattern with both cases of each letter, and whether a range has only one.
fn spelled(pattern: &str) -> (String, bool) {
    let mut out = String::new();
    let mut chars = pattern.chars().peekable();
    // The ranges of the class it is in.
    let mut class: Option<Vec<(char, char)>> = None;
    let (mut within_quotes, mut differs) = (false, false);
    let both = |out: &mut String, c: char| {
        out.extend([c.to_ascii_lowercase(), c.to_ascii_uppercase()]);
    };
    while let Some(c) = chars.next() {
        match (c, &mut class) {
            ('"', None) => within_quotes = !within_quotes,
            (c, None) if within_quotes && !c.is_ascii_alphabetic() => quoted(&mut out, c),
            ('\\', _) => {
                out.push(c);
                out.extend(chars.next());
            }
            ('[', None) => {
                class = Some(Vec::new());
                out.push(c);
                out.extend(chars.next_if_eq(&'^'));
            }
            (']', Some(ranges)) => {
                let other = |c: char| {
                    if c.is_ascii_lowercase() {
                        c.to_ascii_uppercase()
                    } else {
                        c.to_ascii_lowercase()
                    }
                };
                differs |= ranges.iter().any(|(low, high)| {
                    low.is_ascii_alphabetic()
                        && high.is_ascii_alphabetic()
                        && !ranges.contains(&(other(*low), other(*high)))
                });
                class = None;
                out.push(c);
            }
            (c, Some(ranges)) => {
                let mut ahead = chars.clone();
                if ahead.next() == Some('-')
                    && let Some(high) = ahead.next().filter(|c| !matches!(c, ']' | '\\'))
                {
                    ranges.push((c, high));
                    out.extend([c, '-', high]);
                    chars = ahead;
                } else if c.is_ascii_alphabetic() {
                    both(&mut out, c);
                } else {
                    out.push(c);
                }
            }
            (c, None) if c.is_ascii_alphabetic() => {
                out.push('[');
                both(&mut out, c);
                out.push(']');
            }
            (c, None) => out.push(c),
        }
    }
    (out, differs)
}

/// The same where no range differs, for a pattern beside one where some does.
pub fn in_both_cases(pattern: &str) -> String {
    spelled(pattern).0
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
        assert_eq!(length("2024-03-06T10:17:36.1"), Some(1));
        assert_eq!(length("2024-03-06T10:17:36.1239"), Some(1));
        assert_eq!(length("yesterday"), None);
    }

    #[test]
    fn a_moment_has_one_fixed_length() {
        for read in ["", "-5m", "+1d", "-2w", "-1h-5m"] {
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
        for read in ["4624", "-1.5", "+7", "1e3", "2.5E-1", "1.", ".5"] {
            assert!(number(read).is_some(), "{read}");
        }
        for not in ["", ".", "nan", "0x1", "1e", "1.2.3", "--1", "inf", "1e400"] {
            assert!(number(not).is_none(), "{not}");
        }
    }

    #[test]
    fn a_text_that_looks_like_a_date_is_never_dropped() {
        for like in [
            "now",
            "now/d",
            "now-1M",
            "now+1d",
            "2024-03",
            "2024-03-06||+1d",
            "2024||/y",
        ] {
            assert!(dated(like), "{like}");
        }
        for not in ["nowhere", "2024", "2024-abc", "10-20", "2024-031", "4624"] {
            assert!(!dated(not), "{not}");
        }
        assert!(matches!(time("9999-12-31"), Some(Reading::Beyond(true))));
        assert!(matches!(
            time("1500-01-01T10:00:00Z"),
            Some(Reading::Beyond(false))
        ));
        assert!(time("9999-13-31").is_none());
    }

    #[test]
    fn letters_fold_and_ranges_do_not() {
        assert_eq!(letters_folded("[a-z]b1").as_deref(), Some("[a-z][bB]1"));
        assert_eq!(
            letters_folded(r"[^x-zq]\w\.").as_deref(),
            Some(r"[^x-zqQ]\w\.")
        );
        assert_eq!(
            letters_folded(r#""a.b"[c-d]"#).as_deref(),
            Some(r"[aA]\.[bB][c-d]")
        );
        // Every letter of these folds as the node says.
        for same in ["abc", "[abc]", "[a-zA-Z0-9]", "[0-9]x", r"[\w-]a"] {
            assert_eq!(letters_folded(same), None, "{same}");
        }
    }
}
