//! What the text of a term, a phrase or a number says: its escapes, its
//! wildcards, and the signs that make it something else than a value.
//!
//! Verus: out of scope (rule 4): it reads the text of `rowan` nodes; what comes
//! out of it is what `crate::seal` lets through

use crate::form::Constant;

/// The pattern of a word of the `uax29` tokenizer of `specs/mir.md`, for a
/// `capture` of every word. It is the pattern of Datadog's table of examples:
/// `my.friend` and `version.2` are one word or two as the page says.
pub(super) const WORD: &str = r"(?:\w|(?<=[^\W\d_])[.:'’·](?=[^\W\d_])|(?<=\d)[.,;'’](?=\d))+";

/// A term or a phrase, read.
#[derive(Debug, Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each is one sign the text may hold, and any of them may be there"
)]
pub(super) struct Written {
    /// The value, escapes and quotes taken away; `*` and `?` as they are.
    pub text: String,
    /// The value as a `glob` pattern: a wildcard stays, a `*`, `?` or `\` that
    /// is literal is escaped.
    pub pattern: String,
    /// An unescaped `*` or `?` outside quotes.
    pub wild: bool,
    /// An unescaped `?` outside quotes.
    pub question: bool,
    /// Two `*` side by side.
    pub double: bool,
    /// Nothing but `*`.
    pub stars: bool,
    /// Where in `text` each unescaped `!` is, in bytes.
    pub bangs: Vec<usize>,
    /// An unescaped `~` or `^`.
    pub fuzzy: bool,
    /// An unescaped `:`.
    pub colon: bool,
    /// An unescaped `-` first.
    pub minus: bool,
    /// An unescaped `&&`.
    pub glued_and: bool,
}

/// Reads the text of a term, which may hold a phrase glued to it.
pub(super) fn written(source: &str) -> Written {
    let mut of = Written {
        minus: source.starts_with('-'),
        ..Written::default()
    };
    let mut chars = source.chars().peekable();
    let (mut quoted, mut others, mut stars) = (false, false, false);
    let (mut star_before, mut amp_before) = (false, false);
    while let Some(c) = chars.next() {
        let (mut star, mut amp) = (false, false);
        match c {
            '\\' => {
                let next = chars.next().unwrap_or('\\');
                of.literal(next);
                others = true;
            }
            '"' => {
                quoted = !quoted;
                others = true;
            }
            _ if quoted => of.literal(c),
            '*' => {
                of.text.push('*');
                of.pattern.push('*');
                of.wild = true;
                of.double |= star_before;
                (stars, star) = (true, true);
            }
            '?' => {
                of.text.push('?');
                of.pattern.push('?');
                (of.wild, of.question, others) = (true, true, true);
            }
            _ => {
                match c {
                    '!' => of.bangs.push(of.text.len()),
                    '~' | '^' => of.fuzzy = true,
                    ':' => of.colon = true,
                    '&' => {
                        of.glued_and |= amp_before;
                        amp = true;
                    }
                    _ => {}
                }
                of.literal(c);
                others = true;
            }
        }
        (star_before, amp_before) = (star, amp);
    }
    of.stars = stars && !others;
    of
}

impl Written {
    fn literal(&mut self, c: char) {
        self.text.push(c);
        if matches!(c, '*' | '?' | '\\') {
            self.pattern.push('\\');
        }
        self.pattern.push(c);
    }
}

/// The text of a field, a block or a bound, its escapes and quotes taken away.
pub(super) fn plain(source: &str) -> String {
    written(source).text
}

/// A number, as the query writes it.
#[derive(Clone, Copy)]
pub(super) enum Num {
    /// A whole one.
    Int(i64),
    /// Any other.
    Real(f64),
}

impl Num {
    pub(super) fn constant(self) -> Constant {
        match self {
            Self::Int(n) => Constant::Int(n),
            Self::Real(n) => Constant::Real(n),
        }
    }
}

/// What a comparison or a bound of a range compares with.
pub(super) enum Operand {
    /// A number.
    Number(Num),
    /// A number with a time unit, as written.
    Duration(String),
    /// Anything else.
    Other(String),
}

/// The units that Datadog's number syntax takes (`datadog-1.0`, "Number").
const UNITS: [&str; 12] = [
    "ns", "us", "µs", "ms", "s", "m", "min", "h", "d", "day", "days", "w",
];

/// Reads an operand: a number, with `-` before it or a unit after it, or text.
pub(super) fn operand(source: &str) -> Operand {
    let text = plain(source);
    let number = |of: &str| -> Option<Num> {
        let digits = of.strip_prefix('-').unwrap_or(of);
        let first = digits.bytes().next()?;
        if !first.is_ascii_digit()
            || !digits
                .bytes()
                .all(|b| b.is_ascii_digit() || matches!(b, b'.' | b'E' | b'-'))
        {
            return None;
        }
        if let Ok(whole) = of.parse::<i64>() {
            return Some(Num::Int(whole));
        }
        of.parse::<f64>()
            .ok()
            .filter(|real| real.is_finite())
            .map(Num::Real)
    };
    if let Some(of) = number(&text) {
        return Operand::Number(of);
    }
    let unit = UNITS
        .iter()
        .any(|unit| text.strip_suffix(unit).and_then(number).is_some());
    if unit {
        Operand::Duration(text)
    } else {
        Operand::Other(text)
    }
}

/// How many words the `uax29` tokenizer cuts a text into, as [`WORD`] does.
pub(super) fn words(text: &str) -> usize {
    let chars: Vec<char> = text.chars().collect();
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let letter = |c: char| word(c) && !c.is_numeric() && c != '_';
    let joins = |at: usize| {
        let (Some(&before), Some(&c), Some(&after)) = (
            at.checked_sub(1).and_then(|at| chars.get(at)),
            chars.get(at),
            chars.get(at.saturating_add(1)),
        ) else {
            return false;
        };
        (matches!(c, '.' | ':' | '\'' | '’' | '·') && letter(before) && letter(after))
            || (matches!(c, '.' | ',' | ';' | '\'' | '’')
                && before.is_numeric()
                && after.is_numeric())
    };
    let (mut count, mut inside) = (0, false);
    for (at, &c) in chars.iter().enumerate() {
        let here = word(c) || joins(at);
        count += usize::from(here && !inside);
        inside = here;
    }
    count
}

/// Whether a wildcard pattern stays within one word: with a letter for each
/// wildcard it is one word, and nothing of it is left over.
pub(super) fn one_word(segment: &str) -> bool {
    let filled: String = segment
        .chars()
        .map(|c| if matches!(c, '*' | '?') { 'a' } else { c })
        .filter(|&c| c != '\\')
        .collect();
    let edge = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || c == '_');
    words(&filled) == 1 && edge(filled.chars().next()) && edge(filled.chars().last())
}

/// A character of a pattern as a regular expression takes it literally.
pub(super) fn escaped(c: char, into: &mut String) {
    if c.is_ascii_punctuation() && c != '_' {
        into.push('\\');
    }
    into.push(c);
}

/// A `glob` pattern as a regular expression: `any` for `*`, `one` for `?`.
pub(super) fn regex(pattern: &str, any: &str, one: &str) -> String {
    let mut out = String::new();
    let mut chars = pattern.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => {
                if let Some(next) = chars.next() {
                    escaped(next, &mut out);
                }
            }
            '*' => out.push_str(any),
            '?' => out.push_str(one),
            c => escaped(c, &mut out),
        }
    }
    out
}
