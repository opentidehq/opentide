//! What the text of a term, a phrase or a number says: its escapes, its
//! wildcards, and the signs that make it something else than a value.
//!
//! Verus: out of scope (rule 4): it reads the text of `rowan` nodes; what comes
//! out of it is what `crate::seal` lets through

use crate::form::Constant;

/// The pattern of a word of the `uax29` tokenizer of `specs/mir.md`, for a
/// `capture` of every word. It is the pattern of Datadog's table of examples:
/// `my.friend` and `version.2` are one word or two as the page says. `\w` is
/// ASCII's in the dialect, so letters and digits are named by category.
pub(super) const WORD: &str = r"(?:[\p{L}\p{M}\p{N}_]|(?<=[\p{L}\p{M}])[.:'’·](?=[\p{L}\p{M}])|(?<=\p{Nd})[.,;'’](?=\p{Nd}))+";

/// A term or a phrase, read.
#[derive(Debug, Default, Clone)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each is one sign the text may hold, and any of them may be there"
)]
pub(super) struct Written {
    /// As the query writes it.
    source: String,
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
    /// Where in the source each unescaped `!` is, in bytes.
    pub bangs: Vec<usize>,
    /// The source with a `\` before each quote, where a phrase is glued to other
    /// text: what the term says if the quotes are characters of it.
    pub kept: Option<String>,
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
        source: source.to_owned(),
        minus: source.starts_with('-'),
        ..Written::default()
    };
    let mut chars = source.char_indices();
    let mut kept = String::new();
    let mut marks = 0_usize;
    let (mut quoted, mut others, mut stars) = (false, false, false);
    let (mut star_before, mut amp_before) = (false, false);
    while let Some((at, c)) = chars.next() {
        let (mut star, mut amp) = (false, false);
        if c == '"' {
            kept.push('\\');
            marks = marks.saturating_add(1);
        }
        kept.push(c);
        match c {
            '\\' => {
                let next = chars.next().map_or('\\', |(_, next)| next);
                kept.push(next);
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
                    '!' => of.bangs.push(at),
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
    // A phrase alone starts and ends the source, with no quote in between.
    let alone = marks == 2 && source.starts_with('"') && source.ends_with('"');
    of.kept = (marks > 0 && !alone).then_some(kept);
    of
}

impl Written {
    /// The same term with the quotes glued to it as characters of it.
    pub(super) fn with_quotes(&self) -> Self {
        written(self.kept.as_ref().unwrap_or(&self.source))
    }

    /// The same term with the quotes glued to it taken as what groups it.
    pub(super) fn without_quotes(&self) -> Self {
        Self {
            kept: None,
            ..self.clone()
        }
    }

    fn literal(&mut self, c: char) {
        self.text.push(c);
        if matches!(c, '*' | '?' | '\\') {
            self.pattern.push('\\');
        }
        self.pattern.push(c);
    }
}

/// What is before and after the one unescaped `!` of a term. Each is read from
/// the source again, so that its escapes stay what they are.
pub(super) fn around_bang(of: &Written) -> Option<(Written, Written)> {
    let [at] = of.bangs.as_slice() else {
        return None;
    };
    let value = of.source.get(..*at)?;
    let rest = of.source.get(at.saturating_add(1)..)?;
    (!value.is_empty() && !rest.is_empty()).then(|| (written(value), written(rest)))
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
    /// A number with a time unit, as written, and in nanoseconds.
    Duration(String, Num, i64),
    /// Anything else.
    Other(String),
}

/// The units that Datadog's number syntax takes (`datadog-1.0`, "Number"), each
/// in nanoseconds. A unit that ends as another one does is before it.
const UNITS: [(&str, i64); 12] = [
    ("ns", 1),
    ("us", 1_000),
    ("µs", 1_000),
    ("ms", 1_000_000),
    ("s", 1_000_000_000),
    ("min", 60_000_000_000),
    ("m", 60_000_000_000),
    ("h", 3_600_000_000_000),
    ("days", 86_400_000_000_000),
    ("day", 86_400_000_000_000),
    ("d", 86_400_000_000_000),
    ("w", 604_800_000_000_000),
];

/// The units of a measure of time on Datadog's facets page, in nanoseconds:
/// nanosecond, microsecond, millisecond, second, minute, hour, day, week.
pub(super) const MEASURES: [i64; 8] = [
    1,
    1_000,
    1_000_000,
    1_000_000_000,
    60_000_000_000,
    3_600_000_000_000,
    86_400_000_000_000,
    604_800_000_000_000,
];

/// A number of one unit in another one, each in nanoseconds.
pub(super) fn in_measure(of: Num, unit: i64, measure: i64) -> Num {
    if let Num::Int(n) = of {
        let all = i128::from(n) * i128::from(unit);
        if all % i128::from(measure) == 0
            && let Ok(whole) = i64::try_from(all / i128::from(measure))
        {
            return Num::Int(whole);
        }
    }
    #[expect(
        clippy::cast_precision_loss,
        reason = "a measure that is not a whole number is a double"
    )]
    let (n, unit, measure) = (
        match of {
            Num::Int(n) => n as f64,
            Num::Real(n) => n,
        },
        unit as f64,
        measure as f64,
    );
    Num::Real(n * unit / measure)
}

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
        .find_map(|(name, unit)| Some((text.strip_suffix(name).and_then(number)?, *unit)));
    match unit {
        Some((n, unit)) => Operand::Duration(text, n, unit),
        None => Operand::Other(text),
    }
}

/// Which characters of a text are in a word of the `uax29` tokenizer, as
/// [`WORD`] has it, but for the marks that are no letters.
fn in_words(chars: &[char]) -> Vec<bool> {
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
    chars
        .iter()
        .enumerate()
        .map(|(at, &c)| word(c) || joins(at))
        .collect()
}

/// How many words the `uax29` tokenizer cuts a text into.
pub(super) fn words(text: &str) -> usize {
    let chars: Vec<char> = text.chars().collect();
    let mut inside = false;
    let mut count = 0_usize;
    for here in in_words(&chars) {
        count = count.saturating_add(usize::from(here && !inside));
        inside = here;
    }
    count
}

/// The words of a `glob` pattern, each a pattern, a wildcard being a letter of
/// its word; and whether that is all there is to it: one word, and nothing
/// that separates words.
pub(super) fn pieces(pattern: &str) -> (Vec<String>, bool) {
    // Each character, and how a pattern writes it.
    let (mut chars, mut written) = (Vec::new(), Vec::new());
    let mut left = pattern.chars();
    while let Some(c) = left.next() {
        match c {
            '\\' => {
                let next = left.next().unwrap_or('\\');
                chars.push(next);
                written.push(format!("\\{next}"));
            }
            '*' | '?' => {
                chars.push('a');
                written.push(c.to_string());
            }
            c => {
                chars.push(c);
                written.push(c.to_string());
            }
        }
    }
    let inside = in_words(&chars);
    let whole = !inside.is_empty() && inside.iter().all(|here| *here);
    let mut pieces: Vec<String> = Vec::new();
    let mut before = false;
    for (here, c) in inside.into_iter().zip(written) {
        if here {
            match pieces.last_mut() {
                Some(piece) if before => piece.push_str(&c),
                _ => pieces.push(c),
            }
        }
        before = here;
    }
    (pieces, whole)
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
