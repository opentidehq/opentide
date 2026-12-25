//! The functions that write text: `format()` and `formatTime()`.
//!
//! `None` is a call this crate does not lower as written, as in `values`.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees

use opentide_core::ByteSpan;

use crate::form::{Constant, Op, Predicate, Term, Value as _, list, object, text};
use crate::words::Truth;

use super::args::Call;
use super::expr::Ty;
use super::values::{TIMESTAMP, simple};
use super::{Columns, Lowerer};

/// The greatest number that `formatTime()` takes for seconds.
const LAST_SECONDS: i64 = 100_000_000_000;

/// One `%` of a format.
struct Specifier {
    /// Which field, from 0, where it says so.
    index: Option<usize>,
    flags: String,
    width: Option<u32>,
    precision: Option<u32>,
    /// What stands before the type: `h`, `l`.
    length: String,
    kind: char,
}

/// The characters at the start that meet a test, and the text after them.
fn leading(of: &str, meets: impl Fn(char) -> bool) -> (&str, &str) {
    let end = of.find(|c| !meets(c)).unwrap_or(of.len());
    of.split_at_checked(end).unwrap_or((of, ""))
}

/// Reads what follows a `%`, and gives the text after it.
fn specifier(of: &str) -> Option<(Specifier, &str)> {
    let digit = |c: char| c.is_ascii_digit();
    let (number, after) = leading(of, digit);
    let (index, rest) = match after.strip_prefix('$') {
        Some(after) => (Some(number.parse::<usize>().ok()?.checked_sub(1)?), after),
        None => (None, of),
    };
    let (flags, rest) = leading(rest, |c| matches!(c, '-' | '+' | ' ' | '#' | '0' | ','));
    let (width, rest) = leading(rest, digit);
    let width = match width {
        "" => None,
        n => Some(n.parse().ok()?),
    };
    let (precision, rest) = match rest.strip_prefix('.') {
        Some(after) => {
            let (number, after) = leading(after, digit);
            // A bare point is a precision of 0.
            let number = if number.is_empty() { "0" } else { number };
            (Some(number.parse().ok()?), after)
        }
        None => (None, rest),
    };
    let (length, rest) = leading(rest, |c| matches!(c, 'h' | 'l'));
    let kind = rest.chars().next()?;
    let of = Specifier {
        index,
        flags: flags.to_owned(),
        width,
        precision,
        length: length.to_owned(),
        kind,
    };
    Some((of, rest.get(kind.len_utf8()..)?))
}

impl Lowerer<'_> {
    /// Texts put one after another.
    fn join_parts(&self, mut parts: Vec<Term>, at: ByteSpan) -> Term {
        if parts.len() == 1 {
            return parts.remove(0);
        }
        self.at(Term::call("concat", parts), at)
    }

    /// The text there is before a `%`, as a part.
    fn flush(&self, plain: &mut String, parts: &mut Vec<Term>, at: ByteSpan) {
        if !plain.is_empty() {
            parts.push(self.at(Term::text(plain), at));
            plain.clear();
        }
    }

    /// `format()`, for texts, whole numbers and numbers with decimals.
    pub(super) fn format(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        if !call.only(&["format", "field", "as"]) || !call.all("field").iter().all(simple) {
            return None;
        }
        let format = call.literal(self.query, "format")?;
        let fields = call.all("field");
        let mut next = 0;
        let mut read = vec![false; fields.len()];
        let mut parts = Vec::new();
        let mut plain = String::new();
        let mut rest = format.as_str();
        while let Some(c) = rest.chars().next() {
            rest = rest.get(c.len_utf8()..)?;
            if c != '%' {
                plain.push(c);
                continue;
            }
            let (of, after) = specifier(rest)?;
            rest = after;
            let bare = of.index.is_none()
                && of.flags.is_empty()
                && of.width.is_none()
                && of.precision.is_none()
                && of.length.is_empty();
            match of.kind {
                '%' if bare => plain.push('%'),
                'n' if bare => plain.push('\n'),
                _ => {
                    self.flush(&mut plain, &mut parts, call.at);
                    let index = of.index.unwrap_or(next);
                    if of.index.is_none() {
                        next += 1;
                    }
                    let field = fields.get(index)?;
                    *read.get_mut(index)? = true;
                    let name = field.literal(self.query)?;
                    let (value, numeric) = self.read(&name, cols, field.at());
                    parts.push(self.formatted(&of, value, numeric, call.at)?);
                }
            }
        }
        // A field that no `%` reads is a query the vendor does not explain.
        if !read.iter().all(|r| *r) {
            return None;
        }
        self.flush(&mut plain, &mut parts, call.at);
        if parts.is_empty() {
            parts.push(self.at(Term::text(""), call.at));
        }
        if parts.iter().all(|p| p.as_constant().is_some()) {
            return Some((self.join_parts(parts, call.at), Ty::Str));
        }
        Some((self.with_nulls(parts, call.at), Ty::Str))
    }

    /// Parts one after another, where one may be null: that is no text at all,
    /// a text without the part, or one with the word.
    fn with_nulls(&self, parts: Vec<Term>, at: ByteSpan) -> Term {
        let why = self.profile.unknown("format_missing");
        let mut readings = vec![Term::call(
            "concat",
            parts.iter().map(Term::again).collect(),
        )];
        for null in ["", "null"] {
            let parts = parts.iter().map(Term::again).collect();
            readings.push(Term::call("concat", parts).with("missing", null));
        }
        let readings = readings
            .into_iter()
            .map(|r| self.at(r, at).json())
            .collect();
        Term::from_json(object(vec![
            ("open", list(readings)),
            ("id", text(&why.id)),
            ("reason", text(&why.reason)),
        ]))
    }

    /// A field as one `%` writes it. A value that is not what the type asks
    /// for is missing.
    fn formatted(&self, of: &Specifier, value: Term, numeric: bool, at: ByteSpan) -> Option<Term> {
        let has = |flag: char| of.flags.contains(flag);
        let ty = if numeric { Ty::Num } else { Ty::Any };
        let whole = |value: Term| {
            let number = self.numeric(value, ty, at);
            let int = Term::call("cast", vec![number])
                .with("to", "int")
                .with("fraction", "missing");
            self.at(int, at)
        };
        // The width counts the sign, and a module's the digits only. Blanks on
        // the left are not a thing a module can say.
        let padded = |of_: &Self, term: Term, signed: Option<Term>| match (of.width, signed) {
            (None, _) => Some(term),
            (Some(width), None) if has('0') => Some(term.with("width", width)),
            (Some(width), Some(number)) if has('0') => {
                let zero = of_.at(Term::constant(Constant::Int(0)), at);
                let below = Predicate::test(number, Op::Lt, vec![zero], Truth::False);
                let short = term.again().with("width", width.saturating_sub(1).max(1));
                let cases = vec![(of_.at(below, at), of_.at(short, at))];
                let long = of_.at(term.with("width", width), at);
                Some(Term::choose(cases, Some(long)))
            }
            _ => None,
        };
        let term = match of.kind {
            's' => {
                // `,` groups digits, and a text has none.
                if of.width.is_some() || of.flags.chars().any(|f| f != ',') {
                    return None;
                }
                match of.precision {
                    None => return Some(value),
                    Some(most) => {
                        let zero = self.at(Term::constant(Constant::Int(0)), at);
                        let most = self.at(Term::constant(Constant::Int(most.into())), at);
                        Term::call("substring", vec![value, zero, most]).with("unit", "utf16")
                    }
                }
            }
            'd' | 'i' if of.precision.is_none() && of.flags.chars().all(|f| ",0".contains(f)) => {
                let term = Term::call("format_number", vec![whole(value.again())]);
                if has(',') {
                    if of.width.is_some() {
                        return None;
                    }
                    term.with("separator", ",")
                } else {
                    let number = whole(value.again());
                    padded(self, term, Some(number))?
                }
            }
            'x' | 'X' if of.precision.is_none() && of.flags.chars().all(|f| f == '0') => {
                let negative = match of.length.as_str() {
                    "" | "l" | "ll" => "complement_64",
                    _ => return None,
                };
                let term = Term::call("format_number", vec![whole(value)])
                    .with("base", 16_u32)
                    .with("negative", negative)
                    .with("case", if of.kind == 'X' { "upper" } else { "lower" });
                padded(self, term, None)?
            }
            _ => return None,
        };
        Some(self.at(term, at))
    }

    /// The time in the field `formatTime()` reads: seconds or milliseconds, by
    /// `unit` or by how great the number is.
    fn moment(&mut self, call: &Call, cols: &Columns) -> Option<Term> {
        let name = match call.get("field") {
            Some(field) => field.literal(self.query)?,
            None => TIMESTAMP.to_owned(),
        };
        let event = name == TIMESTAMP && !cols.made.contains(&name) && !cols.no_time;
        let unit = match call.get("unit") {
            Some(unit) => unit.literal(self.query)?.to_ascii_lowercase(),
            None => "auto".to_owned(),
        };
        if event && unit != "seconds" {
            return Some(self.at(Term::field("$time", None), call.at));
        }
        let (read, numeric) = self.read(&name, cols, call.at);
        let ty = if numeric { Ty::Num } else { Ty::Any };
        let number = self.numeric(read, ty, call.at);
        let time = |of: Term, unit: &str| {
            let time = Term::call("cast", vec![of])
                .with("to", "time")
                .with("unit", unit);
            self.at(time, call.at)
        };
        match unit.as_str() {
            "seconds" => Some(time(number, "1s")),
            "milliseconds" => Some(time(number, "1ms")),
            "auto" => {
                let last = self.at(Term::constant(Constant::Int(LAST_SECONDS)), call.at);
                let small = Predicate::test(number.again(), Op::Le, vec![last], Truth::False);
                let small = self.at(small, call.at);
                let seconds = time(number.again(), "1s");
                let millis = time(number, "1ms");
                let time = Term::choose(vec![(small, seconds)], Some(millis));
                Some(self.at(time, call.at))
            }
            _ => None,
        }
    }

    pub(super) fn format_time(&mut self, call: &Call, cols: &Columns) -> Option<(Term, Ty)> {
        let english = |l: &str| l == "US" || l == "en" || l.starts_with("en_");
        if !call.only(&["format", "field", "timezone", "locale", "as", "unit"])
            || call
                .get("locale")
                .is_some_and(|l| !l.literal(self.query).is_some_and(|l| english(&l)))
        {
            return None;
        }
        let format = call.literal(self.query, "format")?;
        // The function's time zone is UTC unless it names one.
        let written = call.literal(self.query, "timezone");
        if written.is_none() && call.get("timezone").is_some() {
            return None;
        }
        let zone = match written.as_deref() {
            None | Some("Z") => "UTC",
            Some(zone) => zone,
        };
        let time = self.moment(call, cols)?;
        let mut parts = Vec::new();
        let mut layout = String::new();
        let mut chars = format.chars();
        let laid = |of: &Self, layout: &mut String, parts: &mut Vec<Term>| {
            if !layout.is_empty() {
                let term = Term::call("format_time", vec![time.again()])
                    .with("format", layout.as_str())
                    .with("zone", zone);
                parts.push(of.at(term, call.at));
                layout.clear();
            }
        };
        while let Some(c) = chars.next() {
            if c != '%' {
                layout.push(c);
                continue;
            }
            let letter = chars.next()?;
            match letter {
                'F' => layout.push_str("%Y-%m-%d"),
                'T' => layout.push_str("%H:%M:%S"),
                'R' => layout.push_str("%H:%M"),
                'D' => layout.push_str("%m/%d/%y"),
                'r' => layout.push_str("%I:%M:%S %p"),
                'L' => layout.push_str("%3f"),
                'N' => layout.push_str("%9f"),
                'h' => layout.push_str("%b"),
                'Y' | 'm' | 'd' | 'H' | 'I' | 'M' | 'S' | 'y' | 'j' | 'B' | 'b' | 'A' | 'a'
                | 'z' | '%' => {
                    layout.push('%');
                    layout.push(letter);
                }
                // The name of UTC; that of another zone depends on the locale.
                'Z' if written.as_deref().is_none_or(|z| z == "UTC") => layout.push_str("UTC"),
                'p' | 's' | 'Q' | 'e' | 'k' => {
                    laid(self, &mut layout, &mut parts);
                    let term = match letter {
                        // `strftime` writes it in capitals.
                        'p' => {
                            let half = Term::call("format_time", vec![time.again()])
                                .with("format", "%p")
                                .with("zone", zone);
                            Term::call("lower", vec![self.at(half, call.at)]).with("case", "ascii")
                        }
                        's' | 'Q' => {
                            let since = Term::call("cast", vec![time.again()])
                                .with("to", "int")
                                .with("unit", if letter == 's' { "1s" } else { "1ms" })
                                .with("fraction", "floor");
                            Term::call("cast", vec![self.at(since, call.at)]).with("to", "string")
                        }
                        _ => {
                            let part = Term::call("date_part", vec![time.again()])
                                .with("part", if letter == 'e' { "day" } else { "hour" })
                                .with("zone", zone);
                            Term::call("cast", vec![self.at(part, call.at)]).with("to", "string")
                        }
                    };
                    parts.push(self.at(term, call.at));
                }
                _ => return None,
            }
        }
        laid(self, &mut layout, &mut parts);
        if parts.is_empty() {
            return None;
        }
        Some((self.join_parts(parts, call.at), Ty::Str))
    }
}
