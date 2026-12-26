//! The functions whose lowering depends on the constants they are called with:
//! patterns, formats, units and the parts of a list or a bag.
//!
//! Every rule here was asked of Kusto on 2026-12-24
//! (`tests/cases/kql.json`). Where an argument that shapes the answer is no
//! constant, or has a form nobody asked about, the call is a box.
//!
//! Verus: out of scope (rule 4): it puts terms together; the cases hold them to
//! what Kusto gave

use opentide_core::ByteSpan;

use super::Kql;
use super::scalar::{Expressed, Row, captured, text_of, whole_of};
use super::tree::{Argument, Expr, Says};
use super::types::Type;
use crate::form::{Constant, Duration, Op, Predicate, Term, int, list};
use crate::words::{Case, Dialect, Truth};

/// The most points of a `range` that are written out.
const MOST_POINTS: i64 = 10_000;

impl Kql<'_> {
    /// A call of one of them. `None` where it is a box.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    pub(super) fn shaped(
        &mut self,
        name: &str,
        args: &[&Expr],
        row: &mut Row<'_>,
    ) -> Option<Expressed> {
        let text = |term: Term| Some(Expressed::Value(or_empty(term), Type::Str));
        match (name, args) {
            ("substring", [of, start, count @ ..]) if count.len() < 2 => {
                let of = self.typed(of, Type::Str, row);
                let start = self.typed(start, Type::Long, row);
                let mut given = vec![of, start.again()];
                if let Some(count) = count.first() {
                    let count = self.typed(count, Type::Long, row);
                    // No text is as long as less than nothing.
                    given.push(match whole_of(&count) {
                        Some(n) => Term::constant(Constant::Int(n.max(0))),
                        None => {
                            Term::call("greatest", vec![count, Term::constant(Constant::Int(0))])
                        }
                    });
                } else {
                    given.push(Term::constant(Constant::Int(i64::from(i32::MAX))));
                }
                let args = given.iter().map(|t| (t.again(), None)).collect();
                let cut = Term::call("substring", given).with("unit", "char");
                match whole_of(&start) {
                    Some(n) if n >= 0 => text(cut),
                    Some(_) => None,
                    // From the end when the start is below 0.
                    None => {
                        let boxed = self.made("function", name, args);
                        let from_start = Predicate::test(
                            start,
                            Op::Ge,
                            vec![Term::constant(Constant::Int(0))],
                            Truth::False,
                        );
                        text(Term::choose(vec![(from_start, cut)], Some(boxed)))
                    }
                }
            }
            ("array_slice", [of, from, to]) => {
                let of = self.typed(of, Type::Dyn, row);
                let from = self.typed(from, Type::Long, row);
                let to = self.typed(to, Type::Long, row);
                // The end is in the slice, and -1 is the last.
                let count = match (whole_of(&from)?, whole_of(&to)?) {
                    (_, -1) => i64::from(i32::MAX),
                    (from, to) if (from < 0) == (to < 0) => to.checked_sub(from)?.checked_add(1)?,
                    _ => return None,
                };
                if count <= 0 {
                    return None;
                }
                let given = vec![of, from, Term::constant(Constant::Int(count))];
                Some(Expressed::Value(Term::call("slice", given), Type::Dyn))
            }
            ("split", [of, by, which @ ..]) if which.len() < 2 => {
                let whole = of;
                let of = self.typed(of, Type::Str, row);
                let by = self.typed(by, Type::Str, row);
                if text_of(&by).is_none_or(str::is_empty) {
                    return None;
                }
                let parts = Term::call("split", vec![of.again(), by]);
                let Some(which) = which.first() else {
                    return Some(Expressed::Value(parts, Type::Dyn));
                };
                let which = self.typed(which, Type::Long, row);
                match whole_of(&which)? {
                    -1 => return Some(Expressed::Value(parts, Type::Dyn)),
                    ..-1 => {
                        let because = "no part of a text has a number below -1";
                        self.ignore(whole, &of, because);
                        let none = Term::constant(Constant::Missing);
                        return Some(Expressed::Value(none, Type::Dyn));
                    }
                    0.. => {}
                }
                let one = Term::call("get", vec![parts, which]);
                let there = Predicate::present(one.again());
                let one = Term::call("list", vec![one]);
                Some(Expressed::Value(
                    Term::choose(vec![(there, one)], None),
                    Type::Dyn,
                ))
            }
            ("replace_string", [of, what, by]) => {
                let of = self.typed(of, Type::Str, row);
                let what = self.typed(what, Type::Str, row);
                let new = self.typed(by, Type::Str, row);
                match text_of(&what) {
                    Some("") => {
                        let because = "it replaces an empty text, which is in none";
                        self.ignore(by, &new, because);
                        return text(of);
                    }
                    Some(_) => {}
                    None => return None,
                }
                text(Term::call("replace", vec![of, what, new]).with("case", Case::Exact))
            }
            ("replace_regex", [of, what, new]) | ("replace", [what, new, of]) => {
                let of = self.typed(of, Type::Str, row);
                let what = self.typed(what, Type::Str, row);
                let new = self.typed(new, Type::Str, row);
                let new = rewritten(text_of(&new)?)?;
                text(replaced(of, text_of(&what)?, &new))
            }
            ("trim" | "trim_start" | "trim_end", [what, of]) => {
                let what = self.typed(what, Type::Str, row);
                let mut of = self.typed(of, Type::Str, row);
                let what = text_of(&what)?;
                let (flags, what) = match what.strip_prefix("(?i)") {
                    Some(rest) => ("(?i)", rest),
                    None => ("", what),
                };
                // One match at each end, not as many as there are.
                if name != "trim_end" {
                    of = replaced(of, &format!("{flags}\\A(?:{what})"), "");
                }
                if name != "trim_start" {
                    of = replaced(of, &format!("{flags}(?:{what})$"), "");
                }
                text(of)
            }
            ("extract", [pattern, group, from, rest @ ..]) => {
                let pattern = self.typed(pattern, Type::Str, row);
                let (group, _) = self.term(group, row);
                let of = self.typed(from, Type::Str, row);
                let pattern = text_of(&pattern)?;
                let group = whole_of(&group)?;
                let to = match rest {
                    [] => Type::Str,
                    [of] => Type::named(self.text(typeof_argument(of)?)),
                    _ => return None,
                };
                if group > i64::try_from(groups(pattern)).unwrap_or(0) {
                    let because = "the pattern has no such group, whatever the text is";
                    self.ignore(from, &of, because);
                    return Some(match to {
                        Type::Str => Expressed::Value(Term::text(""), to),
                        _ => Expressed::Value(Term::constant(Constant::Missing), to),
                    });
                }
                let term = captured(pattern, &int(group), of);
                Some(Expressed::Value(self.converted(term, Type::Str, to), to))
            }
            ("extract_all" | "extractall", [pattern, of]) => {
                let pattern = self.typed(pattern, Type::Str, row);
                let of = self.typed(of, Type::Str, row);
                let pattern = text_of(&pattern)?;
                // A group that takes no part gives "", which a list of matches
                // does not say; and several give lists of lists.
                if groups(pattern) != 1 || pattern.contains(['|', '?', '*', '{']) {
                    return None;
                }
                let (case, pattern) = match pattern.strip_prefix("(?i)") {
                    Some(rest) => (Case::Simple, rest),
                    None => (Case::Exact, pattern),
                };
                let of = Term::call("capture", vec![of])
                    .with("pattern", pattern)
                    .with("dialect", Dialect::Re2)
                    .with("case", case)
                    .with("group", int(1))
                    .with("all", true);
                Some(Expressed::Value(of, Type::Dyn))
            }
            ("extract_json" | "extractjson", [path, of]) => {
                let path = self.typed(path, Type::Str, row);
                let of = self.typed(of, Type::Str, row);
                let steps = steps(text_of(&path)?)?;
                let mut of = Term::call("parse_json", vec![of]);
                for step in steps {
                    of = match step {
                        Constant::Text(_) => super::scalar::member(of, Term::constant(step)),
                        _ => super::scalar::nth(of, Term::constant(step)),
                    };
                }
                text(self.converted(of, Type::Dyn, Type::Str))
            }
            ("format_datetime", [of, format]) => {
                let of = self.typed(of, Type::Time, row);
                let format = self.typed(format, Type::Str, row);
                let format = strftime(text_of(&format)?)?;
                text(Term::call("format_time", vec![of]).with("format", format.as_str()))
            }
            ("datetime_add", [unit, n, of]) => {
                let unit = self.typed(unit, Type::Str, row);
                let n = self.typed(n, Type::Long, row);
                let of = self.typed(of, Type::Time, row);
                let one = seconds(&text_of(&unit)?.to_ascii_lowercase())?;
                let by = match whole_of(&n) {
                    Some(n) => {
                        Term::constant(Constant::Duration(Duration::seconds(one.checked_mul(n)?)))
                    }
                    None => Term::call(
                        "multiply",
                        vec![
                            Term::constant(Constant::Duration(Duration::seconds(one))),
                            n,
                        ],
                    ),
                };
                Some(Expressed::Value(
                    Term::call("add", vec![of, by]),
                    Type::Time,
                ))
            }
            ("datetime_diff", [unit, to, from]) => {
                let unit = self.typed(unit, Type::Str, row);
                let to = self.typed(to, Type::Time, row);
                let from = self.typed(from, Type::Time, row);
                let unit = text_of(&unit)?.to_ascii_lowercase();
                if !matches!(
                    unit.as_str(),
                    "year" | "month" | "week" | "day" | "hour" | "minute" | "second"
                ) {
                    return None;
                }
                // Kusto's week starts on a Sunday, a module's on a Monday.
                let moved = |of: Term| {
                    if unit == "week" {
                        let day = Term::constant(Constant::Duration(Duration::seconds(86_400)));
                        Term::call("add", vec![of, day])
                    } else {
                        of
                    }
                };
                let of = Term::call("date_diff", vec![moved(from), moved(to)])
                    .with("unit", unit.as_str())
                    .with("count", "boundaries");
                Some(Expressed::Value(of, Type::Long))
            }
            ("datetime_part" | "datepart", [part, of]) => {
                let part = self.typed(part, Type::Str, row);
                let of = self.typed(of, Type::Time, row);
                let part = text_of(&part)?.to_ascii_lowercase();
                let part = match part.as_str() {
                    "year" | "month" | "day" | "hour" | "minute" | "second" => part.as_str(),
                    "dayofyear" => "yearday",
                    _ => return None,
                };
                let of = Term::call("date_part", vec![of]).with("part", part);
                Some(Expressed::Value(of, Type::Long))
            }
            ("bag_pack" | "pack" | "pack_dictionary", all) if all.len() % 2 == 0 => {
                let mut names: Vec<String> = Vec::new();
                let mut parts = vec![Term::text("{")];
                for pair in all.as_chunks::<2>().0 {
                    let [key, value] = pair;
                    let key = self.typed(key, Type::Str, row);
                    let key = text_of(&key)?.to_owned();
                    if names.contains(&key) {
                        return None;
                    }
                    let comma = if names.is_empty() { "" } else { "," };
                    parts.push(Term::text(&format!("{comma}{}:", quoted(&key))));
                    names.push(key);
                    let (value, ty) = self.term(value, row);
                    parts.push(self.as_json(value, ty));
                }
                parts.push(Term::text("}"));
                let of = Term::call("parse_json", vec![Term::call("concat", parts)]);
                Some(Expressed::Value(of, Type::Dyn))
            }
            ("pack_array", all) if !all.is_empty() => {
                let mut parts = vec![Term::text("[")];
                for (n, value) in all.iter().enumerate() {
                    if n > 0 {
                        parts.push(Term::text(","));
                    }
                    let (value, ty) = self.term(value, row);
                    parts.push(self.as_json(value, ty));
                }
                parts.push(Term::text("]"));
                let of = Term::call("parse_json", vec![Term::call("concat", parts)]);
                Some(Expressed::Value(of, Type::Dyn))
            }
            ("range", [from, to, step @ ..]) if step.len() < 2 => {
                let mut whole = |of: &Expr| whole_of(&self.term(of, row).0);
                let (from, to) = (whole(from)?, whole(to)?);
                let step = match step.first() {
                    Some(step) => whole(step)?,
                    None => 1,
                };
                if step <= 0 || from > to || to.checked_sub(from)? / step >= MOST_POINTS {
                    return None;
                }
                let mut points = Vec::new();
                let mut at = Some(from);
                while let Some(n) = at.filter(|n| *n <= to) {
                    points.push(int(n));
                    at = n.checked_add(step);
                }
                Some(Expressed::Value(
                    Term::constant(Constant::Json(list(points))),
                    Type::Dyn,
                ))
            }
            _ => None,
        }
    }

    /// A value as the JSON a bag has of it: a time is a text.
    fn as_json(&mut self, value: Term, ty: Type) -> Term {
        let value = if matches!(ty, Type::Time | Type::Span) {
            let there = Predicate::present(value.again());
            let text = self.converted(value, ty, Type::Str);
            Term::choose(vec![(there, text)], None)
        } else {
            value
        };
        Term::call(
            "coalesce",
            vec![Term::call("to_json", vec![value]), Term::text("null")],
        )
    }
}

/// Where the type of `typeof(…)` is written, when an argument is one.
fn typeof_argument(of: &Expr) -> Option<ByteSpan> {
    match &of.says {
        Says::Call(call) if call.name == "typeof" && !of.is_in_parentheses() => {
            call.args.first().map(Argument::at)
        }
        _ => None,
    }
}

fn or_empty(of: Term) -> Term {
    Term::call("coalesce", vec![of, Term::text("")])
}

/// Every match of a pattern replaced; `new` as a module writes it.
fn replaced(of: Term, pattern: &str, new: &str) -> Term {
    let (case, pattern) = match pattern.strip_prefix("(?i)") {
        Some(rest) => (Case::Simple, rest),
        None => (Case::Exact, pattern),
    };
    Term::call("replace", vec![of, Term::text(pattern), Term::text(new)])
        .with("dialect", Dialect::Re2)
        .with("case", case)
}

/// What replaces a match, `\1` being a group, as a module writes it.
fn rewritten(of: &str) -> Option<String> {
    let mut out = String::new();
    let mut rest = of.chars();
    while let Some(c) = rest.next() {
        match c {
            '$' => out.push_str("$$"),
            '\\' => match rest.next()? {
                n if n.is_ascii_digit() => {
                    out.push_str("${");
                    out.push(n);
                    out.push('}');
                }
                '\\' => out.push('\\'),
                _ => return None,
            },
            c => out.push(c),
        }
    }
    Some(out)
}

/// How many groups of a pattern take a part of the text.
fn groups(pattern: &str) -> usize {
    let mut count = 0;
    let mut in_class = false;
    let mut rest = pattern.chars().peekable();
    while let Some(c) = rest.next() {
        match c {
            '\\' => {
                rest.next();
            }
            '[' if !in_class => {
                in_class = true;
                // `[]` and `[^]` begin with a bracket of their own.
                rest.next_if_eq(&'^');
                rest.next_if_eq(&']');
            }
            ']' => in_class = false,
            '(' if !in_class => {
                // `(?P<name>` and `(?<name>` are groups, as `(` is; `(?:` and flags are not.
                let special = rest.next_if_eq(&'?').is_some();
                if !special || rest.next_if_eq(&'P').is_some() || rest.peek() == Some(&'<') {
                    count += 1;
                }
            }
            _ => {}
        }
    }
    count
}

/// The steps of a plain path: `$.a[0]['b']`.
fn steps(path: &str) -> Option<Vec<Constant>> {
    let mut rest = path.strip_prefix('$')?;
    let mut out = Vec::new();
    while !rest.is_empty() {
        if let Some(after) = rest.strip_prefix('.') {
            let end = after.find(['.', '[']).unwrap_or(after.len());
            let (name, more) = after.split_at(end);
            if name.is_empty() || name.contains(['*', '?', '@', ' ']) {
                return None;
            }
            out.push(Constant::Text(name.to_owned()));
            rest = more;
        } else {
            let (inner, more) = rest.strip_prefix('[')?.split_once(']')?;
            out.push(
                match inner.strip_prefix('\'').and_then(|t| t.strip_suffix('\'')) {
                    Some(name) => Constant::Text(name.to_owned()),
                    None => Constant::Int(inner.parse().ok().filter(|n| *n >= 0)?),
                },
            );
            rest = more;
        }
    }
    Some(out)
}

/// A format of `format_datetime` in strftime's letters; `None` for one with a
/// specifier those do not have.
fn strftime(format: &str) -> Option<String> {
    let mut out = String::new();
    let mut rest = format;
    while let Some(c) = rest.chars().next() {
        let run = rest.len() - rest.trim_start_matches(c).len();
        let (word, more) = rest.split_at(run);
        match word {
            "yyyy" => out.push_str("%Y"),
            "yy" => out.push_str("%y"),
            "MM" => out.push_str("%m"),
            "dd" => out.push_str("%d"),
            "HH" => out.push_str("%H"),
            "hh" => out.push_str("%I"),
            "mm" => out.push_str("%M"),
            "ss" => out.push_str("%S"),
            "tt" => out.push_str("%p"),
            "fff" => out.push_str("%3f"),
            "ffffff" => out.push_str("%6f"),
            _ if matches!(c, ' ' | '/' | '-' | ':' | ',' | '.' | '_' | '[' | ']') => {
                out.push_str(word);
            }
            _ => return None,
        }
        rest = more;
    }
    Some(out).filter(|out| !out.is_empty())
}

const fn seconds(unit: &str) -> Option<i64> {
    match unit.as_bytes() {
        b"second" => Some(1),
        b"minute" => Some(60),
        b"hour" => Some(3600),
        b"day" => Some(86_400),
        b"week" => Some(604_800),
        _ => None,
    }
}

/// A text as JSON writes it.
fn quoted(of: &str) -> String {
    use std::fmt::Write as _;
    let mut out = String::from("\"");
    for c in of.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if c < ' ' => {
                let _ = write!(out, "\\u{:04x}", u32::from(c));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn groups_are_counted_as_re2_counts_them() {
        for (pattern, count) in [
            ("a", 0),
            ("(a)(?:b)(?i)", 1),
            (r"\((a)", 1),
            ("[(](a)[]()](?P<n>b)", 2),
        ] {
            assert_eq!(groups(pattern), count, "{pattern}");
        }
    }

    #[test]
    fn a_format_with_an_unpadded_part_has_no_other_spelling() {
        assert_eq!(
            strftime("yyyy-MM-dd HH:mm:ss.fff").as_deref(),
            Some("%Y-%m-%d %H:%M:%S.%3f")
        );
        assert_eq!(strftime("y-M-d"), None);
    }

    #[test]
    fn a_rewrite_keeps_a_dollar_sign() {
        assert_eq!(rewritten(r"[\1]$x\\").as_deref(), Some(r"[${1}]$$x\"));
        assert_eq!(rewritten(r"\n"), None);
    }
}
