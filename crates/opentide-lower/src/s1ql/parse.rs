//! `parse`: fields taken out of a text by a format with `$name$` in it.
//!
//! Verus: out of scope (rule 4): driven from `rowan` trees

use opentide_core::ByteSpan;
use opentide_s1ql::ast;

use crate::form::{Term, Why, int};

use super::expr::{Kind, Lower, strip};
use super::literal::{Lit, literal};
use super::pipeline::Table;

/// The longest format that is read, in bytes.
const FORMAT_MOST: usize = 2000;

/// The most fields one format may name.
const FIELDS_MOST: usize = 32;

/// One part of a format.
enum Part {
    /// Text of the format itself, which is a regular expression.
    Text(String),
    /// `$name$`, with the regular expression its flag sets.
    Field(String, Flag),
}

enum Flag {
    /// No flag: no page says what it takes.
    None,
    Digits,
    Identifier,
    Regex(String),
}

/// How many capturing groups a pattern has.
pub(super) fn groups(pattern: &str) -> usize {
    let mut count = 0;
    let mut chars = pattern.chars().peekable();
    let mut class = false;
    while let Some(c) = chars.next() {
        match c {
            '\\' => {
                chars.next();
            }
            '[' => class = true,
            ']' => class = false,
            '(' if !class => {
                if chars.peek() == Some(&'?') {
                    let mut ahead = chars.clone();
                    ahead.next();
                    // `(?<name>` captures; `(?<=` and `(?<!` do not.
                    if ahead.next() == Some('<') && !matches!(ahead.next(), Some('=' | '!')) {
                        count += 1;
                    }
                } else {
                    count += 1;
                }
            }
            _ => {}
        }
    }
    count
}

/// The parts of a format: `$$` is a `$`, and at the end it is the end of the
/// line.
fn parts(format: &str) -> Option<Vec<Part>> {
    let mut found = Vec::new();
    let mut text = String::new();
    let mut rest = format;
    while let Some((before, after)) = rest.split_once('$') {
        text.push_str(before);
        rest = after;
        if let Some(after) = rest.strip_prefix('$') {
            text.push_str(if after.is_empty() { "$" } else { "\\$" });
            rest = after;
            continue;
        }
        let (name, after) = rest.split_at_checked(rest.find(['$', '{', '='])?)?;
        if name.is_empty() {
            return None;
        }
        rest = after;
        let flag = if let Some(after) = rest.strip_prefix("{regex=") {
            let (pattern, after) = closing_brace(after)?;
            rest = after.strip_prefix('$')?;
            Flag::Regex(pattern.to_owned())
        } else if let Some(after) = rest.strip_prefix("=digits$") {
            rest = after;
            Flag::Digits
        } else if let Some(after) = rest.strip_prefix("=identifier$") {
            rest = after;
            Flag::Identifier
        } else {
            rest = rest.strip_prefix('$')?;
            Flag::None
        };
        if !text.is_empty() {
            found.push(Part::Text(std::mem::take(&mut text)));
        }
        found.push(Part::Field(name.to_owned(), flag));
    }
    text.push_str(rest);
    if !text.is_empty() {
        found.push(Part::Text(text));
    }
    Some(found)
}

/// The pattern of a `{regex=…}` flag and what follows its brace.
fn closing_brace(of: &str) -> Option<(&str, &str)> {
    let mut depth = 0_usize;
    let mut escaped = false;
    for (at, c) in of.char_indices() {
        match c {
            _ if escaped => escaped = false,
            '\\' => escaped = true,
            '{' => depth += 1,
            '}' if depth == 0 => {
                let (pattern, after) = of.split_at_checked(at)?;
                return Some((pattern, after.strip_prefix('}')?));
            }
            '}' => depth -= 1,
            _ => {}
        }
    }
    None
}

/// The regular expression of a format, and each field with the group that holds
/// it. `second` takes the other candidate of what no page says.
fn pattern(of: &[Part], second: bool) -> (String, Vec<(String, usize)>) {
    let mut out = String::new();
    let mut fields = Vec::new();
    let mut group = 0;
    for (index, part) in of.iter().enumerate() {
        match part {
            Part::Text(text) => {
                group += groups(text);
                out.push_str(text);
            }
            Part::Field(name, flag) => {
                group += 1;
                fields.push((name.clone(), group));
                let inner = match flag {
                    Flag::Digits => "\\d+",
                    Flag::Identifier if second => "[A-Za-z_][A-Za-z0-9_]*",
                    Flag::Identifier => "\\w+",
                    Flag::None if second => "\\S*",
                    // At the end of the format a lazy match would take nothing.
                    Flag::None if index + 1 == of.len() => ".*",
                    Flag::None => ".*?",
                    Flag::Regex(inner) => inner,
                };
                if let Flag::Regex(inner) = flag {
                    group += groups(inner);
                }
                out.push('(');
                out.push_str(inner);
                out.push(')');
            }
        }
    }
    (out, fields)
}

impl Lower<'_> {
    /// `parse "format" from field`.
    pub(super) fn parse(&mut self, table: Table, of: &ast::ParseStage, at: ByteSpan) -> Table {
        let mut formats = of.literals();
        let (format, more) = (formats.next(), formats.next());
        let format = format.and_then(|lit| match literal(&lit) {
            Some(Lit::Text(format)) => Some(format),
            _ => None,
        });
        let mut froms = of.from_clauses();
        let (from, again) = (froms.next(), froms.next());
        let (Some(format), None, None) = (format, more, again) else {
            return self.boxed_stage(table, "parse", Why::Unsupported, at);
        };
        let parts = parts(&format).filter(|parts| {
            format.len() <= FORMAT_MOST
                && parts
                    .iter()
                    .filter(|part| matches!(part, Part::Field(..)))
                    .count()
                    <= FIELDS_MOST
        });
        let Some(parts) = parts else {
            return self.boxed_stage(table, "parse", Why::Closed, at);
        };
        let from = from.and_then(|from| from.expr()).map(strip);
        let (first, fields) = pattern(&parts, false);
        let (second, _) = pattern(&parts, true);
        // Two placeholders of one name would set one column twice.
        let captured: Vec<String> = fields.iter().map(|(name, _)| name.clone()).collect();
        if fields.is_empty() || !super::pipeline::named_once(&captured) {
            return self.boxed_stage(table, "parse", Why::Closed, at);
        }
        let open = (first != second).then(|| {
            let none = parts
                .iter()
                .any(|part| matches!(part, Part::Field(_, Flag::None)));
            let name = if none {
                "placeholder"
            } else {
                "identifier-pattern"
            };
            self.session.profile.unknown(name)
        });
        let mut set = Vec::new();
        let mut names = Vec::new();
        for (name, group) in fields {
            let source = match &from {
                Some(from) => self.value(from),
                None => {
                    let column = self.column_name("message");
                    self.term_at(Term::field(&column, None), at)
                }
            };
            let made = match &open {
                Some(why) => {
                    let one = self.capture(source.again(), &first, group, at);
                    let other = self.capture(source, &second, group, at);
                    Term::open(why, one, other)
                }
                None => self.capture(source, &first, group, at),
            };
            names.push(name.clone());
            set.push((name, self.term_at(made, at)));
        }
        let plan = table
            .plan
            .map(set)
            .at(self.session.place(at), self.session.via());
        let columns = table.columns.map(|mut columns| {
            columns.retain(|c| !names.contains(c));
            columns.extend(names.iter().cloned());
            columns
        });
        for name in names {
            self.scope.kinds.insert(name.clone(), Kind::Text);
            self.scope.copied.remove(&name);
            self.scope.defined.insert(name);
        }
        Table { plan, columns }
    }

    fn capture(&mut self, text: Term, pattern: &str, group: usize, at: ByteSpan) -> Term {
        let case = self.folding(false);
        let group = i64::try_from(group).unwrap_or(i64::MAX);
        let made = Term::call("capture", vec![text])
            .with("pattern", pattern)
            .with("dialect", "java")
            .with("case", case)
            .with("group", int(group));
        self.term_at(made, at)
    }
}
