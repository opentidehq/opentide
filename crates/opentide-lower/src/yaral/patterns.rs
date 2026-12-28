//! Regular expressions: a test of one, and what `re.*` reads of its pattern
//! and its replacement.
//!
//! Verus: pending #5246

use opentide_core::ByteSpan;
use opentide_yaral::reading::{Kind, Part};

use super::Lowering;
use super::expr::regex_literal;
use crate::form::{Op, Predicate, Term};
use crate::words::{Dialect, Span, Truth};

impl Lowering<'_, '_> {
    /// A regular expression test. A leading `(?i)` is its case. `missing` is
    /// what it gives of a missing value, negated or not.
    pub(super) fn pattern(
        &mut self,
        of: Term,
        readings: &[String],
        nocase: bool,
        at: ByteSpan,
        missing: Truth,
    ) -> Predicate {
        // The readings of a text have the same letters.
        let first = readings.first().map_or("", String::as_str);
        let (_, case) = self.case_of_pattern(first, nocase);
        let texts: Vec<String> = readings
            .iter()
            .map(|text| self.case_of_pattern(text, nocase).0.to_owned())
            .collect();
        let pattern = self.text_of(&texts, at);
        Predicate::test(
            of,
            Op::Regex(case, Dialect::Re2, "", Span::Part),
            vec![pattern],
            missing,
        )
    }
}

/// The texts a pattern may be, written as a string or between slashes.
// unproved(pending #5246)
pub(super) fn patterns_of(part: &Part) -> Option<Vec<String>> {
    if let Some(pattern) = regex_literal(part) {
        return Some(vec![pattern.clone()]);
    }
    let Kind::Text(readings) = &part.is else {
        return None;
    };
    Some(readings.clone()).filter(|texts| !texts.is_empty())
}

/// How many capture groups a RE2 pattern has.
pub(super) fn groups(pattern: &str) -> usize {
    let mut chars = pattern.chars().peekable();
    let (mut count, mut class) = (0, false);
    while let Some(c) = chars.next() {
        match c {
            '\\' => {
                chars.next();
            }
            '[' => class = true,
            ']' => class = false,
            '(' if !class => {
                // `(?:`, `(?i)` capture nothing; `(?P<name>` and `(?<name>` do.
                let rest: String = chars.clone().take(3).collect();
                if !rest.starts_with('?') || rest == "?P<" || rest.starts_with("?<") {
                    count += 1;
                }
            }
            _ => {}
        }
    }
    count
}

/// A YARA-L replacement as the core's: `\1` is `${1}`, and `$` is itself.
pub(super) fn replacement(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        match c {
            '$' => out.push_str("$$"),
            '\\' => match chars.next() {
                Some(d) if d.is_ascii_digit() => {
                    out.push_str("${");
                    out.push(d);
                    out.push('}');
                }
                Some(other) => out.push(other),
                None => out.push('\\'),
            },
            c => out.push(c),
        }
    }
    out
}
