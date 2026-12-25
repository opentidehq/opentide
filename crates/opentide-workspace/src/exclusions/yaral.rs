//! YARA-L 2.0: one line `not (E)` per entry after the last line of `events`,
//! whose lines are joined by `and` (google-secops-1.0, "Exclusions").
//!
//! An entry speaks of one event: every event variable it names is the same
//! one, and `events` has it. A missing field is the empty string or zero, so
//! `is: 0` and `is: false`, which would match it, are refused.
//!
//! Verus: out of scope (rule 5): writes each value as YARA-L reads it, held by the spec's goldens

use std::collections::BTreeSet;

use opentide_core::Severity;
use opentide_core::escape::{self, Escapes};
use opentide_core::stitched::Stitched;
use opentide_schema::objects::platform::exclusion::{Condition, Literal, Operator};
use opentide_yaral::{Context, SyntaxKind, lexer};

use super::{Refusal, Term};

/// What `"…"` escapes.
const QUOTED: Escapes = Escapes {
    escape: '\\',
    named: &[('\\', '\\'), ('"', '"')],
};

pub(super) fn assemble<'q>(base: &'q str, terms: &[Term<'_>]) -> Stitched<'q> {
    let mut events = Stitched::around(base).query(0, base.trim_end().len());
    for (at, term) in terms.iter().enumerate() {
        events = match term {
            Term::Matched(text) => events.glue("\n").entry(at, &format!("not {text}")),
            Term::Raw(raw) => events
                .glue("\n")
                .entry(at, &format!("not ({})", raw.trim())),
            Term::Stage(_) | Term::Clause(_) => events,
        };
    }
    events
}

pub(super) fn predicate(condition: &Condition) -> Result<String, Refusal> {
    let field = &condition.field;
    let quoted = |value: &str| format!("\"{}\"", escape::write(&QUOTED, value));
    let lowered = |function: &str, value: &str| {
        Ok(format!(
            "strings.{function}(strings.to_lower({field}), {})",
            quoted(&value.to_lowercase())
        ))
    };
    match &condition.operator {
        Operator::Is(values) => {
            let parts = values
                .iter()
                .map(|value| match value {
                    Literal::Str(text) => Ok(format!("{field} = {} nocase", quoted(text))),
                    Literal::Bool(false) | Literal::Int(0) => Err(missing()),
                    Literal::Float(number) if *number == 0.0 => Err(missing()),
                    other => Ok(format!("{field} = {}", super::scalar(other))),
                })
                .collect::<Result<Vec<_>, _>>()?;
            Ok(super::any_of(&parts, " or "))
        }
        Operator::Contains(value) => lowered("contains", value),
        Operator::StartsWith(value) => lowered("starts_with", value),
        Operator::EndsWith(value) => lowered("ends_with", value),
        Operator::Cidr(ranges) => {
            let parts: Vec<String> = ranges
                .iter()
                .map(|range| format!("net.ip_in_range_cidr({field}, {})", quoted(range)))
                .collect();
            Ok(super::any_of(&parts, " or "))
        }
    }
}

fn missing() -> Refusal {
    Refusal::operator("0 or false, which a missing field equals".to_owned())
}

/// The lexemes of `text` that are no blank and no comment.
fn tokens(text: &str) -> Vec<(SyntaxKind, &str)> {
    lexer::lex(text)
        .into_iter()
        .filter_map(|lexeme| {
            let token =
                text.get(usize::from(lexeme.range.start())..usize::from(lexeme.range.end()))?;
            Some((SyntaxKind::from_raw(lexeme.kind), token))
        })
        .filter(|(kind, _)| !matches!(kind, SyntaxKind::WHITESPACE | SyntaxKind::COMMENT))
        .collect()
}

/// The event variables `text` reads a field of (`$e.`).
pub(super) fn event_variables(text: &str) -> BTreeSet<&str> {
    tokens(text)
        .windows(2)
        .filter_map(|pair| match pair {
            [(SyntaxKind::VAR_TOKEN, name), (_, next)] if next.starts_with('.') => Some(*name),
            _ => None,
        })
        .collect()
}

/// Why the entry written as `term` cannot be a line of the `events` `base`:
/// what follows "exclusion `name`: ".
pub(super) fn variable_fault(base: &str, term: &Term<'_>) -> Option<String> {
    let text = match term {
        Term::Matched(text) => text.as_str(),
        Term::Raw(raw) => raw,
        Term::Stage(_) | Term::Clause(_) => return None,
    };
    let named = event_variables(text);
    if named.len() > 1 {
        return Some("an exclusion reads one event variable".to_owned());
    }
    let declared = event_variables(base);
    named
        .into_iter()
        .find(|name| !declared.contains(name))
        .map(|name| format!("`{name}` is not an event variable of `events`"))
}

/// `events` as the section of a rule, which the parser and the check read.
fn rule(events: &str) -> String {
    format!("rule opentide_exclusions {{\nevents:\n{events}\ncondition:\n$e\n}}\n")
}

/// Why `raw` is no filter: it is one expression, so its brackets close what
/// they open and nothing else.
pub(super) fn raw_fault(raw: &str) -> Option<(&'static str, String)> {
    super::expression_fault(raw, "a YARA-L expression", |raw| {
        let mut depth = 0_i64;
        for (_, token) in tokens(raw) {
            match token {
                "(" => depth += 1,
                ")" => depth -= 1,
                _ => {}
            }
            if depth < 0 {
                return false;
            }
        }
        depth == 0 && opentide_yaral::parses(&rule(&format!("not ({raw})")))
    })
}

/// The errors the language check finds in the `events` `text`, by code and
/// message.
pub(super) fn errors(text: &str) -> Vec<(String, String)> {
    opentide_yaral::diagnostics(&rule(text), &Context::SECTIONS)
        .into_iter()
        .filter(|diagnostic| diagnostic.severity == Severity::Error)
        .map(|diagnostic| (diagnostic.code, diagnostic.message))
        .collect()
}
