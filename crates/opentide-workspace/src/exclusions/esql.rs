//! ES|QL (Elastic `esql` rules, which take no `filters`): the query, one
//! `| WHERE NOT COALESCE((E1) OR (E2), false)`, then each `raw` stage
//! (elastic-1.0, "Exclusions"). Strings are compared lowered. A comparison
//! with a missing or multivalued field is null, which `COALESCE` turns into a
//! row that stays.
//!
//! The filter reads the rows the query returns, so a field the query's own
//! `STATS`, `KEEP`, `DROP` or `RENAME` removed is an unknown column, which
//! fails the whole query: such an entry is refused.
//!
//! Verus: out of scope (rule 5): writes each value as ES|QL reads it, held by the spec's goldens

use opentide_core::Severity;
use opentide_core::codes;
use opentide_core::escape::{self, Escapes};
use opentide_esql::SyntaxKind;
use opentide_schema::objects::platform::exclusion::{Condition, Literal, Operator};

use super::{Refusal, Term};

/// What `"…"` escapes.
const QUOTED: Escapes = Escapes {
    escape: '\\',
    named: &[('\\', '\\'), ('"', '"')],
};

pub(super) fn assemble(base: &str, terms: &[Term<'_>]) -> String {
    let matched: Vec<&str> = terms
        .iter()
        .filter_map(|term| match term {
            Term::Matched(text) => Some(text.as_str()),
            Term::Raw(_) | Term::Clause(_) => None,
        })
        .collect();
    let mut query = base.trim_end().to_owned();
    if !matched.is_empty() {
        query.push_str(&format!(
            "\n| WHERE NOT COALESCE({}, false)",
            matched.join(" OR ")
        ));
    }
    for term in terms {
        if let Term::Raw(raw) = term {
            query.push('\n');
            query.push_str(raw.trim());
        }
    }
    query
}

pub(super) fn predicate(condition: &Condition) -> Result<String, Refusal> {
    let field = &condition.field;
    let lowered = format!("TO_LOWER(TO_STRING({field}))");
    let quoted = |value: &str| format!("\"{}\"", escape::write(&QUOTED, value));
    let text = |value: &str| quoted(&value.to_lowercase());
    Ok(match &condition.operator {
        Operator::Is(values) => {
            let strings: Vec<String> = values
                .iter()
                .filter_map(|value| match value {
                    Literal::Str(value) => Some(text(value)),
                    _ => None,
                })
                .collect();
            let mut parts = match strings.as_slice() {
                [] => Vec::new(),
                [one] => vec![format!("{lowered} == {one}")],
                many => vec![format!("{lowered} IN ({})", many.join(", "))],
            };
            parts.extend(
                values
                    .iter()
                    .filter(|value| !matches!(value, Literal::Str(_)))
                    .map(|value| format!("{field} == {}", super::scalar(value))),
            );
            super::any_of(&parts, " OR ")
        }
        Operator::Contains(value) => format!("LOCATE({lowered}, {}) > 0", text(value)),
        Operator::StartsWith(value) => format!("STARTS_WITH({lowered}, {})", text(value)),
        Operator::EndsWith(value) => format!("ENDS_WITH({lowered}, {})", text(value)),
        Operator::Cidr(ranges) => {
            let ranges: Vec<String> = ranges.iter().map(|range| quoted(range)).collect();
            format!("CIDR_MATCH({field}, {})", ranges.join(", "))
        }
    })
}

/// The first condition on a field `base` no longer has where the filter lands,
/// by index, and why.
pub(super) fn removed_column(base: &str, conditions: &[Condition]) -> Option<(usize, String)> {
    conditions.iter().enumerate().find_map(|(at, condition)| {
        let field = condition.field.as_str();
        if !opentide_esql::removes_column(base, field) {
            return None;
        }
        let stage = removing_stage(base, field)?;
        let kept = opentide_esql::output_columns(base).map_or_else(String::new, |columns| {
            let named: Vec<String> = columns.iter().map(|name| format!("`{name}`")).collect();
            format!(", one of {}", named.join(", "))
        });
        Some((
            at,
            format!(
                "`{field}` is no column after the query's `{stage}`, so ES|QL would fail with \
                 an unknown column: exclude on a column the query still has{kept}, or filter \
                 `{field}` in the query before `{stage}`"
            ),
        ))
    })
}

/// The command of `base` after which `name` is gone for good, such as `STATS`.
fn removing_stage(base: &str, name: &str) -> Option<String> {
    let query = opentide_esql::syntax_tree(base)
        .descendants()
        .find(|node| node.kind() == SyntaxKind::QUERY)?;
    let mut removed_by = None;
    for command in query.children().skip(1) {
        let end = usize::from(command.text_range().end());
        if !opentide_esql::removes_column(base.get(..end)?, name) {
            removed_by = None;
        } else if removed_by.is_none() {
            let written = command.text().to_string();
            removed_by = written
                .trim_start()
                .trim_start_matches('|')
                .split_whitespace()
                .next()
                .map(str::to_ascii_uppercase);
        }
    }
    removed_by
}

/// Why `raw` is no filter: it is `| WHERE` stages, and it parses.
pub(super) fn raw_fault(raw: &str) -> Option<(&'static str, String)> {
    let raw = raw.trim();
    if !raw.starts_with('|') {
        return Some((
            codes::EXCLUSION_NOT_A_FILTER,
            "does not start with `|`, so it continues the query's last stage".to_owned(),
        ));
    }
    // The stages are read after a source command, as they stand in a query.
    let query = format!("FROM logs\n{raw}");
    if !opentide_esql::parses(&query) {
        return Some((
            codes::EXCLUSION_QUERY,
            "does not parse as ES|QL stages".to_owned(),
        ));
    }
    let other = opentide_esql::syntax_tree(&query)
        .descendants()
        .find(|node| node.kind() == SyntaxKind::QUERY)?
        .children()
        .skip(1)
        .find(|command| command.kind() != SyntaxKind::WHERE_COMMAND)?;
    let written = other.text().to_string();
    let verb = written
        .trim_start_matches('|')
        .split_whitespace()
        .next()
        .unwrap_or_default();
    Some((
        codes::EXCLUSION_NOT_A_FILTER,
        format!("holds `{verb}`: only `WHERE` stages are filters"),
    ))
}

/// The errors the language check finds in `query`, by code and message.
pub(super) fn errors(query: &str) -> Vec<(String, String)> {
    opentide_esql::analyze(query)
        .diagnostics
        .into_iter()
        .filter(|diagnostic| diagnostic.severity == Severity::Error)
        .map(|diagnostic| (diagnostic.code, diagnostic.message))
        .collect()
}
