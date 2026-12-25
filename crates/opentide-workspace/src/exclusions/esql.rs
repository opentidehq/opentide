//! ES|QL (Elastic `esql` rules, which take no `filters`): the query, one
//! `| WHERE NOT COALESCE((E1) OR (E2), false)`, then each `raw` stage
//! (elastic-1.0, "Exclusions"). Strings are compared lowered. A comparison
//! with a missing or multivalued field is null, which `COALESCE` turns into a
//! row that stays.
//!
//! The filter reads the rows the query returns, so a field the query's own
//! `STATS`, `KEEP`, `DROP` or `RENAME` removed is an unknown column, which
//! fails the whole query: such an entry is refused, a `raw` one too. So is a
//! condition that ES|QL cannot run, or that no value satisfies, on a field
//! ECS types and the query does not write itself: `CIDR_MATCH` takes an `ip`,
//! `==` a number or a boolean only on a field of that type, and a string that
//! is no value of the type excludes nothing.
//!
//! Verus: out of scope (rule 5): writes each value as ES|QL reads it, held by the spec's goldens

use opentide_core::Severity;
use opentide_core::codes;
use opentide_core::escape::{self, Escapes};
use opentide_core::stitched::Stitched;
use opentide_ecs::ValueType;
use opentide_esql::SyntaxKind;
use opentide_schema::objects::platform::exclusion::{Condition, Literal, Operator};

use super::{Refusal, Term, elastic};

/// What `"…"` escapes.
const QUOTED: Escapes = Escapes {
    escape: '\\',
    named: &[('\\', '\\'), ('"', '"')],
};

pub(super) fn assemble<'q>(base: &'q str, terms: &[Term<'_>]) -> Stitched<'q> {
    let around = ["| WHERE NOT COALESCE(", " OR ", ", false)"];
    super::stages(Stitched::around(base), base, around, terms)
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
    conditions
        .iter()
        .enumerate()
        .find_map(|(at, condition)| Some((at, removed(base, &condition.field)?)))
}

/// Why `field` is no column where the filter lands.
fn removed(base: &str, field: &str) -> Option<String> {
    if !opentide_esql::removes_column(base, field) {
        return None;
    }
    let stage = removing_stage(base, field)?;
    let kept = opentide_esql::output_columns(base).map_or_else(String::new, |columns| {
        let named: Vec<String> = columns.iter().map(|name| format!("`{name}`")).collect();
        format!(", one of {}", named.join(", "))
    });
    Some(format!(
        "`{field}` is no column after the query's `{stage}`, so ES|QL would fail with an \
         unknown column: exclude on a column the query still has{kept}, or filter `{field}` \
         in the query before `{stage}`"
    ))
}

/// The first column the `WHERE` stages of `raw` read that `base` no longer
/// has, and why.
pub(super) fn removed_in_raw(base: &str, raw: &str) -> Option<String> {
    opentide_esql::filtered_columns(&format!("FROM logs\n{}", raw.trim()))
        .iter()
        .find_map(|field| removed(base, field))
}

/// The first condition on an ECS field whose type cannot run it, by index, and
/// why. A field the query writes itself has the query's type, not ECS's.
pub(super) fn mistyped(base: &str, conditions: &[Condition]) -> Option<(usize, String)> {
    conditions.iter().enumerate().find_map(|(at, condition)| {
        let field = condition.field.as_str();
        let name = opentide_ecs::field(field)?.type_name.as_str();
        let why = type_fault(field, name, &condition.operator)?;
        (!opentide_esql::redefines_column(base, field)).then_some((at, why))
    })
}

/// Why `operator` cannot run on `field`, which ECS types `name`.
fn type_fault(field: &str, name: &str, operator: &Operator) -> Option<String> {
    let value_type = ValueType::of(name);
    match operator {
        Operator::Cidr(_) if name != "ip" => Some(format!(
            "`cidr` on `{field}`, a `{name}` field: `CIDR_MATCH` takes an `ip` field only, so \
             name one, such as `source.ip`, or compare with `is`"
        )),
        Operator::Is(values) => {
            let value_type = value_type?;
            values.iter().find_map(|value| {
                let text = super::scalar(value);
                let comparable = match value {
                    Literal::Str(_) => true,
                    Literal::Bool(_) => value_type == ValueType::Boolean,
                    Literal::Int(_) | Literal::Float(_) => value_type == ValueType::Numeric,
                };
                if !comparable {
                    Some(format!(
                        "`is: {text}` on `{field}`, a `{name}` field: ES|QL fails on `==` \
                         between the two, so write a value of the field's type, a string in quotes"
                    ))
                } else if !elastic::fits(value_type, value) {
                    Some(format!(
                        "`is: {text}` on `{field}`, a `{name}` field, which cannot hold that \
                         value, so it would exclude nothing: write a value of the field's type"
                    ))
                } else {
                    None
                }
            })
        }
        _ => None,
    }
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

#[cfg(test)]
mod tests {
    use opentide_schema::objects::platform::exclusion::{Condition, Literal, Operator};

    use super::{errors, predicate, removed_column};

    fn on(field: &str) -> Condition {
        Condition {
            field: field.into(),
            operator: Operator::Is(vec![Literal::Str("A".into())]),
        }
    }

    #[test]
    fn strings_are_compared_lowered_and_numbers_as_they_are() {
        let condition = Condition {
            field: "code".into(),
            operator: Operator::Is(vec![Literal::Str("Ab".into()), Literal::Int(7)]),
        };
        assert_eq!(
            predicate(&condition).ok(),
            Some(r#"(TO_LOWER(TO_STRING(code)) == "ab" OR code == 7)"#.into())
        );
    }

    #[test]
    fn a_removed_column_names_the_stage_that_removed_it_and_what_is_left() {
        let base = "FROM logs | WHERE a > 1 | STATS c = COUNT(*) BY host | SORT c";
        assert_eq!(removed_column(base, &[on("host"), on("c")]), None);
        assert_eq!(
            removed_column(base, &[on("host"), on("user")]),
            Some((
                1,
                "`user` is no column after the query's `STATS`, so ES|QL would fail with an \
                 unknown column: exclude on a column the query still has, one of `c`, `host`, or \
                 filter `user` in the query before `STATS`"
                    .into()
            ))
        );
    }

    #[test]
    fn the_language_check_reports_the_errors_of_a_query_and_of_no_other() {
        assert_eq!(errors("FROM logs | WHERE a == 1"), Vec::new());
        assert_eq!(codes("FROM logs | WHERE ("), ["esql_parse_error"]);
    }

    fn codes(query: &str) -> Vec<String> {
        errors(query).into_iter().map(|(code, _)| code).collect()
    }
}
