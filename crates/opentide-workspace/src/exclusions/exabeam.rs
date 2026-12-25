//! Exabeam Query Language: `(<query>) AND NOT ((E1) OR (E2))`, into every
//! `sequences[].query` (exabeam-1.0, "Exclusions").
//!
//! `:` matches a token of a text and `==` compares with case, so a string is an
//! anchored `RGXi`, and an unquoted number or boolean is written only where the
//! catalogue does not type the field as something else. Exabeam joins a context
//! table lookup by `AND` or `AND NOT` only, so a `raw` that has one is a negated
//! group of its own.
//!
//! Verus: out of scope (rule 5): writes each value as Exabeam's search syntax reads it, held by the spec's goldens

use opentide_core::Severity;
use opentide_core::codes;
use opentide_core::stitched::Stitched;
use opentide_exabeam::catalog::{Catalog, FieldKind};
use opentide_exabeam::{Context, SyntaxKind};
use opentide_schema::objects::platform::exclusion::{Condition, Literal, Operator};

use super::{Refusal, Term};

/// What a string of the query reads as an escape of its own, as RE2 writes it.
const ESCAPED: &[(char, &str)] = &[('\\', "\\x5c"), ('"', "\\x22")];

pub(super) fn assemble<'q>(base: &'q str, terms: &[Term<'_>]) -> Stitched<'q> {
    let from = base.len() - base.trim_start().len();
    let mut query = Stitched::around(base)
        .glue("(")
        .query(from, from + base.trim().len())
        .glue(")");
    let mut joined = false;
    for (at, term) in terms.iter().enumerate() {
        let written = match term {
            Term::Matched(text) => text.clone(),
            Term::Raw(raw) if !is_lookup(raw) => format!("({})", raw.trim()),
            Term::Raw(_) | Term::Stage(_) | Term::Clause(_) => continue,
        };
        query = query
            .glue(if joined { " OR " } else { " AND NOT (" })
            .entry(at, &written);
        joined = true;
    }
    if joined {
        query = query.glue(")");
    }
    for (at, term) in terms.iter().enumerate() {
        if let Term::Raw(raw) = term
            && is_lookup(raw)
        {
            query = query
                .glue(" AND NOT (")
                .entry(at, &format!("({})", raw.trim()))
                .glue(")");
        }
    }
    query
}

/// Whether `raw` looks a value up in a context table.
fn is_lookup(raw: &str) -> bool {
    opentide_exabeam::syntax_tree(raw.trim()).is_some_and(|tree| {
        tree.descendants()
            .any(|node| node.kind() == SyntaxKind::CONTEXT_TERM)
    })
}

pub(super) fn predicate(condition: &Condition) -> Result<String, Refusal> {
    let field = &condition.field;
    let kind = Catalog::cached().field(field).map(|field| field.kind());
    let pattern = |value: &str, before: &str, after: &str| {
        text(field, kind)?;
        let value = super::regex_literal(value, ESCAPED);
        Ok(format!("{field}:RGXi(\"{before}{value}{after}\")"))
    };
    let parts = match &condition.operator {
        Operator::Is(values) => values
            .iter()
            .map(|value| match value {
                Literal::Str(value) => pattern(value, "^", "$"),
                other => {
                    unquoted(field, kind, other)?;
                    Ok(format!("{field}:{}", super::scalar(other)))
                }
            })
            .collect::<Result<Vec<_>, _>>()?,
        Operator::Contains(value) => vec![pattern(value, "", "")?],
        Operator::StartsWith(value) => vec![pattern(value, "^", "")?],
        Operator::EndsWith(value) => vec![pattern(value, "", "$")?],
        Operator::Cidr(ranges) => {
            super::ipv4_only(ranges)?;
            if kind.is_some_and(|kind| kind != FieldKind::Ip) {
                return Err(Refusal::operator(format!(
                    "`cidr` on `{field}`, which holds no IP address"
                )));
            }
            ranges
                .iter()
                .map(|range| format!("{field}:[{}]", super::network(range)))
                .collect()
        }
    };
    Ok(super::any_of(&parts, " OR "))
}

/// Refuses a string compared with a field that holds none.
fn text(field: &str, kind: Option<FieldKind>) -> Result<(), Refusal> {
    let holds = match kind {
        Some(FieldKind::Number) => "a number: write the value without quotes",
        Some(FieldKind::Boolean) => "a boolean: write `true` or `false` without quotes",
        Some(FieldKind::Datetime) => "a time",
        Some(FieldKind::String | FieldKind::Ip | FieldKind::Other) | None => return Ok(()),
    };
    Err(Refusal::operator(format!(
        "a string compared with `{field}`, which holds {holds}"
    )))
}

/// Refuses a number or a boolean compared with a field that holds another
/// type: `:` would match it as one token of a longer text.
fn unquoted(field: &str, kind: Option<FieldKind>, value: &Literal) -> Result<(), Refusal> {
    let own = match value {
        Literal::Bool(_) => FieldKind::Boolean,
        _ => FieldKind::Number,
    };
    if kind.is_none_or(|kind| kind == own) {
        return Ok(());
    }
    let value = super::scalar(value);
    Err(Refusal::operator(format!(
        "`{value}` without quotes on `{field}`, which would match it as one word of a longer \
         value: write `\"{value}\"`"
    )))
}

/// Why `raw` is no filter.
pub(super) fn raw_fault(raw: &str) -> Option<(&'static str, String)> {
    super::expression_fault(raw, "Exabeam Query Language", opentide_exabeam::parses).or_else(|| {
        errors(raw.trim())
            .iter()
            .any(|(code, _)| code == "exabeam_advanced_in_rule")
            .then(|| {
                (
                    codes::EXCLUSION_NOT_A_FILTER,
                    "is a search, not a filter: a rule takes no `SELECT` and no pipe".to_owned(),
                )
            })
    })
}

/// The errors the language check finds in `query`, by code and message.
pub(super) fn errors(query: &str) -> Vec<(String, String)> {
    opentide_exabeam::analyze_with(query, &Context::RULE)
        .diagnostics
        .into_iter()
        .filter(|diagnostic| diagnostic.severity == Severity::Error)
        .map(|diagnostic| (diagnostic.code, diagnostic.message))
        .collect()
}

#[cfg(test)]
mod tests {
    use opentide_schema::objects::platform::exclusion::{Condition, Literal, Operator};

    use super::{Term, assemble, errors, predicate, raw_fault};

    fn written(field: &str, operator: Operator) -> Result<String, String> {
        predicate(&Condition {
            field: field.into(),
            operator,
        })
        .map_err(|refused| refused.why)
    }

    fn is(value: Literal) -> Operator {
        Operator::Is(vec![value])
    }

    #[test]
    fn a_value_is_written_as_the_field_holds_it() {
        let text = |value: &str| is(Literal::Str(value.into()));
        assert_eq!(
            written("user", text("a.b")),
            Ok(r#"user:RGXi("^a\.b$")"#.into())
        );
        assert_eq!(
            written("attachment_count", is(Literal::Int(42))),
            Ok("attachment_count:42".into())
        );
        assert_eq!(
            written("blocked", is(Literal::Bool(true))),
            Ok("blocked:true".into())
        );
        for (field, holds) in [
            (
                "attachment_count",
                "a number: write the value without quotes",
            ),
            (
                "blocked",
                "a boolean: write `true` or `false` without quotes",
            ),
            ("end_time", "a time"),
        ] {
            assert_eq!(
                written(field, text("1")),
                Err(format!(
                    "a string compared with `{field}`, which holds {holds}"
                ))
            );
        }
        for (field, value, shown) in [
            ("user", Literal::Int(42), "42"),
            ("attachment_count", Literal::Bool(true), "true"),
            ("blocked", Literal::Int(1), "1"),
        ] {
            assert_eq!(
                written(field, is(value)),
                Err(format!(
                    "`{shown}` without quotes on `{field}`, which would match it as one word of a \
                     longer value: write `\"{shown}\"`"
                ))
            );
        }
    }

    #[test]
    fn a_context_table_lookup_is_negated_on_its_own_after_the_other_entries() {
        let terms = [
            Term::Raw(r#" user IN "T"."C" "#),
            Term::Matched("(m)".into()),
            Term::Raw(r#" a:"b" "#),
        ];
        let (query, _) = assemble("  x:1 ", &terms).done();
        assert_eq!(
            query,
            r#"(x:1) AND NOT ((m) OR (a:"b")) AND NOT ((user IN "T"."C"))"#
        );
    }

    #[test]
    fn a_raw_entry_that_is_a_search_is_not_a_filter() {
        assert_eq!(raw_fault(r#"a:"b""#), None);
        assert_eq!(
            raw_fault(r#"a:"b" | SELECT a"#),
            Some((
                "exclusion_not_a_filter",
                "is a search, not a filter: a rule takes no `SELECT` and no pipe".into()
            ))
        );
    }

    #[test]
    fn the_language_check_reports_the_errors_of_a_query_and_of_no_other() {
        assert_eq!(errors(r#"a:"b""#), Vec::new());
        assert_eq!(codes("a:("), ["exabeam_parse_error"]);
    }

    fn codes(query: &str) -> Vec<String> {
        errors(query).into_iter().map(|(code, _)| code).collect()
    }
}
