//! KQL (Microsoft Sentinel, Defender): `let` statements, the query, one
//! `| where not((E1) or (E2))`, then each `raw` stage.
//!
//! The filter reads the rows the query returns, so a column the query's own
//! `summarize` or `project` family removed is one Kusto does not know, which
//! fails the whole query: such an entry is refused.
//!
//! Verus: out of scope (rule 1): lays out filter text; the quoting is `kql_string`'s, on the proved escape table, and what the query keeps is Kusto's to say

use indexmap::IndexMap;
use opentide_core::Severity;
use opentide_core::stitched::Stitched;
use opentide_kql::{Dialect, filters, kql_string};
use opentide_schema::objects::platform::exclusion::{Condition, Literal, Operator};
use opentide_schema::platforms::PlatformId;

use super::{Bound, Term};
use crate::validate::exclusions::kql_real;

pub(super) fn assemble<'q>(
    base: &'q str,
    lets: &IndexMap<String, Bound>,
    terms: &[Term<'_>],
) -> Stitched<'q> {
    let mut query = Stitched::around(base);
    for (name, bound) in lets {
        let written = format!("let {name} = {};\n", bound.literal);
        query = query.entry(bound.entry, &written);
    }
    super::stages(query, base, ["| where not(", " or ", ")"], terms)
}

/// One condition in KQL. Text compares without case (`=~`, `in~`); numbers
/// and booleans, which have none and which `=~` does not take, with `==` and
/// `in`. A comparison that answers null on a missing value (a number, a
/// boolean, an address) is in `coalesce(..., false)`, since `not(null)` is null
/// and `where` drops the row.
pub(super) fn predicate(condition: &Condition) -> String {
    let field = field(&condition.field);
    // A property of a dynamic column is compared as text.
    let text = if condition.field.contains('.') {
        format!("tostring({field})")
    } else {
        field.clone()
    };
    match &condition.operator {
        Operator::Is(values) => {
            let (strings, others): (Vec<&Literal>, Vec<&Literal>) = values
                .iter()
                .partition(|value| matches!(value, Literal::Str(_)));
            let strings: Vec<String> = strings.into_iter().map(literal).collect();
            let others: Vec<String> = others.into_iter().map(literal).collect();
            let mut parts = Vec::new();
            match strings.as_slice() {
                [] => {}
                [one] => parts.push(format!("{text} =~ {one}")),
                many => parts.push(format!("{text} in~ ({})", many.join(", "))),
            }
            match others.as_slice() {
                [] => {}
                [one] => parts.push(format!("coalesce({field} == {one}, false)")),
                many => parts.push(format!("coalesce({field} in ({}), false)", many.join(", "))),
            }
            super::any_of(&parts, " or ")
        }
        Operator::Contains(value) => format!("{text} contains {}", kql_string(value)),
        Operator::StartsWith(value) => format!("{text} startswith {}", kql_string(value)),
        Operator::EndsWith(value) => format!("{text} endswith {}", kql_string(value)),
        Operator::Cidr(ranges) => {
            // KQL has one function per address family.
            let (v6, v4): (Vec<&String>, Vec<&String>) =
                ranges.iter().partition(|range| range.contains(':'));
            let parts: Vec<String> = [("ipv4_is_in_any_range", v4), ("ipv6_is_in_any_range", v6)]
                .into_iter()
                .filter(|(_, ranges)| !ranges.is_empty())
                .map(|(function, ranges)| {
                    let ranges: Vec<String> =
                        ranges.into_iter().map(|range| kql_string(range)).collect();
                    format!("coalesce({function}({text}, {}), false)", ranges.join(", "))
                })
                .collect();
            super::any_of(&parts, " or ")
        }
    }
}

/// A field as KQL takes it: a column, then the properties read of it. Each
/// name is bare when it is a plain identifier, else bracketed (`['where']`).
fn field(name: &str) -> String {
    let mut written = String::new();
    for (at, part) in name.split('.').enumerate() {
        if filters::is_identifier(part) {
            if at > 0 {
                written.push('.');
            }
            written.push_str(part);
        } else {
            let part = part.replace('\\', "\\\\").replace('\'', "\\'");
            written.push_str(&format!("['{part}']"));
        }
    }
    written
}

fn literal(value: &Literal) -> String {
    match value {
        Literal::Bool(flag) => flag.to_string(),
        Literal::Int(integer) => integer.to_string(),
        Literal::Float(float) => kql_real(*float),
        Literal::Str(text) => kql_string(text),
    }
}

/// The first condition on a column `base` no longer has where the filter
/// lands, by index, and why.
pub(super) fn removed_column(
    base: &str,
    conditions: &[Condition],
    platform: PlatformId,
) -> Option<(usize, String)> {
    conditions.iter().enumerate().find_map(|(at, condition)| {
        let written = condition.field.as_str();
        // `a.b` is the property `b` of the column `a`.
        let column = written.split('.').next().unwrap_or(written);
        let stage = opentide_kql::schema::removing_operator(base, column)?;
        let kept = opentide_kql::output::output(base, Dialect::for_platform(platform.as_str()))
            .filter(|output| output.complete && !output.columns.is_empty())
            .map_or_else(String::new, |output| {
                let mut named: Vec<String> = output
                    .columns
                    .iter()
                    .map(|c| format!("`{}`", c.name))
                    .collect();
                named.dedup();
                format!(", one of {}", named.join(", "))
            });
        Some((
            at,
            format!(
                "`{column}` is no column after the query's `{stage}`, so KQL would fail with \
                 an unknown column: exclude on a column the query still has{kept}, or filter \
                 `{column}` in the query before `{stage}`"
            ),
        ))
    })
}

/// The errors the language check finds in `query`, by code and message.
pub(super) fn errors(query: &str, platform: PlatformId) -> Vec<(String, String)> {
    let dialect = Dialect::for_platform(platform.as_str());
    opentide_kql::analyze(query, dialect)
        .diagnostics
        .into_iter()
        .filter(|diagnostic| diagnostic.severity == Severity::Error)
        .map(|diagnostic| (diagnostic.code, diagnostic.message))
        .collect()
}

#[cfg(test)]
mod tests {
    use opentide_schema::objects::platform::exclusion::{Condition, Literal, Operator};
    use opentide_schema::platforms::PlatformId;

    use super::{field, predicate, removed_column};

    fn written(operator: Operator) -> String {
        predicate(&Condition {
            field: "f".to_owned(),
            operator,
        })
    }

    #[test]
    fn each_value_is_written_as_its_kql_literal() {
        let values = vec![
            Literal::Str("a".into()),
            Literal::Bool(true),
            Literal::Int(-2),
            Literal::Float(1.5),
        ];
        assert_eq!(
            written(Operator::Is(values)),
            r#"(f =~ "a" or coalesce(f in (true, -2, 1.5), false))"#
        );
    }

    #[test]
    fn a_network_is_searched_by_the_function_of_each_family_it_has() {
        let cidr = |ranges: &[&str]| {
            written(Operator::Cidr(
                ranges.iter().map(|range| (*range).to_owned()).collect(),
            ))
        };
        assert_eq!(
            cidr(&["10.0.0.0/8"]),
            r#"coalesce(ipv4_is_in_any_range(f, "10.0.0.0/8"), false)"#
        );
        assert_eq!(
            cidr(&["fd00::/8"]),
            r#"coalesce(ipv6_is_in_any_range(f, "fd00::/8"), false)"#
        );
    }

    #[test]
    fn the_columns_the_query_still_has_are_named_only_where_all_are_known() {
        let on = |base: &str, column: &str| {
            let conditions = [Condition {
                field: column.to_owned(),
                operator: Operator::Contains("x".into()),
            }];
            removed_column(base, &conditions, PlatformId::Sentinel).map(|(at, why)| {
                (
                    at,
                    why.split_once(": exclude on ")
                        .map(|(_, hint)| hint.to_owned()),
                )
            })
        };
        let hint = |kept: &str| {
            Some((
                0,
                Some(format!(
                    "a column the query still has{kept}, or filter `a` in the query before \
                     `project-away`"
                )),
            ))
        };
        assert_eq!(
            on("print a = 1, b = 2 | project-away a", "a"),
            hint(", one of `b`")
        );
        assert_eq!(
            on("SigninLogs | extend a = 1 | project-away a", "a"),
            hint("")
        );
    }

    #[test]
    fn a_field_is_its_column_then_each_property_read_of_it() {
        assert_eq!(field("Account"), "Account");
        assert_eq!(field("Props.user.name"), "Props.user.name");
        assert_eq!(field("Props.user-name"), "Props['user-name']");
    }
}
