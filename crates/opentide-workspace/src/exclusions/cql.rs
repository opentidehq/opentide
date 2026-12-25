//! CrowdStrike Query Language: `<query>`, then one `| !((E1) or (E2))`, one
//! `| !cidr(…)` per `cidr` entry, then each `raw` stage (crowdstrike-1.0,
//! "Exclusions").
//!
//! `=` compares with case and its `*` has no escape, so a string is a regular
//! expression with the flag `i`. A function is never joined to a filter by
//! `and` or `or`, so a network is a stage of its own.
//!
//! Verus: out of scope (rule 5): writes each value as LogScale's filters read it, held by the spec's goldens

use opentide_core::Severity;
use opentide_core::codes;
use opentide_core::stitched::Stitched;
use opentide_cql::{Profile, SyntaxKind, SyntaxNode, parser};
use opentide_schema::objects::platform::exclusion::{Condition, Literal, Operator};

use super::{Refusal, Term};

/// What `/…/` reads of its own.
const ESCAPED: &[(char, &str)] = &[('/', "\\/")];

/// The functions that only keep or drop events: LogScale's Filtering Query
/// Functions, all negatable but `sample` and `array:filter`
/// (<https://library.humio.com/crowdstrike-query-language/functions-filter.html>).
const FILTERS: &[&str] = &[
    "array:contains",
    "array:exists",
    "array:regex",
    "cidr",
    "hashMatch",
    "in",
    "match",
    "matchAsArray",
    "objectArray:exists",
    "regex",
    "selfJoinFilter",
    "test",
    "text:contains",
    "text:endsWith",
    "text:startsWith",
    "wildcard",
];

pub(super) fn assemble<'q>(base: &'q str, terms: &[Term<'_>]) -> Stitched<'q> {
    let written = base.trim_end();
    let mut query = Stitched::around(base).query(0, written.len());
    // A query may end with the `|` of the stage that follows.
    let mut pipe = if opentide_cql::ending(written).trailing_pipe {
        "\n"
    } else {
        "\n| "
    };
    let mut joined = false;
    for (at, term) in terms.iter().enumerate() {
        if let Term::Matched(text) = term {
            query = if joined {
                query.glue(" or ")
            } else {
                query.glue(pipe).glue("!(")
            };
            query = query.entry(at, text);
            joined = true;
        }
    }
    if joined {
        query = query.glue(")");
        pipe = "\n| ";
    }
    let networks = terms
        .iter()
        .enumerate()
        .filter_map(|(at, term)| match term {
            Term::Stage(stage) => Some((at, stage.as_str())),
            _ => None,
        });
    let raws = terms
        .iter()
        .enumerate()
        .filter_map(|(at, term)| match term {
            Term::Raw(raw) => Some((at, raw.trim().trim_start_matches('|').trim_start())),
            _ => None,
        });
    for (at, stage) in networks.chain(raws) {
        query = query.glue(pipe).entry(at, stage);
        // A `raw` may end with `|` too.
        pipe = if opentide_cql::ending(stage).trailing_pipe {
            "\n"
        } else {
            "\n| "
        };
    }
    query
}

/// The stage, without its `|`, of an entry whose one condition is a network.
pub(super) fn network_stage(conditions: &[Condition]) -> Option<String> {
    let [condition] = conditions else {
        return None;
    };
    let Operator::Cidr(ranges) = &condition.operator else {
        return None;
    };
    let ranges: Vec<String> = ranges
        .iter()
        .map(|range| format!("\"{}\"", super::network(range)))
        .collect();
    Some(format!(
        "!cidr({}, subnet=[{}])",
        condition.field,
        ranges.join(", ")
    ))
}

pub(super) fn predicate(condition: &Condition) -> Result<String, Refusal> {
    let field = &condition.field;
    let pattern = |value: &str, before: &str, after: &str| {
        let value = super::regex_literal(value, ESCAPED);
        format!("{field}=/{before}{value}{after}/i")
    };
    Ok(match &condition.operator {
        Operator::Is(values) => {
            let parts: Vec<String> = values
                .iter()
                .map(|value| match value {
                    Literal::Str(value) => pattern(value, "^", "$"),
                    other => format!("{field}={}", super::scalar(other)),
                })
                .collect();
            super::any_of(&parts, " or ")
        }
        Operator::Contains(value) => pattern(value, "", ""),
        Operator::StartsWith(value) => pattern(value, "^", ""),
        Operator::EndsWith(value) => pattern(value, "", "$"),
        Operator::Cidr(_) => {
            return Err(Refusal::operator(
                "`cidr` beside another condition: CQL joins no function to a filter, so a \
                 network is the one condition of its entry"
                    .to_owned(),
            ));
        }
    })
}

/// Why `raw` is no filter: it is stages of filters and filter functions, and
/// it parses.
pub(super) fn raw_fault(raw: &str) -> Option<(&'static str, String)> {
    let raw = raw.trim();
    if !raw.starts_with('|') {
        return Some((
            codes::EXCLUSION_NOT_A_FILTER,
            "does not start with `|`, so it continues the query's last stage".to_owned(),
        ));
    }
    let (root, parse) = parser::parse(raw);
    if !parse.errors.is_empty() {
        return Some((
            codes::EXCLUSION_QUERY,
            "does not parse as CQL stages".to_owned(),
        ));
    }
    let stages = root
        .children()
        .find(|node| node.kind() == SyntaxKind::PIPELINE)?;
    let other = stages.children().find(|stage| !filters(stage))?;
    let written = other.text().to_string();
    let verb = written
        .split(|c: char| c.is_whitespace() || c == '(')
        .next()
        .unwrap_or_default();
    Some((
        codes::EXCLUSION_NOT_A_FILTER,
        format!(
            "holds `{verb}`: only filters and filter functions (`in`, `cidr`, `match`, `regex`) \
             only remove events"
        ),
    ))
}

/// Whether `stage` only removes events.
fn filters(stage: &SyntaxNode) -> bool {
    match stage.kind() {
        SyntaxKind::AND_FILTER
        | SyntaxKind::OR_FILTER
        | SyntaxKind::NOT_FILTER
        | SyntaxKind::PARENTHESIZED_FILTER
        | SyntaxKind::FIELD_FILTER
        | SyntaxKind::FREE_TEXT
        | SyntaxKind::BOOLEAN => true,
        // `F =~ in(…)` hands the function its field.
        SyntaxKind::NEGATED_FUNCTION_CALL | SyntaxKind::FIELD_SHORTHAND => stage
            .children()
            .filter(|node| {
                matches!(
                    node.kind(),
                    SyntaxKind::FUNCTION_CALL | SyntaxKind::NEGATED_FUNCTION_CALL
                )
            })
            .last()
            .is_some_and(|call| filters(&call)),
        SyntaxKind::FUNCTION_CALL => stage
            .children()
            .find(|node| node.kind() == SyntaxKind::FUNCTION_NAME)
            .is_some_and(|name| {
                let name = name.text().to_string();
                FILTERS.iter().any(|own| own.eq_ignore_ascii_case(&name))
            }),
        _ => false,
    }
}

/// The errors the language check finds in `query`, by code and message.
pub(super) fn errors(query: &str) -> Vec<(String, String)> {
    opentide_cql::analyze_with(query, &Profile::CORRELATION_RULE)
        .diagnostics
        .into_iter()
        .filter(|diagnostic| diagnostic.severity == Severity::Error)
        .map(|diagnostic| (diagnostic.code, diagnostic.message))
        .collect()
}

#[cfg(test)]
mod tests {
    use opentide_core::codes;
    use opentide_core::json::Json;
    use opentide_schema::platforms::PlatformId;

    use super::{errors, raw_fault};
    use crate::exclusions::{Target, compile_written};

    fn compiled(entries: &str) -> Result<String, Vec<String>> {
        let entries = entries.replace("{\"name", "{\"reason\": \"r\", \"owner\": \"o\", \"name");
        let entries = Json::parse(&entries).expect("json");
        let target = Target::of(PlatformId::Crowdstrike, None, "rule r");
        compile_written(
            "#event_simpleName=ProcessRollup2\n",
            Some(&entries),
            &target,
            "prod",
            jiff::civil::date(2026, 1, 1),
        )
        .map_err(|findings| findings.into_iter().map(|f| f.message).collect())
    }

    #[test]
    fn the_matches_are_one_negated_filter_then_each_network_and_raw_is_a_stage() {
        let entries = r#"[
            {"name": "a", "raw": " | UserName=svc "},
            {"name": "b", "match": [{"field": "aip", "cidr": ["10.0.0.0/8", "192.0.2.1"]}]},
            {"name": "c", "match": [
                {"field": "f", "is": ["a/b.exe", 4]},
                {"field": "g", "contains": "x"}]},
            {"name": "d", "match": [
                {"field": "h", "starts_with": "y"},
                {"field": "i", "ends_with": "z"}]}
        ]"#;
        assert_eq!(
            compiled(entries),
            Ok(concat!(
                "#event_simpleName=ProcessRollup2\n",
                r"| !(((f=/^a\/b\.exe$/i or f=4) and g=/x/i) or (h=/^y/i and i=/z$/i))",
                "\n| !cidr(aip, subnet=[\"10.0.0.0/8\", \"192.0.2.1/32\"])",
                "\n| UserName=svc",
            )
            .into())
        );
    }

    #[test]
    fn a_raw_that_ends_with_a_pipe_takes_no_second_one_from_the_next() {
        let entries = r#"[{"name": "a", "raw": "| x=1 |"}, {"name": "b", "raw": "| y=2"}]"#;
        assert_eq!(
            compiled(entries),
            Ok("#event_simpleName=ProcessRollup2\n| x=1 |\ny=2".into())
        );
    }

    #[test]
    fn a_network_beside_another_condition_is_refused() {
        let entries = r#"[{"name": "a", "match": [
            {"field": "aip", "cidr": ["10.0.0.0/8"]}, {"field": "f", "is": "x"}]}]"#;
        assert_eq!(
            compiled(entries),
            Err(vec![
                "exclusion `a`: crowdstrike cannot compile `cidr` beside another condition: CQL \
                 joins no function to a filter, so a network is the one condition of its entry"
                    .into()
            ])
        );
    }

    #[test]
    fn a_raw_of_filters_and_filter_functions_is_taken() {
        for raw in [
            "| a=1",
            "| a=1 b=2",
            "| a=1 or b=2",
            "| not a=1",
            "| (a=1)",
            "| \"text\"",
            "| true",
            "| in(a, values=[x, y])",
            "| CIDR(aip, subnet=\"10.0.0.0/8\")",
            "| !in(a, values=[x])",
            "| a =~ in(values=[x])",
            "| a =~ !in(values=[x])",
            "  | a=1 | in(b, values=[x]) |",
        ] {
            assert_eq!(raw_fault(raw), None, "{raw}");
        }
    }

    #[test]
    fn a_raw_stage_that_does_more_than_remove_events_is_named() {
        for (raw, verb) in [
            ("| count()", "count"),
            ("| a=1 | groupBy(a)", "groupBy"),
            ("| x := 1", "x"),
            ("| !sample()", "!sample"),
            ("| a =~ lower()", "a"),
            ("| a=1 | [count()]", "[count"),
        ] {
            assert_eq!(
                raw_fault(raw),
                Some((
                    codes::EXCLUSION_NOT_A_FILTER,
                    format!(
                        "holds `{verb}`: only filters and filter functions (`in`, `cidr`, \
                         `match`, `regex`) only remove events"
                    )
                )),
                "{raw}"
            );
        }
    }

    #[test]
    fn a_raw_that_starts_no_stage_or_does_not_parse_says_which() {
        assert_eq!(
            raw_fault("a=1"),
            Some((
                codes::EXCLUSION_NOT_A_FILTER,
                "does not start with `|`, so it continues the query's last stage".into()
            ))
        );
        assert_eq!(
            raw_fault("| (a=1"),
            Some((
                codes::EXCLUSION_QUERY,
                "does not parse as CQL stages".into()
            ))
        );
    }

    #[test]
    fn the_language_check_reports_the_errors_of_a_query_and_of_no_other() {
        assert_eq!(errors("a=1"), Vec::new());
        let found = errors("(a=1");
        assert_eq!(
            found
                .iter()
                .map(|(code, message)| (code.as_str(), message.as_str()))
                .collect::<Vec<_>>(),
            [("cql_parse_error", "CQL syntax error: missing `)`")]
        );
    }
}
