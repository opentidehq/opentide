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
        pipe = "\n| ";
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
