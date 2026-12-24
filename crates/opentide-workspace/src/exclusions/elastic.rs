//! The entries of an Elastic rule that takes `filters` (every type but `esql`
//! and `machine_learning`): one negated filter of the rule, a `bool` `should`
//! with one clause per entry (elastic-1.0, "Exclusions"). Kibana's exception
//! items compare a keyword with case, so none is written.
//!
//! A string is `term` or `wildcard` with `case_insensitive`, a number, a
//! boolean or a network a plain `term`. On analysed `text` the compared value
//! is one token of the field, so a field ECS types as text is refused.
//!
//! Verus: out of scope (rule 3): builds one JSON clause per condition, held by the spec's goldens

use opentide_core::json::Json;
use opentide_schema::objects::platform::exclusion::{Condition, Literal, Operator};

use super::{Refusal, Term};

/// The filter of `terms`' clauses, as JSON; empty with none.
pub(super) fn assemble(terms: &[Term<'_>]) -> String {
    let clauses: Vec<Json> = terms
        .iter()
        .filter_map(|term| match term {
            Term::Clause(clause) => Some(clause.clone()),
            Term::Matched(_) | Term::Raw(_) => None,
        })
        .collect();
    if clauses.is_empty() {
        return String::new();
    }
    Json::object([
        (
            "meta",
            Json::object([
                ("alias", Json::str("opentide exclusions")),
                ("disabled", Json::Bool(false)),
                ("negate", Json::Bool(true)),
                ("type", Json::str("custom")),
            ]),
        ),
        ("query", any(clauses)),
    ])
    .to_compact()
}

/// An entry's conditions as one clause, all of which hold.
pub(super) fn entry(clauses: Vec<Json>) -> Json {
    Json::object([("bool", Json::object([("filter", Json::Array(clauses))]))])
}

fn any(clauses: Vec<Json>) -> Json {
    Json::object([(
        "bool",
        Json::object([
            ("should", Json::Array(clauses)),
            ("minimum_should_match", Json::Int(1)),
        ]),
    )])
}

pub(super) fn clause(condition: &Condition) -> Result<Json, Refusal> {
    let field = condition.field.as_str();
    if opentide_ecs::field(field)
        .is_some_and(|known| matches!(known.type_name.as_str(), "text" | "match_only_text"))
    {
        return Err(Refusal::operator(format!(
            "`{field}`, which is analysed text"
        )));
    }
    let leaf = |kind: &str, value: Json, caseless: bool| {
        let mut test = vec![("value", value)];
        if caseless {
            test.push(("case_insensitive", Json::Bool(true)));
        }
        Json::object([(kind, Json::object([(field, Json::object(test))]))])
    };
    let wildcard = |value: &str, before: &str, after: &str| {
        let mut body = String::from(before);
        for c in value.chars() {
            if matches!(c, '\\' | '*' | '?') {
                body.push('\\');
            }
            body.push(c);
        }
        body.push_str(after);
        vec![leaf("wildcard", Json::str(&body), true)]
    };
    let mut clauses = match &condition.operator {
        Operator::Is(values) => values
            .iter()
            .map(|value| match value {
                Literal::Str(text) => leaf("term", Json::str(text), true),
                Literal::Bool(flag) => leaf("term", Json::Bool(*flag), false),
                Literal::Int(integer) => leaf("term", Json::Int(*integer), false),
                Literal::Float(float) => leaf("term", Json::from(*float), false),
            })
            .collect(),
        Operator::Cidr(ranges) => ranges
            .iter()
            .map(|range| leaf("term", Json::str(range), false))
            .collect(),
        Operator::Contains(value) => wildcard(value, "*", "*"),
        Operator::StartsWith(value) => wildcard(value, "", "*"),
        Operator::EndsWith(value) => wildcard(value, "*", ""),
    };
    Ok(match clauses.pop() {
        Some(one) if clauses.is_empty() => one,
        Some(last) => {
            clauses.push(last);
            any(clauses)
        }
        None => any(clauses),
    })
}
