//! The entries of an Elastic rule that takes `filters` (every type but `esql`
//! and `machine_learning`): one negated filter of the rule, a `bool` `should`
//! with one clause per entry (elastic-1.0, "Exclusions"). Kibana's exception
//! items compare a keyword with case, so none is written.
//!
//! A string is `term` or `wildcard` with `case_insensitive`, a number, a
//! boolean or a network a plain `term`, and so is an `is` string with no cased
//! character on a field ECS does not define. On analysed `text` the compared value
//! is one token of the field, so a field ECS types as text is refused.
//!
//! Elasticsearch takes `case_insensitive` and `wildcard` only on the keyword
//! family, and fails the rule's search otherwise. So on an `ip`, number, date
//! or boolean field ECS defines, `is` is a plain `term` of a value of that type
//! and the string operators are refused. A network is searched only on a field
//! ECS types as `ip`: on any other it is literal text, which excludes nothing.
//! A field ECS does not define is compared as a keyword, and a plain `term`
//! also finds the value where the index maps it as `ip`, number or date.
//!
//! Verus: out of scope (rule 3): builds one JSON clause per condition, held by the spec's goldens

use opentide_core::json::Json;
use opentide_core::stitched::Stitched;
use opentide_ecs::ValueType;
use opentide_schema::objects::platform::exclusion::{Condition, Literal, Operator};

use super::{Refusal, Term};

/// The filter of `terms`' clauses, as JSON; empty with none.
pub(super) fn assemble<'q>(base: &'q str, terms: &[Term<'_>]) -> Stitched<'q> {
    let mut filter = Stitched::around(base);
    let clauses = terms
        .iter()
        .enumerate()
        .filter_map(|(at, term)| match term {
            Term::Clause(clause) => Some((at, clause.to_compact())),
            Term::Matched(_) | Term::Stage(_) | Term::Raw(_) => None,
        });
    let around = Json::object([
        (
            "meta",
            Json::object([
                ("alias", Json::str("opentide exclusions")),
                ("disabled", Json::Bool(false)),
                ("negate", Json::Bool(true)),
                ("type", Json::str("custom")),
            ]),
        ),
        ("query", any(Vec::new())),
    ])
    .to_compact();
    // The one list of it is the empty `should`.
    let (before, after) = around.split_once("[]").unwrap_or((&around, ""));
    let mut first = true;
    for (at, clause) in clauses {
        filter = if first {
            filter.glue(before).glue("[")
        } else {
            filter.glue(",")
        };
        filter = filter.entry(at, &clause);
        first = false;
    }
    if first {
        filter
    } else {
        filter.glue("]").glue(after)
    }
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
    let typed = typed(field, &condition.operator)?;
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
    let defined = opentide_ecs::field(field).is_some();
    let mut clauses = match &condition.operator {
        Operator::Is(values) if typed.is_some() => values
            .iter()
            .map(|value| Ok(leaf("term", term_of(field, typed, value)?, false)))
            .collect::<Result<_, Refusal>>()?,
        Operator::Is(values) => values
            .iter()
            .map(|value| match value {
                // With no case to ignore, the plain `term` also runs where the
                // index does not map the field as a keyword (#5725).
                Literal::Str(text) => leaf("term", Json::str(text), defined || has_case(text)),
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

/// Whether a character of `text` has another case.
fn has_case(text: &str) -> bool {
    text.chars()
        .any(|c| !c.to_lowercase().eq([c]) || !c.to_uppercase().eq([c]))
}

/// The type ECS gives `field`, when it is not of the keyword family: `None`
/// for a keyword and for a field ECS does not define. Refuses the operator
/// Elasticsearch cannot run on the field.
fn typed(field: &str, operator: &Operator) -> Result<Option<(&'static str, ValueType)>, Refusal> {
    let known = opentide_ecs::field(field).map(|known| known.type_name.as_str());
    let refused = |why: String| Err(Refusal::operator(why));
    if let Operator::Cidr(_) = operator
        && known != Some("ip")
    {
        return refused(match known {
            Some(name) => format!(
                "`cidr` on `{field}`, a `{name}` field: a network is searched only on an `ip` field"
            ),
            None => format!(
                "`cidr` on `{field}`, which ECS does not define, so it may not be an `ip` field: \
                 name an ECS `ip` field, such as `source.ip`"
            ),
        });
    }
    let Some(name) = known else {
        return Ok(None);
    };
    let value_type = match ValueType::of(name) {
        Some(ValueType::String) if matches!(name, "text" | "match_only_text") => {
            return refused(format!("`{field}`, which is analysed text"));
        }
        Some(ValueType::String) => return Ok(None),
        Some(value_type) => value_type,
        None => {
            return refused(format!(
                "a condition on `{field}`, a `{name}` field: name a keyword, `ip`, number, date \
                 or boolean field"
            ));
        }
    };
    let word = match operator {
        Operator::Contains(_) => "contains",
        Operator::StartsWith(_) => "starts_with",
        Operator::EndsWith(_) => "ends_with",
        Operator::Is(_) | Operator::Cidr(_) => return Ok(Some((name, value_type))),
    };
    let instead = if value_type == ValueType::Ip {
        "`is` or `cidr`"
    } else {
        "`is`"
    };
    refused(format!(
        "`{word}` on `{field}`, a `{name}` field: use {instead}"
    ))
}

/// `value` as a term of a field of `typed`, which is no keyword: a value
/// Elasticsearch cannot read as the type fails the rule's search.
fn term_of(
    field: &str,
    typed: Option<(&str, ValueType)>,
    value: &Literal,
) -> Result<Json, Refusal> {
    let text = super::scalar(value);
    let (name, fits) = match typed {
        Some((name, value_type)) => (name, fits(value_type, value)),
        None => ("keyword", true),
    };
    if !fits {
        return Err(Refusal::operator(format!(
            "`is: {text}` on `{field}`, a `{name}` field, which cannot hold that value"
        )));
    }
    Ok(match value {
        // Elasticsearch reads `true` and `false` in lower case only.
        Literal::Str(text) if name == "boolean" => Json::str(text.to_ascii_lowercase()),
        Literal::Str(text) => Json::str(text),
        Literal::Bool(flag) => Json::Bool(*flag),
        Literal::Int(integer) => Json::Int(*integer),
        Literal::Float(float) => Json::from(*float),
    })
}

/// Whether Elasticsearch reads `value` as a value of `value_type`.
pub(super) fn fits(value_type: ValueType, value: &Literal) -> bool {
    let text = super::scalar(value);
    match value_type {
        // One address: a network is `cidr`, which refuses `/0`.
        ValueType::Ip => text.parse::<std::net::IpAddr>().is_ok(),
        ValueType::Numeric => text.parse::<f64>().is_ok_and(f64::is_finite),
        ValueType::Boolean => {
            text.eq_ignore_ascii_case("true") || text.eq_ignore_ascii_case("false")
        }
        ValueType::Date => is_date(value, &text),
        ValueType::String => true,
    }
}

/// Milliseconds since 1970, or an ISO 8601 date or instant.
fn is_date(value: &Literal, text: &str) -> bool {
    if matches!(value, Literal::Int(_)) {
        return true;
    }
    !text.contains([' ', '['])
        && (text.parse::<jiff::civil::Date>().is_ok() || text.parse::<jiff::Timestamp>().is_ok())
}

#[cfg(test)]
mod tests {
    use opentide_core::json::Json;
    use opentide_schema::objects::platform::exclusion::{Condition, Literal, Operator};

    use super::{clause, entry};

    fn written(field: &str, operator: Operator) -> Result<String, String> {
        clause(&Condition {
            field: field.to_owned(),
            operator,
        })
        .map(|clause: Json| clause.to_compact())
        .map_err(|refused| refused.why)
    }

    fn is(value: &str) -> Operator {
        Operator::Is(vec![Literal::Str(value.to_owned())])
    }

    #[test]
    fn the_clauses_of_an_entry_all_hold() {
        assert_eq!(
            entry(vec![Json::Int(1), Json::Int(2)]).to_compact(),
            r#"{"bool":{"filter":[1,2]}}"#
        );
    }

    #[test]
    fn a_keyword_is_compared_without_case_and_several_values_by_any() {
        assert_eq!(
            written("process.name", is("Cmd.exe")),
            Ok(r#"{"term":{"process.name":{"value":"Cmd.exe","case_insensitive":true}}}"#.into())
        );
        let two = Operator::Is(vec![Literal::Str("a".into()), Literal::Int(2)]);
        assert_eq!(
            written("process.name", two),
            Ok(concat!(
                r#"{"bool":{"should":[{"term":{"process.name":{"value":"a","case_insensitive":true}}},"#,
                r#"{"term":{"process.name":{"value":2}}}],"minimum_should_match":1}}"#
            )
            .into())
        );
    }

    #[test]
    fn a_string_without_case_is_a_plain_term_only_where_ecs_defines_no_field() {
        for value in ["10.0.0.7", "443", "2024-03-06", "::1", "", "a*?-"] {
            let cased = value.contains('a');
            assert_eq!(
                written("custom.value", is(value)),
                Ok(format!(
                    r#"{{"term":{{"custom.value":{{"value":"{value}"{}}}}}}}"#,
                    if cased {
                        r#","case_insensitive":true"#
                    } else {
                        ""
                    }
                )),
                "{value}"
            );
        }
        // One of each: a capital, a small letter, a letter beyond ASCII, and
        // the Kelvin sign, which has a small letter and no capital of its own.
        for value in ["1A", "1a", "1é", "\u{212a}", "2024-03-06T00:00:00Z"] {
            assert_eq!(
                written("custom.value", is(value)),
                Ok(format!(
                    r#"{{"term":{{"custom.value":{{"value":"{value}","case_insensitive":true}}}}}}"#
                )),
                "{value}"
            );
        }
        // A keyword of ECS keeps its body.
        assert_eq!(
            written("host.name", is("10.0.0.7")),
            Ok(r#"{"term":{"host.name":{"value":"10.0.0.7","case_insensitive":true}}}"#.into())
        );
        // Only `is`: a pattern still ignores case.
        assert_eq!(
            written("custom.value", Operator::Contains("44".into())),
            Ok(r#"{"wildcard":{"custom.value":{"value":"*44*","case_insensitive":true}}}"#.into())
        );
    }

    #[test]
    fn a_typed_field_takes_only_values_of_its_type() {
        for (field, value, sent) in [
            ("process.code_signature.exists", "TRUE", r#""true""#),
            ("process.code_signature.exists", "False", r#""false""#),
            ("source.ip", "FE80::1", r#""FE80::1""#),
            ("event.created", "2024-01-02", r#""2024-01-02""#),
            (
                "event.created",
                "2024-01-02T03:04:05Z",
                r#""2024-01-02T03:04:05Z""#,
            ),
        ] {
            assert_eq!(
                written(field, is(value)),
                Ok(format!(r#"{{"term":{{"{field}":{{"value":{sent}}}}}}}"#)),
                "{field} {value}"
            );
        }
        for (field, value, type_name) in [
            ("event.created", "yesterday", "date"),
            ("source.port", "http", "long"),
            ("process.code_signature.exists", "yes", "boolean"),
        ] {
            assert_eq!(
                written(field, is(value)),
                Err(format!(
                    "`is: {value}` on `{field}`, a `{type_name}` field, which cannot hold that value"
                ))
            );
        }
    }

    #[test]
    fn a_network_is_searched_only_on_an_ip_field() {
        let cidr = || Operator::Cidr(vec!["10.0.0.0/8".into()]);
        assert_eq!(
            written("source.ip", cidr()),
            Ok(r#"{"term":{"source.ip":{"value":"10.0.0.0/8"}}}"#.into())
        );
        assert_eq!(
            written("process.name", cidr()),
            Err(
                "`cidr` on `process.name`, a `keyword` field: a network is searched only on an \
                 `ip` field"
                    .into()
            )
        );
    }

    #[test]
    fn a_text_operator_on_a_typed_field_says_what_to_use() {
        let contains = || Operator::Contains("1".into());
        assert_eq!(
            written("source.ip", contains()),
            Err("`contains` on `source.ip`, a `ip` field: use `is` or `cidr`".into())
        );
        assert_eq!(
            written("source.port", contains()),
            Err("`contains` on `source.port`, a `long` field: use `is`".into())
        );
    }
}
