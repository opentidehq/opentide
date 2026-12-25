//! Datadog search syntax: `(<query>) -((E1) OR (E2))`, into every
//! `queries[].query` (datadog-1.0, "Exclusions").
//!
//! Datadog compares attribute values with case and has no flag, so a string
//! that has a letter is refused: `raw` says it, with the case its author
//! wrote. A `-` that starts a value excludes it, so a negative number's is
//! escaped (`\-1`).
//!
//! Verus: out of scope (rule 5): writes each value as Datadog's search syntax reads it, held by the spec's goldens

use opentide_core::Severity;
use opentide_core::escape::{self, Escapes};
use opentide_core::stitched::Stitched;
use opentide_datadog::Context;
use opentide_schema::objects::platform::exclusion::{Condition, Literal, Operator};

use super::{Refusal, Term};

/// What `"…"` escapes.
const QUOTED: Escapes = Escapes {
    escape: '\\',
    named: &[('\\', '\\'), ('"', '"')],
};

pub(super) fn assemble<'q>(base: &'q str, terms: &[Term<'_>]) -> Stitched<'q> {
    super::expression(base, "-(", terms)
}

pub(super) fn predicate(condition: &Condition) -> Result<String, Refusal> {
    let field = &condition.field;
    let caseless = |value: &str| {
        if value.chars().any(|c| c.to_lowercase().ne(c.to_uppercase())) {
            return Err(Refusal::operator(
                "a value with letters: attributes compare case-sensitively".to_owned(),
            ));
        }
        Ok(())
    };
    let pattern = |value: &str, before: &str, after: &str| {
        caseless(value)?;
        let mut body = String::with_capacity(value.len());
        for c in value.chars() {
            if !(c.is_alphanumeric() || matches!(c, '.' | '_')) {
                body.push('\\');
            }
            body.push(c);
        }
        Ok(format!("{field}:{before}{body}{after}"))
    };
    match &condition.operator {
        Operator::Is(values) => {
            let parts = values
                .iter()
                .map(|value| match value {
                    Literal::Str(text) => {
                        caseless(text)?;
                        Ok(format!("{field}:\"{}\"", escape::write(&QUOTED, text)))
                    }
                    other => {
                        let number = super::scalar(other);
                        let sign = if number.starts_with('-') { "\\" } else { "" };
                        Ok(format!("{field}:{sign}{number}"))
                    }
                })
                .collect::<Result<Vec<_>, _>>()?;
            Ok(super::any_of(&parts, " OR "))
        }
        Operator::Contains(value) => pattern(value, "*", "*"),
        Operator::StartsWith(value) => pattern(value, "", "*"),
        Operator::EndsWith(value) => pattern(value, "*", ""),
        Operator::Cidr(ranges) => Ok(format!("CIDR({field}, {})", ranges.join(", "))),
    }
}

/// Why `raw` is no filter.
pub(super) fn raw_fault(raw: &str) -> Option<(&'static str, String)> {
    super::expression_fault(raw, "Datadog search syntax", opentide_datadog::parses)
}

/// The errors the language check finds in `query`, by code and message.
pub(super) fn errors(query: &str) -> Vec<(String, String)> {
    opentide_datadog::analyze_with(query, &Context::RULE)
        .diagnostics
        .into_iter()
        .filter(|diagnostic| diagnostic.severity == Severity::Error)
        .map(|diagnostic| (diagnostic.code, diagnostic.message))
        .collect()
}

#[cfg(test)]
mod tests {
    use opentide_schema::objects::platform::exclusion::{Condition, Operator};

    use opentide_core::codes;

    use super::{errors, predicate, raw_fault};

    #[test]
    fn a_pattern_escapes_everything_but_letters_digits_dots_and_underscores() {
        let condition = Condition {
            field: "@id".into(),
            operator: Operator::Contains("1.2_3-4 5".into()),
        };
        assert_eq!(
            predicate(&condition).ok(),
            Some(r"@id:*1.2_3\-4\ 5*".into())
        );
    }

    #[test]
    fn a_raw_is_one_expression_that_parses() {
        assert_eq!(raw_fault("service:web"), None);
        assert_eq!(
            raw_fault("service:(web"),
            Some((
                codes::EXCLUSION_QUERY,
                "does not parse as Datadog search syntax".into()
            ))
        );
        assert_eq!(
            raw_fault("| count").map(|(code, _)| code),
            Some(codes::EXCLUSION_NOT_A_FILTER)
        );
    }

    #[test]
    fn the_language_check_reports_the_errors_of_a_query_and_of_no_other() {
        assert_eq!(errors("service:web"), Vec::new());
        assert_eq!(codes("service:(web"), ["datadog_parse_error"]);
    }

    fn codes(query: &str) -> Vec<String> {
        errors(query).into_iter().map(|(code, _)| code).collect()
    }
}
