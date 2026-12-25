//! SPL (Splunk): the query, one `| search NOT ((E1) OR (E2))`, then each
//! `raw` stage (splunk-1.0 and 2.0, "Exclusions"). `search` compares field
//! values without case; it reads `*` as a wildcard and a backtick as a macro
//! call with no escape for either, so a value holding one is refused.
//!
//! Verus: out of scope (rule 5): lays out filter text as Splunk's `search` reads it; the quoting is the proved escape table's

use opentide_core::Severity;
use opentide_core::codes;
use opentide_core::escape::{self, Escapes};
use opentide_core::stitched::Stitched;
use opentide_schema::objects::platform::exclusion::{Condition, Literal, Operator};
use opentide_spl::{SyntaxKind, SyntaxNode};

use super::{Refusal, Term};

/// What `"…"` escapes.
const QUOTED: Escapes = Escapes {
    escape: '\\',
    named: &[('\\', '\\'), ('"', '"')],
};

pub(super) fn assemble<'q>(base: &'q str, terms: &[Term<'_>]) -> Stitched<'q> {
    let around = ["| search NOT (", " OR ", ")"];
    super::stages(Stitched::around(base), base, around, terms)
}

pub(super) fn predicate(condition: &Condition) -> Result<String, Refusal> {
    let field = &condition.field;
    let refused = |value: &str| value.contains(['*', '`']);
    let unsearchable = || {
        Refusal::operator("a value with `*` or a backtick, which `search` cannot escape".to_owned())
    };
    let pattern = |value: &str, before: &str, after: &str| {
        if refused(value) {
            return Err(unsearchable());
        }
        let value = escape::write(&QUOTED, value);
        Ok(format!("{field}=\"{before}{value}{after}\""))
    };
    match &condition.operator {
        Operator::Is(values) => {
            let mut written = Vec::with_capacity(values.len());
            for value in values {
                written.push(match value {
                    Literal::Str(text) if refused(text) => return Err(unsearchable()),
                    Literal::Str(text) => quoted(text),
                    other => super::scalar(other),
                });
            }
            Ok(match written.as_slice() {
                [one] => format!("{field}={one}"),
                many => format!("{field} IN ({})", many.join(", ")),
            })
        }
        Operator::Contains(value) => pattern(value, "*", "*"),
        Operator::StartsWith(value) => pattern(value, "", "*"),
        Operator::EndsWith(value) => pattern(value, "*", ""),
        Operator::Cidr(ranges) => {
            super::ipv4_only(ranges)?;
            let parts: Vec<String> = ranges
                .iter()
                .map(|range| format!("{field}={}", quoted(range)))
                .collect();
            Ok(super::any_of(&parts, " OR "))
        }
    }
}

fn quoted(text: &str) -> String {
    format!("\"{}\"", escape::write(&QUOTED, text))
}

/// Why `raw` is no filter: it is stages of `search`, `where` or `regex`, and
/// it parses.
pub(super) fn raw_fault(raw: &str) -> Option<(&'static str, String)> {
    if !raw.trim_start().starts_with('|') {
        return Some((
            codes::EXCLUSION_NOT_A_FILTER,
            "does not start with `|`, so it continues the query's last stage".to_owned(),
        ));
    }
    let Some(tree) = opentide_spl::syntax_tree(raw.trim()) else {
        return Some((
            codes::EXCLUSION_QUERY,
            "does not parse as SPL stages".to_owned(),
        ));
    };
    let stages = tree
        .children()
        .find(|node| node.kind() == SyntaxKind::PIPELINE)?;
    let other = stages.children().find(|stage| !filters(stage))?;
    let written = other.text().to_string();
    let verb = written.split_whitespace().next().unwrap_or_default();
    Some((
        codes::EXCLUSION_NOT_A_FILTER,
        format!("holds `{verb}`: only `search`, `where` and `regex` stages are filters"),
    ))
}

/// Whether `stage` only removes rows.
fn filters(stage: &SyntaxNode) -> bool {
    match stage.kind() {
        SyntaxKind::SEARCH_COMMAND | SyntaxKind::WHERE_COMMAND => true,
        SyntaxKind::CATALOG_COMMAND => stage
            .text()
            .to_string()
            .split_whitespace()
            .next()
            .is_some_and(|verb| verb.eq_ignore_ascii_case("regex")),
        _ => false,
    }
}

/// The errors the language check finds in `query`, by code and message.
pub(super) fn errors(query: &str) -> Vec<(String, String)> {
    opentide_spl::analyze(query)
        .diagnostics
        .into_iter()
        .filter(|diagnostic| diagnostic.severity == Severity::Error)
        .map(|diagnostic| (diagnostic.code, diagnostic.message))
        .collect()
}

#[cfg(test)]
mod tests {
    use opentide_schema::objects::platform::exclusion::{Condition, Literal, Operator};

    use super::{errors, predicate};

    #[test]
    fn a_value_search_would_read_as_a_wildcard_or_a_macro_is_refused() {
        for value in ["a*", "`m`"] {
            let condition = Condition {
                field: "user".into(),
                operator: Operator::Is(vec![Literal::Str(value.into())]),
            };
            assert_eq!(
                predicate(&condition).err().map(|refused| refused.why),
                Some("a value with `*` or a backtick, which `search` cannot escape".into()),
                "{value}"
            );
        }
    }

    #[test]
    fn the_language_check_reports_the_errors_of_a_query_and_of_no_other() {
        assert_eq!(errors("index=main user=a"), Vec::new());
        assert_eq!(codes("index=main | where ("), ["spl_parse_error"]);
    }

    fn codes(query: &str) -> Vec<String> {
        errors(query).into_iter().map(|(code, _)| code).collect()
    }
}
