//! S1QL: `(<query>` newline `) AND !((E1) OR (E2))`, into a single event's
//! query or every sub-query of a correlation (sentinel-one-1.0, "Exclusions").
//!
//! `in:anycase`, `contains`, `starts_with` and `ends_with` ignore case; each
//! condition first says its field is present, since a comparison with null is
//! not false. The `)` of the query is on its own line, for a `//` comment.
//!
//! Verus: out of scope (rule 5): writes each value as S1QL reads it, held by the spec's goldens

use opentide_core::Severity;
use opentide_core::escape::{self, Escapes};
use opentide_core::stitched::Stitched;
use opentide_s1ql::catalog::Catalog;
use opentide_s1ql::{Context, SyntaxKind};
use opentide_schema::objects::platform::exclusion::{Condition, Literal, Operator};

use super::{Refusal, Term};

/// What `'…'` escapes.
const QUOTED: Escapes = Escapes {
    escape: '\\',
    named: &[('\\', '\\'), ('\'', '\'')],
};

pub(super) fn assemble<'q>(base: &'q str, terms: &[Term<'_>]) -> Stitched<'q> {
    let from = base.len() - base.trim_start().len();
    let mut query = Stitched::around(base)
        .glue("(")
        .query(from, from + base.trim().len())
        .glue("\n) AND !(");
    for (at, term) in terms.iter().enumerate() {
        if at > 0 {
            query = query.glue(" OR ");
        }
        query = match term {
            Term::Matched(text) => query.entry(at, text),
            Term::Raw(raw) if ends_in_comment(raw) => {
                query.entry(at, &format!("({}\n)", raw.trim()))
            }
            Term::Raw(raw) => query.entry(at, &format!("({})", raw.trim())),
            Term::Stage(_) | Term::Clause(_) => query,
        };
    }
    query.glue(")")
}

/// Whether what follows `raw` on its last line would be in its comment.
fn ends_in_comment(raw: &str) -> bool {
    let (tree, _) = opentide_s1ql::tree(raw.trim(), false);
    tree.last_token()
        .is_some_and(|token| token.kind() == SyntaxKind::COMMENT)
}

pub(super) fn predicate(condition: &Condition) -> Result<String, Refusal> {
    let field = &condition.field;
    let quoted = |value: &str| {
        text(field)?;
        Ok(format!("'{}'", escape::write(&QUOTED, value)))
    };
    let compared = match &condition.operator {
        Operator::Is(values) => {
            let mut strings = Vec::new();
            let mut parts = Vec::new();
            for value in values {
                match value {
                    Literal::Str(value) => strings.push(quoted(value)?),
                    other => parts.push(format!("{field} = {}", super::scalar(other))),
                }
            }
            if !strings.is_empty() {
                let listed = format!("{field} in:anycase ({})", strings.join(", "));
                parts.insert(0, listed);
            }
            super::any_of(&parts, " OR ")
        }
        Operator::Contains(value) => format!("{field} contains {}", quoted(value)?),
        Operator::StartsWith(value) => format!("{field} starts_with {}", quoted(value)?),
        Operator::EndsWith(value) => format!("{field} ends_with {}", quoted(value)?),
        Operator::Cidr(ranges) => {
            super::ipv4_only(ranges)?;
            if type_of(field).is_some_and(|ty| ty != "string") {
                return Err(Refusal::operator(format!(
                    "`cidr` on `{field}`, which holds no IP address"
                )));
            }
            let parts: Vec<String> = ranges
                .iter()
                .map(|range| format!("net_ipsubnet({field}, '{}')", super::network(range)))
                .collect();
            super::any_of(&parts, " OR ")
        }
    };
    Ok(format!("{field} = * AND {compared}"))
}

/// The type SentinelOne's schema gives `field`, when it lists it.
fn type_of(field: &str) -> Option<&'static str> {
    Catalog::cached()
        .field(field)
        .map(|field| field.ty.as_str())
}

/// Refuses a string compared with a field that holds none: `contains` does
/// not read numbers, and no page says that `in:anycase` converts a quoted one.
fn text(field: &str) -> Result<(), Refusal> {
    let holds = match type_of(field) {
        Some("number") => "a number: use `is` with the value without quotes",
        Some("boolean") => "a boolean: use `is` with `true` or `false` without quotes",
        _ => return Ok(()),
    };
    Err(Refusal::operator(format!(
        "a string compared with `{field}`, which holds {holds}"
    )))
}

/// Why `raw` is no filter.
pub(super) fn raw_fault(raw: &str) -> Option<(&'static str, String)> {
    super::expression_fault(raw, "one S1QL expression", |raw| {
        let (tree, error) = opentide_s1ql::tree(raw, false);
        error.is_none() && tree.children().next().is_some()
    })
}

/// The errors the language check finds in `query`, by code and message.
pub(super) fn errors(query: &str, context: Context) -> Vec<(String, String)> {
    opentide_s1ql::analyze_with(query, &context)
        .diagnostics
        .into_iter()
        .filter(|diagnostic| diagnostic.severity == Severity::Error)
        .map(|diagnostic| (diagnostic.code, diagnostic.message))
        .collect()
}
