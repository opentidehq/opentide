//! `.opentide/configurations/platforms/sysdig-falco.toml` in the editor
//! (#3493): the file is read by the one parser, `opentide_workspace::sysdig_falco::read`,
//! from the buffer, so the editor reports what `validate` and `deploy` report,
//! at the span the parser gives.
//!
//! - findings: the parser's ([`Issue`](opentide_workspace::sysdig_falco::Issue)),
//!   and Falco's own on each macro's condition
//!   ([`opentide_analysis::sysdig_falco::condition_findings`]), at the condition;
//! - completion of a `tenants` array offers the configured Sysdig tenants not
//!   yet named;
//! - hover over a `name` says what the entry is and where it deploys.

use std::path::Path;

use opentide_analysis::sysdig_falco::condition_findings;
use opentide_core::{ByteSpan, CompletionItem, Diagnostic, Severity, span_to_range};
use opentide_workspace::fs::MemoryFs;
use opentide_workspace::sysdig_falco::{self, Body, Entry, Read};

/// The file `text` is, read by the workspace's parser against `tenants`. The
/// buffer is the only file of an in-memory workspace: where the real one is
/// does not change what the file says.
pub(crate) fn read(text: &str, tenants: &[String]) -> Read {
    let root = Path::new("/workspace");
    let fs = MemoryFs::new();
    fs.write(root.join(sysdig_falco::FILE), text.as_bytes());
    sysdig_falco::read(&fs, root, tenants)
}

fn range(text: &str, span: &sysdig_falco::Span) -> opentide_core::Range {
    let start = span.start.min(text.len());
    span_to_range(
        text,
        ByteSpan::new(start, span.end.clamp(start, text.len())),
    )
}

fn diagnostic(
    text: &str,
    span: &sysdig_falco::Span,
    code: &str,
    severity: Severity,
    message: String,
) -> Diagnostic {
    Diagnostic {
        code: code.to_owned(),
        severity,
        message,
        range: range(text, span),
        field_path: None,
        suggestion: None,
        object_uuid: None,
        object_type: None,
    }
}

/// The file's findings: the parser's, then Falco's on each macro.
pub(crate) fn diagnostics(text: &str, tenants: &[String]) -> Vec<Diagnostic> {
    let read = read(text, tenants);
    let mut out: Vec<Diagnostic> = read
        .issues
        .iter()
        .map(|issue| {
            diagnostic(
                text,
                &issue.span,
                issue.code,
                Severity::Error,
                issue.message.clone(),
            )
        })
        .collect();
    for entry in &read.entries {
        let Body::Condition(condition) = &entry.body else {
            continue;
        };
        out.extend(
            condition_findings(condition, entry.append)
                .into_iter()
                .map(|finding| {
                    diagnostic(
                        text,
                        &entry.body_span,
                        &finding.code,
                        finding.severity,
                        finding.message,
                    )
                }),
        );
    }
    out
}

fn inside(span: &sysdig_falco::Span, offset: usize) -> bool {
    span.start <= offset && offset <= span.end
}

fn join_code<'a>(names: impl IntoIterator<Item = &'a str>) -> String {
    names
        .into_iter()
        .map(|name| format!("`{name}`"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn describe(entry: &Entry) -> String {
    let what = match (entry.kind(), entry.append) {
        (sysdig_falco::Kind::List, false) => "Falco list",
        (sysdig_falco::Kind::List, true) => "Falco list, an append",
        (sysdig_falco::Kind::Macro, false) => "Falco macro",
        (sysdig_falco::Kind::Macro, true) => "Falco macro, an append",
    };
    let size = match &entry.body {
        Body::Items(items) => format!(
            ", {} item{}",
            items.len(),
            if items.len() == 1 { "" } else { "s" }
        ),
        Body::Condition(_) => String::new(),
    };
    let off = if entry.enabled { "" } else { " (disabled)" };
    let tenants = join_code(entry.tenants.iter().map(String::as_str));
    format!(
        "**{}** · {what}{size}{off}\n\ndeploys to {tenants}",
        entry.name
    )
}

/// What hovering over the `name` of an entry says.
pub(crate) fn hover(text: &str, offset: usize, tenants: &[String]) -> Option<String> {
    read(text, tenants)
        .entries
        .iter()
        .find(|entry| inside(&entry.name_span, offset))
        .map(describe)
}

/// Completion in a `tenants` array: the configured tenants it does not name
/// yet, each as a TOML string; `None` outside one.
pub(crate) fn completions(
    text: &str,
    offset: usize,
    tenants: &[String],
) -> Option<Vec<CompletionItem>> {
    let read = read(text, tenants);
    let entry = read
        .entries
        .iter()
        .find(|entry| entry.tenants_span.start < offset && offset < entry.tenants_span.end)?;
    Some(
        tenants
            .iter()
            .filter(|tenant| !entry.tenants.contains(tenant))
            .map(|tenant| {
                CompletionItem::new(tenant.clone(), "value")
                    .with_detail("Sysdig tenant")
                    .with_insert_text(format!("\"{}\"", tenant.replace('"', "\\\"")))
            })
            .collect(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tenants() -> Vec<String> {
        vec!["eu3".to_owned(), "lab".to_owned()]
    }

    fn found(text: &str) -> Vec<(String, u32)> {
        diagnostics(text, &tenants())
            .into_iter()
            .map(|d| (d.code, d.range.start.line))
            .collect()
    }

    #[test]
    fn the_parsers_issues_and_falcos_are_placed_at_their_values() {
        let text = "[[lists]]\nname = \"a\"\ntenants = [\"eu3\", \"prod\"]\nitems = [1]\n\n[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = \"container.nope = 1\"\n";
        assert_eq!(
            found(text),
            [
                ("sysdig_falco_tenant".to_owned(), 2),
                ("falco_unknown_field".to_owned(), 8),
            ]
        );
        assert!(found("[[lists]]\nname = \"a\"\ntenants = [\"eu3\"]\nitems = [1]\n").is_empty());
        assert!(found("").is_empty());
    }

    #[test]
    fn an_appended_condition_is_one_finding_not_two() {
        let text = "[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\nappend = true\ncondition = \"container.id != host\"\n";
        assert_eq!(found(text), [("falco_append_condition".to_owned(), 4)]);
    }

    #[test]
    fn hover_over_a_name_says_what_it_is_and_where_it_deploys() {
        let text = "[[lists]]\nname = \"ci_runners\"\ntenants = [\"eu3\"]\nitems = [1, 2]\n[[macros]]\nname = \"m\"\nappend = true\nenabled = false\ntenants = [\"eu3\", \"lab\"]\ncondition = \"and container.id != host\"\n";
        let at = |needle: &str| text.find(needle).unwrap() + 1;
        assert_eq!(
            hover(text, at("ci_runners"), &tenants()).unwrap(),
            "**ci_runners** · Falco list, 2 items\n\ndeploys to `eu3`"
        );
        assert_eq!(
            hover(text, at("\"m\""), &tenants()).unwrap(),
            "**m** · Falco macro, an append (disabled)\n\ndeploys to `eu3`, `lab`"
        );
        assert_eq!(hover(text, at("items"), &tenants()), None);
    }

    #[test]
    fn a_tenants_array_offers_the_configured_tenants_not_yet_named() {
        let text = "[[lists]]\nname = \"a\"\ntenants = [\"eu3\", ]\nitems = [1]\n";
        let at = text.find(", ]").unwrap() + 2;
        let items = completions(text, at, &tenants()).unwrap();
        let labels: Vec<&str> = items.iter().map(|item| item.label.as_str()).collect();
        assert_eq!(labels, ["lab"]);
        assert_eq!(items[0].insert_text.as_deref(), Some("\"lab\""));
        assert!(completions(text, 3, &tenants()).is_none());
        // Not on the `[` or past the `]`: inside the array only.
        let open = text.find("[\"eu3").unwrap();
        let close = text.find(", ]").unwrap() + 3;
        assert!(completions(text, open, &tenants()).is_none());
        assert!(completions(text, close, &tenants()).is_none());
        assert!(completions(text, open + 1, &tenants()).is_some());
        assert!(completions(text, close - 1, &tenants()).is_some());
        assert!(completions(text, text.find("items").unwrap() + 3, &tenants()).is_none());
    }
}
