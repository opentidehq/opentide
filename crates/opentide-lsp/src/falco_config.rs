//! `.opentide/configurations/platforms/sysdig-falco.toml` in the editor
//! (#3493): an open buffer, or a closed file of a workspace pull, reports what
//! `opentide validate` reports of it, at the spans the one parser gives
//! (`opentide_workspace::sysdig_falco::read`).
//!
//! - findings: the parser's ([`Issue`](opentide_workspace::sysdig_falco::Issue):
//!   the file's shape, tenants, names, duplicates, cycles), and the Falco
//!   engine's on each macro's condition and each append's base
//!   ([`falco_entry_diagnostics`]), against the tenants' snapshots;
//! - completion of a `tenants` array offers the configured Sysdig tenants not
//!   yet named;
//! - hover over a `name` says what the entry is and where it deploys.
//!
//! The file is read from the text the editor holds, in an in-memory workspace
//! beside the root's `sysdig.toml`, so the real root's place does not matter.

use std::path::Path;

use opentide_analysis::sysdig_falco::falco_entry_diagnostics;
use opentide_core::sysdig::{FalcoWorkspace, Tenants};
use opentide_core::{ByteSpan, CompletionItem, Diagnostic, Severity, span_to_range};
use opentide_schema::configuration::checks::FALCO_FILE_KEY;
use opentide_workspace::MemoryFs;
use opentide_workspace::catalogs::falco as catalog;
use opentide_workspace::sysdig_falco::{self, Body, Entry, Read};

/// Whether `path` is a workspace's Sysdig Falco configuration.
pub(crate) fn is_falco_configuration(path: &str) -> bool {
    opentide_analysis::configuration_path(path).as_deref() == Some(FALCO_FILE_KEY)
}

/// The file as the parser reads it, and the workspace name resolution reads.
pub(crate) struct Loaded {
    read: Read,
    workspace: FalcoWorkspace,
}

/// `text` as the file, beside `sysdig_toml` (the root's `platforms/sysdig.toml`,
/// when it has one), whose `[[tenants]]` the entries are checked against.
pub(crate) fn load(text: &str, sysdig_toml: Option<&str>) -> Loaded {
    let root = Path::new("/workspace");
    let fs = MemoryFs::new();
    fs.write(root.join(sysdig_falco::FILE), text.as_bytes());
    if let Some(sysdig) = sysdig_toml {
        fs.write(
            root.join(".opentide/configurations/platforms/sysdig.toml"),
            sysdig.as_bytes(),
        );
    }
    let workspace = catalog::workspace(&fs, root);
    let read = sysdig_falco::read(&fs, root, &workspace.tenants);
    Loaded { read, workspace }
}

fn diagnostic(
    text: &str,
    span: &sysdig_falco::Span,
    code: &str,
    severity: Severity,
    message: String,
) -> Diagnostic {
    let start = span.start.min(text.len());
    Diagnostic {
        code: code.to_owned(),
        severity,
        message,
        range: span_to_range(
            text,
            ByteSpan::new(start, span.end.clamp(start, text.len())),
        ),
        field_path: None,
        suggestion: None,
        object_uuid: None,
        object_type: None,
    }
}

/// Every finding of the file: the parser's, then the engine's.
pub(crate) fn diagnostics(
    text: &str,
    sysdig_toml: Option<&str>,
    snapshots: Option<&Tenants>,
) -> Vec<Diagnostic> {
    let loaded = load(text, sysdig_toml);
    let mut out: Vec<Diagnostic> = loaded
        .read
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
    // The workspace holds the enabled entries, in file order; a finding names
    // its entry by that index.
    let enabled: Vec<&Entry> = loaded
        .read
        .entries
        .iter()
        .filter(|entry| entry.enabled)
        .collect();
    for finding in falco_entry_diagnostics(&loaded.workspace, snapshots) {
        let Some(entry) = enabled.get(finding.entry) else {
            continue;
        };
        let span = if finding.field == "name" {
            &entry.name_span
        } else {
            &entry.body_span
        };
        let found = finding.diagnostic;
        // The parser reports an append that starts with neither `and` nor
        // `or` at the same value: once is enough.
        if loaded
            .read
            .issues
            .iter()
            .any(|issue| issue.code == found.code && issue.span == *span)
        {
            continue;
        }
        out.push(diagnostic(
            text,
            span,
            &found.code,
            found.severity,
            found.message,
        ));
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
pub(crate) fn hover(text: &str, offset: usize, sysdig_toml: Option<&str>) -> Option<String> {
    load(text, sysdig_toml)
        .read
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
    sysdig_toml: Option<&str>,
) -> Option<Vec<CompletionItem>> {
    let loaded = load(text, sysdig_toml);
    let entry = loaded
        .read
        .entries
        .iter()
        .find(|entry| entry.tenants_span.start < offset && offset < entry.tenants_span.end)?;
    Some(
        loaded
            .workspace
            .tenants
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

    const SYSDIG: &str =
        "enabled = true\n[[tenants]]\nname = \"eu3\"\n[[tenants]]\nname = \"lab\"\n";

    fn found(text: &str) -> Vec<(String, u32)> {
        diagnostics(text, Some(SYSDIG), None)
            .into_iter()
            .map(|d| (d.code, d.range.start.line))
            .collect()
    }

    #[test]
    fn the_path_is_the_platforms_sysdig_falco_file() {
        assert!(is_falco_configuration(
            "/w/.opentide/configurations/platforms/sysdig-falco.toml"
        ));
        assert!(is_falco_configuration(
            "C:\\w\\.opentide\\configurations\\platforms\\sysdig-falco.toml"
        ));
        assert!(!is_falco_configuration(
            "/w/.opentide/configurations/platforms/sysdig.toml"
        ));
        assert!(!is_falco_configuration("/w/platforms/sysdig-falco.toml"));
    }

    #[test]
    fn the_parsers_issues_and_falcos_are_placed_at_their_values() {
        let text = "[[lists]]\nname = \"a\"\ntenants = [\"eu3\", \"nope\"]\nitems = [1]\n\n[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = \"evt.type = = execve\"\n";
        let found = found(text);
        assert!(
            found.contains(&("sysdig_falco_tenant".to_owned(), 2)),
            "{found:?}"
        );
        assert!(
            found.contains(&("falco_parse_error".to_owned(), 8)),
            "{found:?}"
        );
        assert!(
            found_for("[[lists]]\nname = \"a\"\ntenants = [\"eu3\"]\nitems = [1]\n").is_empty()
        );
        assert!(found_for("").is_empty());
    }

    fn found_for(text: &str) -> Vec<(String, u32)> {
        found(text)
    }

    #[test]
    fn an_append_without_a_base_is_found_at_its_name() {
        let text = "[[lists]]\nname = \"nobody_has_this\"\nappend = true\ntenants = [\"eu3\"]\nitems = [1]\n";
        let found = found(text);
        assert_eq!(found, [("sysdig_falco_base_missing".to_owned(), 1)]);
    }

    #[test]
    fn an_appended_condition_is_one_finding_not_two() {
        let text = "[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\nappend = true\ncondition = \"container.id != host\"\n";
        let codes: Vec<String> = found(text).into_iter().map(|(code, _)| code).collect();
        assert_eq!(
            codes
                .iter()
                .filter(|code| *code == "falco_append_condition")
                .count(),
            1,
            "{codes:?}"
        );
    }

    #[test]
    fn a_finding_is_dropped_only_where_the_parser_reports_the_same_code_at_the_same_value() {
        // The first macro is an append with no fragment (the parser's finding,
        // the engine's dropped); the second a whole condition that starts
        // with `and` (the engine's alone: the same code, another value).
        let text = "[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\nappend = true\ncondition = \"container.id != host\"\n\n[[macros]]\nname = \"n\"\ntenants = [\"eu3\"]\ncondition = \"and container.id != host\"\n";
        let appends: Vec<u32> = found(text)
            .into_iter()
            .filter(|(code, _)| code == "falco_append_condition")
            .map(|(_, line)| line)
            .collect();
        assert_eq!(appends, [4, 9]);
        // An append with no base and a bad name: two findings at one value.
        let text = "[[lists]]\nname = \"1bad\"\nappend = true\ntenants = [\"eu3\"]\nitems = [1]\n";
        let at_name: Vec<String> = found(text)
            .into_iter()
            .filter(|(_, line)| *line == 1)
            .map(|(code, _)| code)
            .collect();
        assert!(
            at_name.contains(&"falco_definition_name".to_owned()),
            "{at_name:?}"
        );
        assert!(
            at_name.contains(&"sysdig_falco_base_missing".to_owned()),
            "{at_name:?}"
        );
    }

    #[test]
    fn hover_over_a_name_says_what_it_is_and_where_it_deploys() {
        let text = "[[lists]]\nname = \"ci_runners\"\ntenants = [\"eu3\"]\nitems = [1, 2]\n[[macros]]\nname = \"m\"\nappend = true\nenabled = false\ntenants = [\"eu3\", \"lab\"]\ncondition = \"and container.id != host\"\n";
        let at = |needle: &str| text.find(needle).unwrap() + 1;
        assert_eq!(
            hover(text, at("ci_runners"), Some(SYSDIG)).unwrap(),
            "**ci_runners** · Falco list, 2 items\n\ndeploys to `eu3`"
        );
        assert_eq!(
            hover(text, at("\"m\""), Some(SYSDIG)).unwrap(),
            "**m** · Falco macro, an append (disabled)\n\ndeploys to `eu3`, `lab`"
        );
        assert_eq!(hover(text, at("items"), Some(SYSDIG)), None);
    }

    #[test]
    fn a_tenants_array_offers_the_configured_tenants_not_yet_named() {
        let text = "[[lists]]\nname = \"a\"\ntenants = [\"eu3\", ]\nitems = [1]\n";
        let at = text.find(", ]").unwrap() + 2;
        let items = completions(text, at, Some(SYSDIG)).unwrap();
        let labels: Vec<&str> = items.iter().map(|item| item.label.as_str()).collect();
        assert_eq!(labels, ["lab"]);
        assert_eq!(items[0].insert_text.as_deref(), Some("\"lab\""));
        assert!(completions(text, 3, Some(SYSDIG)).is_none());
        // Inside the array only: not on the `[`, not past the `]`.
        let open = text.find("[\"eu3").unwrap();
        let close = text.find(", ]").unwrap() + 3;
        assert!(completions(text, open, Some(SYSDIG)).is_none());
        assert!(completions(text, close, Some(SYSDIG)).is_none());
        assert!(completions(text, open + 1, Some(SYSDIG)).is_some());
        assert!(completions(text, close - 1, Some(SYSDIG)).is_some());
        assert!(completions(text, text.find("items").unwrap() + 3, Some(SYSDIG)).is_none());
    }
}
