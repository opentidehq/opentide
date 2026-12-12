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
use opentide_analysis::toml_string::decode;
use opentide_core::sysdig::{FalcoWorkspace, Tenants};
use opentide_core::{ByteSpan, CompletionItem, Diagnostic, LineIndex, Severity, span_to_range};
use opentide_schema::configuration::checks::FALCO_FILE_KEY;
use opentide_schema::configuration::checks::configured_sysdig_tenants;
use opentide_workspace::MemoryFs;
use opentide_workspace::catalogs::falco as catalog;
use opentide_workspace::config;
use opentide_workspace::root::Roots;
use opentide_workspace::sysdig_falco::{self, Body, Entry, Read};

/// Whether `path` is a workspace's Sysdig Falco configuration.
pub(crate) fn is_falco_configuration(path: &str) -> bool {
    opentide_analysis::configuration_path(path).as_deref() == Some(FALCO_FILE_KEY)
}

/// The file as the parser reads it, and the workspace name resolution reads.
pub(crate) struct Loaded {
    read: Read,
    workspace: FalcoWorkspace,
    /// Whether the configuration could be used: when it could not (a
    /// `sysdig.toml` being typed), no tenant is known, and the file's tenants
    /// are not judged.
    configured: bool,
}

/// `text` as the file, beside `sysdig_toml` (the root's `platforms/sysdig.toml`,
/// when it has one), whose `[[tenants]]` the entries are checked against. The
/// file is parsed once.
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
    let roots = Roots {
        repo: root.to_path_buf(),
        workspace: root.to_path_buf(),
        tide_workspace: false,
        ceilings: Vec::new(),
    };
    let tenants = config::load(&fs, &roots)
        .map(|configuration| configured_sysdig_tenants(configuration.resolved.tree.node()));
    let configured = tenants.is_ok();
    let tenants = tenants.unwrap_or_default();
    let read = sysdig_falco::read(&fs, root, &tenants);
    let workspace = FalcoWorkspace {
        definitions: read
            .entries
            .iter()
            .filter(|entry| entry.enabled)
            .map(catalog::definition)
            .collect(),
        tenants,
    };
    Loaded {
        read,
        workspace,
        configured,
    }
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

/// Where in the file the engine's finding on a macro's condition is: the
/// token it names, when the condition is the text the engine read (a whole
/// condition on one line); else the whole value.
fn condition_span(text: &str, entry: &Entry, found: &Diagnostic) -> sysdig_falco::Span {
    let narrowed = (|| {
        let Body::Condition(joined) = &entry.body else {
            return None;
        };
        let decoded = decode(text.get(entry.body_span.clone())?, entry.body_span.start)?;
        // The engine read the condition with its lines joined: the offsets
        // of the text are the file's only where the two are one text.
        if entry.append || decoded.text != *joined {
            return None;
        }
        let lines = LineIndex::new(&decoded.text);
        let start = lines.offset(found.range.start);
        let end = lines.offset(found.range.end);
        decoded.source_span(start, end.min(decoded.text.len()))
    })();
    narrowed.unwrap_or_else(|| entry.body_span.clone())
}

/// Every finding of the file: the parser's, then the engine's. An engine
/// finding on a condition is dropped where the parser has already refused
/// that value (an append that starts with neither `and` nor `or`, a blank
/// condition): the rest of its findings are about text the author has yet to
/// mend.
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
        // Without a configuration to judge them by, the tenants are not
        // wrong: `opentide validate` stops at the configuration itself.
        .filter(|issue| loaded.configured || issue.code != "sysdig_falco_tenant")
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
        let found = finding.diagnostic;
        let span = if finding.field == "name" {
            entry.name_span.clone()
        } else {
            if loaded
                .read
                .issues
                .iter()
                .any(|issue| issue.span == entry.body_span)
            {
                continue;
            }
            condition_span(text, entry, &found)
        };
        out.push(diagnostic(
            text,
            &span,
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

/// Where a `tenants` array is being typed: the tenants it names, and the
/// string the cursor is in, when it is in one.
struct TenantsArray {
    named: Vec<String>,
    /// The quote that opened the string at the cursor, and whether the same
    /// quote closes it further on the line.
    open_string: Option<(char, bool)>,
}

/// The `tenants = [` the cursor is inside, read from the text alone, so that
/// an array still being typed (unclosed, a string unfinished) is found as
/// well as a closed one. `None` outside one.
fn tenants_array_at(text: &str, offset: usize) -> Option<TenantsArray> {
    let before = text.get(..offset)?;
    // The last line of the text before the cursor that starts a `tenants`
    // array, and what follows its `[` up to the cursor.
    let mut open_at = None;
    let mut line_start = 0;
    for line in before.split_inclusive('\n') {
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed.strip_prefix("tenants")
            && let Some(rest) = rest.trim_start().strip_prefix('=')
            && let Some(rest) = rest.trim_start().strip_prefix('[')
        {
            open_at = Some(line_start + (line.len() - rest.len()));
        } else if trimmed.starts_with('[') {
            // A table header: any array before it is over.
            open_at = None;
        }
        line_start += line.len();
    }
    let from = open_at?;
    // Strings and brackets from the `[` to the cursor: a `]` outside a
    // string closes the array.
    let mut quote: Option<char> = None;
    for ch in before.get(from..)?.chars() {
        match quote {
            Some(open) if ch == open => quote = None,
            Some(_) => {}
            None if ch == '"' || ch == '\'' => quote = Some(ch),
            None if ch == ']' => return None,
            None => {}
        }
    }
    // What the array names, to its end (or the end of the line, unclosed).
    let rest = text.get(from..)?;
    let end = rest
        .find(']')
        .unwrap_or_else(|| rest.find('\n').unwrap_or(rest.len()));
    let mut named = Vec::new();
    let mut current: Option<(char, String)> = None;
    for ch in rest.get(..end)?.chars() {
        match current.take() {
            Some((open, mut name)) => {
                if ch == open {
                    named.push(name);
                } else {
                    name.push(ch);
                    current = Some((open, name));
                }
            }
            None if ch == '"' || ch == '\'' => current = Some((ch, String::new())),
            None => {}
        }
    }
    let open_string = quote.map(|open| {
        let after = text.get(offset..).unwrap_or_default();
        let line = after.split('\n').next().unwrap_or_default();
        (open, line.contains(open))
    });
    Some(TenantsArray { named, open_string })
}

/// The tenants the root's `sysdig.toml` configures: none when it cannot be
/// used.
fn configured_tenants(sysdig_toml: Option<&str>) -> Vec<String> {
    let Some(sysdig) = sysdig_toml else {
        return Vec::new();
    };
    let root = Path::new("/workspace");
    let fs = MemoryFs::new();
    fs.write(
        root.join(".opentide/configurations/platforms/sysdig.toml"),
        sysdig.as_bytes(),
    );
    let roots = Roots {
        repo: root.to_path_buf(),
        workspace: root.to_path_buf(),
        tide_workspace: false,
        ceilings: Vec::new(),
    };
    config::load(&fs, &roots)
        .map(|configuration| configured_sysdig_tenants(configuration.resolved.tree.node()))
        .unwrap_or_default()
}

/// Completion in a `tenants` array: the configured tenants it does not name
/// yet. Typed after a quote the item is the name that quote opened (and the
/// closing one, unless it is there already); typed apart from one, a quoted
/// string. Found whether the array is closed or still being typed; `None`
/// outside one.
pub(crate) fn completions(
    text: &str,
    offset: usize,
    sysdig_toml: Option<&str>,
) -> Option<Vec<CompletionItem>> {
    let array = tenants_array_at(text, offset)?;
    Some(
        configured_tenants(sysdig_toml)
            .into_iter()
            .filter(|tenant| !array.named.contains(tenant))
            .map(|tenant| {
                let escaped = tenant.replace('"', "\\\"");
                let insert = match array.open_string {
                    // The edit replaces from the quote: it is written again.
                    Some((quote, closed)) => {
                        format!("{quote}{escaped}{}", if closed { "" } else { "\"" })
                    }
                    None => format!("\"{escaped}\""),
                };
                CompletionItem::new(tenant, "value")
                    .with_detail("Sysdig tenant")
                    .with_insert_text(insert)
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

    /// Every code of the file's findings, sorted.
    fn codes(text: &str) -> Vec<String> {
        let mut codes: Vec<String> = found(text).into_iter().map(|(code, _)| code).collect();
        codes.sort();
        codes
    }

    #[test]
    fn a_fault_in_an_append_is_one_finding() {
        // The fragment starts with neither `and` nor `or`: the parser's
        // finding stands, and the engine's on the same text does not add to it.
        let text = "[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\nappend = true\ncondition = \"container.id != host\"\n";
        assert_eq!(
            codes(text),
            ["falco_append_condition", "sysdig_falco_base_missing"]
        );
        // A fragment that is right has no finding on its condition.
        let right = text.replace("\"container", "\"and container");
        assert_eq!(codes(&right), ["sysdig_falco_base_missing"]);
    }

    #[test]
    fn a_finding_at_the_name_is_not_taken_for_one_at_the_condition() {
        // An append with no base and a bad name: two findings at one value.
        let text = "[[lists]]\nname = \"1bad\"\nappend = true\ntenants = [\"eu3\"]\nitems = [1]\n";
        assert_eq!(
            codes(text),
            ["falco_definition_name", "sysdig_falco_base_missing"]
        );
    }

    #[test]
    fn an_engine_finding_is_at_the_token_it_names_where_the_text_is_the_files() {
        let text = "[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = \"evt.type = open and container.nope = 1\"\n";
        let found = diagnostics(text, Some(SYSDIG), None);
        let field = found
            .iter()
            .find(|d| d.code == "falco_unknown_field" && d.message.contains("container.nope"))
            .unwrap();
        let line = text.lines().nth(3).unwrap();
        let from = usize::try_from(field.range.start.character).unwrap();
        let to = usize::try_from(field.range.end.character).unwrap();
        assert_eq!(field.range.start.line, 3);
        assert_eq!(line.get(from..to), Some("container.nope"));
        // A condition written over several lines, or an append, is the whole value.
        let many = "[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = \"\"\"\n  evt.type = open\n  and container.nope = 1\n\"\"\"\n";
        let found = diagnostics(many, Some(SYSDIG), None);
        let field = found
            .iter()
            .find(|d| d.code == "falco_unknown_field" && d.message.contains("container.nope"))
            .unwrap();
        assert_eq!(field.range.start.line, 3);
        assert_eq!(field.range.end.line, 6);
    }

    #[test]
    fn an_appended_condition_is_marked_whole_because_the_engine_read_its_base_before_it() {
        // `container` is a macro of the Falco defaults: the engine reads its
        // text and then the fragment, so its columns are not the file's.
        let text = "[[macros]]\nname = \"container\"\nappend = true\ntenants = [\"eu3\"]\ncondition = \"and container.nope = 1\"\n";
        let found = diagnostics(text, Some(SYSDIG), None);
        let field = found
            .iter()
            .find(|d| d.code == "falco_unknown_field" && d.message.contains("container.nope"))
            .unwrap_or_else(|| panic!("{found:?}"));
        let line = text.lines().nth(4).unwrap();
        let from = usize::try_from(field.range.start.character).unwrap();
        let to = usize::try_from(field.range.end.character).unwrap();
        assert_eq!(line.get(from..to), Some("\"and container.nope = 1\""));
    }

    #[test]
    fn a_configuration_that_is_being_typed_judges_no_tenant() {
        let text = "[[lists]]\nname = \"a\"\ntenants = [\"eu3\", \"nope\"]\nitems = [1]\n";
        assert_eq!(codes(text), ["sysdig_falco_tenant"]);
        // `[[tenants]` is not TOML: the tenants are not known, so not wrong.
        let typing = "enabled = true\n[[tenants]\nname = \"eu3\"\n";
        assert!(diagnostics(text, Some(typing), None).is_empty());
        // No `sysdig.toml` at all is a configuration with no tenant: wrong.
        let none = diagnostics(text, None, None);
        assert_eq!(none.len(), 2);
        assert!(none.iter().all(|d| d.code == "sysdig_falco_tenant"));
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

    /// The completion inserted at `|` in `with_cursor`, if any: the labels,
    /// and the insert text of the first.
    fn complete(with_cursor: &str) -> Option<(Vec<String>, Option<String>)> {
        let offset = with_cursor.find('|').unwrap();
        let text = with_cursor.replacen('|', "", 1);
        let items = completions(&text, offset, Some(SYSDIG))?;
        Some((
            items.iter().map(|item| item.label.clone()).collect(),
            items.first().and_then(|item| item.insert_text.clone()),
        ))
    }

    #[test]
    fn a_tenants_array_offers_the_configured_tenants_not_yet_named() {
        let head = "[[lists]]\nname = \"a\"\n";
        let (labels, insert) = complete(&format!("{head}tenants = [\"eu3\", |]\n")).unwrap();
        assert_eq!(labels, ["lab"]);
        assert_eq!(insert.as_deref(), Some("\"lab\""));
        // Not on the `[`, not past the `]`, not in another key.
        assert!(complete(&format!("{head}tenants = |[\"eu3\"]\n")).is_none());
        assert!(complete(&format!("{head}tenants = [\"eu3\"]|\n")).is_none());
        assert!(complete(&format!("{head}tenants = [\"eu3\"]\nitems = [|1]\n")).is_none());
        assert!(complete(&format!("{head}|tenants = [\"eu3\"]\n")).is_none());
        assert!(
            complete(&format!(
                "{head}tenants = [\"eu3\"]\n[[lists]]\nname = [|\n"
            ))
            .is_none()
        );
    }

    #[test]
    fn a_tenant_typed_inside_a_string_replaces_the_string_not_what_surrounds_it() {
        let head = "[[lists]]\nname = \"a\"\n";
        // The closing quote is there: the item is the name after the opening one.
        let (_, insert) = complete(&format!("{head}tenants = [\"eu3\", \"l|\"]\n")).unwrap();
        assert_eq!(insert.as_deref(), Some("\"lab"));
        // It is not: the item closes it.
        let (_, insert) = complete(&format!("{head}tenants = [\"eu3\", \"l|\n")).unwrap();
        assert_eq!(insert.as_deref(), Some("\"lab\""));
        let (_, insert) = complete(&format!("{head}tenants = ['l|']\n")).unwrap();
        assert_eq!(insert.as_deref(), Some("'eu3"));
    }

    #[test]
    fn an_array_still_being_typed_completes_too() {
        let head = "[[lists]]\nname = \"a\"\n";
        let (labels, insert) = complete(&format!("{head}tenants = [|\n")).unwrap();
        assert_eq!(labels, ["eu3", "lab"]);
        assert_eq!(insert.as_deref(), Some("\"eu3\""));
        let (labels, _) = complete(&format!("{head}tenants = [\"eu3\", |\n")).unwrap();
        assert_eq!(labels, ["lab"]);
        // A name already in the array is not offered again, before or after.
        let (labels, _) = complete(&format!("{head}tenants = [|, \"lab\"]\n")).unwrap();
        assert_eq!(labels, ["eu3"]);
        // A configuration that cannot be used offers none.
        let offset = format!("{head}tenants = [").len();
        let text = format!("{head}tenants = [\n");
        let none = completions(&text, offset, Some("[[tenants]\n")).unwrap();
        assert!(none.is_empty());
    }
}
