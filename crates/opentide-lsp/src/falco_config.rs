//! `.opentide/configurations/platforms/sysdig-falco.toml` in the editor
//! (#3493): an open buffer, or a closed file of a workspace pull, reports what
//! `opentide validate` reports of it, because both call the one composition,
//! `opentide_analysis::sysdig_falco::diagnostics`: the parser's findings
//! (`opentide_workspace::sysdig_falco::parse`: shape, tenants, names,
//! duplicates, cycles) and the Falco engine's on each macro's condition and
//! each append's base, each at its span.
//!
//! - completion of a `tenants` array offers the configured Sysdig tenants not
//!   yet named, in an array still being typed too, and inside a started string;
//! - hover over a `name` says what the entry is and where it deploys.
//!
//! The file is read from the text the editor holds. The tenants are those of
//! the root's `sysdig.toml`, read in an in-memory workspace, so the real root's
//! place does not matter; a `sysdig.toml` that cannot be used (being typed)
//! judges no tenant.

use std::path::Path;

use opentide_analysis::sysdig_falco::diagnostics as file_diagnostics;
use opentide_core::sysdig::Tenants;
use opentide_core::{ByteSpan, CompletionItem, Diagnostic, Severity, span_to_range};
use opentide_schema::configuration::checks::FALCO_FILE_KEY;
use opentide_schema::configuration::checks::configured_sysdig_tenants;
use opentide_workspace::MemoryFs;
use opentide_workspace::config;
use opentide_workspace::root::Roots;
use opentide_workspace::sysdig_falco::{self, Body, Entry};

/// Whether `path` is a workspace's Sysdig Falco configuration.
pub(crate) fn is_falco_configuration(path: &str) -> bool {
    opentide_analysis::configuration_path(path).as_deref() == Some(FALCO_FILE_KEY)
}

/// The tenants the root's `sysdig.toml` configures, or `None` when it cannot
/// be used (a file being typed): no tenant is known then, and the file's
/// tenants are not judged. `None` for a root without a `sysdig.toml` too,
/// which names none: that is a configuration with no tenant.
fn tenants_of(sysdig_toml: Option<&str>) -> Option<Vec<String>> {
    let root = Path::new("/workspace");
    let fs = MemoryFs::new();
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
    config::load(&fs, &roots)
        .ok()
        .map(|configuration| configured_sysdig_tenants(configuration.resolved.tree.node()))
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

/// Every finding of the file, from `opentide_analysis::sysdig_falco::diagnostics`
/// (`opentide validate`'s own composition), each at its span. Without a
/// configuration to judge them by, the tenants are not wrong: `opentide
/// validate` stops at the configuration itself.
pub(crate) fn diagnostics(
    text: &str,
    sysdig_toml: Option<&str>,
    snapshots: Option<&Tenants>,
) -> Vec<Diagnostic> {
    let tenants = tenants_of(sysdig_toml);
    let configured = tenants.is_some();
    file_diagnostics(text, &tenants.unwrap_or_default(), snapshots)
        .into_iter()
        .filter(|found| configured || found.code != "sysdig_falco_tenant")
        .map(|found| {
            diagnostic(
                text,
                &found.span,
                &found.code,
                found.severity,
                found.message,
            )
        })
        .collect()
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
pub(crate) fn hover(text: &str, offset: usize) -> Option<String> {
    sysdig_falco::parse(text, &[])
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
    // One pass over what follows the `[`: strings, comments and the `]` that
    // closes the array (outside both). The state at the cursor says whether it
    // is inside the array, inside a string, or inside a comment.
    let rest = text.get(from..)?;
    let cursor = offset - from;
    let mut named = Vec::new();
    let mut name = String::new();
    let mut quote: Option<char> = None;
    let mut comment = false;
    let mut at_cursor: Option<(Option<char>, bool)> = None;
    for (at, ch) in rest.char_indices() {
        if at == cursor {
            at_cursor = Some((quote, comment));
        }
        if at < cursor && ch == ']' && quote.is_none() && !comment {
            // Closed before the cursor.
            return None;
        }
        if comment {
            comment = ch != '\n';
        } else if let Some(open) = quote {
            if ch == open {
                named.push(std::mem::take(&mut name));
                quote = None;
            } else {
                name.push(ch);
            }
        } else if ch == '"' || ch == '\'' {
            quote = Some(ch);
        } else if ch == '#' {
            comment = true;
        } else if ch == ']' {
            // The array's end; for one never closed, the `]` of the next
            // table's header.
            break;
        }
    }
    // The cursor at the very end of the text.
    let (open, in_comment) = at_cursor.unwrap_or((quote, comment));
    if in_comment {
        return None;
    }
    let open_string = open.map(|open| {
        let after = text.get(offset..).unwrap_or_default();
        let line = after.split('\n').next().unwrap_or_default();
        (open, line.contains(open))
    });
    Some(TenantsArray { named, open_string })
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
        tenants_of(sysdig_toml)
            .unwrap_or_default()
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
            hover(text, at("ci_runners")).unwrap(),
            "**ci_runners** · Falco list, 2 items\n\ndeploys to `eu3`"
        );
        assert_eq!(
            hover(text, at("\"m\"")).unwrap(),
            "**m** · Falco macro, an append (disabled)\n\ndeploys to `eu3`, `lab`"
        );
        assert_eq!(hover(text, at("items")), None);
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
    fn a_bracket_in_a_comment_does_not_end_the_array() {
        let head = "[[lists]]\nname = \"a\"\n";
        // A `]` in a comment on an earlier line, and a `#` in a name.
        let (labels, _) = complete(&format!(
            "{head}tenants = [\"eu3\", # lab] is for later\n  |\n]\n"
        ))
        .unwrap();
        assert_eq!(labels, ["lab"]);
        let (labels, _) = complete(&format!("{head}tenants = [\"e#u3\", |]\n")).unwrap();
        assert_eq!(labels, ["eu3", "lab"]);
        // A name in a comment is not named; the cursor in a comment offers none.
        let (labels, _) = complete(&format!("{head}tenants = [ # \"eu3\"\n  |\n]\n")).unwrap();
        assert_eq!(labels, ["eu3", "lab"]);
        assert!(complete(&format!("{head}tenants = [\"eu3\", # la|\n]\n")).is_none());
        // A table header ends an array that was never closed.
        assert!(complete(&format!("{head}tenants = [\"eu3\"\n[[macros]]\n|\n")).is_none());
    }

    #[test]
    fn the_array_is_found_after_other_lines_and_across_lines() {
        // A `]` on an earlier line is not the end of this array.
        let (labels, _) = complete("[[lists]]\nitems = [1]\ntenants = [|\n").unwrap();
        assert_eq!(labels, ["eu3", "lab"]);
        let (labels, _) = complete("name = \"x\"\nitems = [1]\ntenants = [\"eu3\", |]\n").unwrap();
        assert_eq!(labels, ["lab"]);
        // An array over several lines names every member, before the cursor
        // and after it.
        let (labels, _) =
            complete("[[lists]]\ntenants = [\n  \"eu3\",\n  |\n  \"lab\",\n]\n").unwrap();
        assert!(labels.is_empty(), "{labels:?}");
        let (labels, _) = complete("[[lists]]\ntenants = [\n  \"eu3\",\n  |\n]\n").unwrap();
        assert_eq!(labels, ["lab"]);
    }

    #[test]
    fn a_table_header_after_an_unclosed_array_names_no_tenant_of_the_array() {
        // The next table's own `name` is not a member of the array.
        let text = "[[lists]]\ntenants = [|\n\n[[macros]]\nname = \"lab\"\n";
        let (labels, _) = complete(text).unwrap();
        assert_eq!(labels, ["eu3", "lab"]);
        // A `[` that is not a header (a nested array) is no end of it.
        let (labels, _) = complete("[[lists]]\ntenants = [|, [\"lab\"]]\n").unwrap();
        assert_eq!(labels, ["eu3"]);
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
