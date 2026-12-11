//! What the Falco engine says of the entries of `platforms/sysdig-falco.toml`
//! (sysdig-1.1 1.13, #3493): a macro's condition checked offline, and an
//! append's base. The file's shape, tenants, names, duplicates and cycles are
//! `opentide_workspace::sysdig_falco::read`'s issues; these need the engine
//! and the tenants' snapshots, so they come from here, and the caller
//! (`opentide validate`'s queries check, the editor) places each at its entry.

use opentide_core::sysdig::{Definition, DefinitionKind, FalcoWorkspace, Tenants};
use opentide_core::{Diagnostic, Position, Range, Severity, codes};
use opentide_falco::{Catalog, Context};

/// One finding about an entry.
#[derive(Debug, Clone)]
pub struct EntryFinding {
    /// The entry, as an index into [`FalcoWorkspace::definitions`].
    pub entry: usize,
    /// The key of the entry the finding is at: `condition` or `name`. The
    /// diagnostic's range is not the file's: place it at that key.
    pub field: &'static str,
    /// The finding.
    pub diagnostic: Diagnostic,
}

fn here() -> Range {
    Range {
        start: Position {
            line: 0,
            character: 0,
        },
        end: Position {
            line: 0,
            character: 0,
        },
    }
}

/// The findings of every macro's condition, and of every append that has no
/// base, over the entries of `workspace`, against `snapshots`.
///
/// A macro has no source of its own, so its fields are checked against every
/// custom source's: the condition is judged by the source that finds the
/// fewest errors in it, and a field no source has is `falco_unknown_field`.
/// An appended macro is parsed after its base's text (the file's base on one
/// of its tenants, else a snapshot's, else a bundled default's), or after the
/// placeholder `(never_true)` without one, as Sysdig joins them.
pub fn falco_entry_diagnostics(
    workspace: &FalcoWorkspace,
    snapshots: Option<&Tenants>,
) -> Vec<EntryFinding> {
    let mut out = Vec::new();
    for (entry, definition) in workspace.definitions.iter().enumerate() {
        if definition.kind == DefinitionKind::Macro {
            for diagnostic in condition_diagnostics(workspace, snapshots, definition) {
                out.push(EntryFinding {
                    entry,
                    field: "condition",
                    diagnostic,
                });
            }
        }
        if definition.append {
            out.extend(base_missing(workspace, snapshots, entry, definition));
        }
    }
    out
}

/// The text of `definition`'s base, for an append to be parsed after.
fn base_text(
    workspace: &FalcoWorkspace,
    snapshots: Option<&Tenants>,
    definition: &Definition,
) -> String {
    let in_file = workspace
        .definitions
        .iter()
        .find(|d| !d.append && d.kind == definition.kind && d.name == definition.name)
        .map(|d| d.condition.clone());
    let in_snapshot = || {
        definition.tenants.iter().find_map(|tenant| {
            snapshots?
                .get(tenant)?
                .macros
                .get(&definition.name)
                .cloned()
        })
    };
    let in_defaults = || {
        Catalog::cached()
            .macros
            .get(&definition.name)
            .map(|m| m.condition.clone())
    };
    in_file
        .or_else(in_snapshot)
        .or_else(in_defaults)
        .unwrap_or_else(|| "(never_true)".to_owned())
}

fn condition_diagnostics(
    workspace: &FalcoWorkspace,
    snapshots: Option<&Tenants>,
    definition: &Definition,
) -> Vec<Diagnostic> {
    let text = if definition.append {
        format!(
            "{} {}",
            base_text(workspace, snapshots, definition),
            definition.condition
        )
    } else {
        definition.condition.clone()
    };
    let context = |source: &str| Context {
        sysdig: true,
        macro_condition: true,
        source: Some(source.to_owned()),
        tenants: snapshots
            .map(|all| {
                all.iter()
                    .filter(|(tenant, _)| definition.deploys_to(tenant))
                    .map(|(tenant, names)| (tenant.clone(), std::sync::Arc::clone(names)))
                    .collect()
            })
            .unwrap_or_default(),
        definitions: Some(std::sync::Arc::clone(&workspace.definitions)),
        block_tenants: Some(definition.tenants.clone()),
        configured_tenants: workspace.tenants.clone(),
        ..Context::default()
    };
    // Fewest errors, then fewest findings.
    let errors = |found: &[Diagnostic]| {
        (
            found
                .iter()
                .filter(|d| d.severity == Severity::Error)
                .count(),
            found.len(),
        )
    };
    let mut best: Option<Vec<Diagnostic>> = None;
    for source in opentide_core::sysdig::SOURCES
        .iter()
        .filter(|source| source.custom_rules)
    {
        let found = opentide_falco::analyze_with(&text, &context(source.name)).diagnostics;
        if best
            .as_ref()
            .is_none_or(|kept| errors(&found) < errors(kept))
        {
            best = Some(found);
        }
    }
    best.unwrap_or_default()
}

/// `sysdig_falco_base_missing` for `definition`, an append, on each of its
/// tenants where no base is: not in the file, not in the tenant's snapshot,
/// and (without a snapshot) not among the bundled Falco defaults. An error
/// naming the tenants with a snapshot, a warning naming those without one:
/// both are reported when both kinds are there.
fn base_missing(
    workspace: &FalcoWorkspace,
    snapshots: Option<&Tenants>,
    entry: usize,
    definition: &Definition,
) -> Vec<EntryFinding> {
    let catalog = Catalog::cached();
    let mut errors: Vec<&str> = Vec::new();
    let mut warnings: Vec<&str> = Vec::new();
    for tenant in &definition.tenants {
        let in_file = workspace.definitions.iter().any(|d| {
            !d.append
                && d.kind == definition.kind
                && d.name == definition.name
                && d.deploys_to(tenant)
        });
        if in_file {
            continue;
        }
        match snapshots.and_then(|all| all.get(tenant)) {
            Some(names) => {
                let held = match definition.kind {
                    DefinitionKind::Macro => names.macros.contains_key(&definition.name),
                    DefinitionKind::List => names.lists.contains_key(&definition.name),
                };
                if !held {
                    errors.push(tenant);
                }
            }
            None => {
                let held = match definition.kind {
                    DefinitionKind::Macro => catalog.macros.contains_key(&definition.name),
                    DefinitionKind::List => catalog.lists.contains_key(&definition.name),
                };
                if !held {
                    warnings.push(tenant);
                }
            }
        }
    }
    let finding = |tenants: Vec<&str>, severity: Severity| {
        if tenants.is_empty() {
            return None;
        }
        let message = format!(
            "`{}` is appended to for {}, where it has no base: not in this file, nor in the tenant's snapshot or the Falco defaults, so Sysdig refuses the append",
            definition.name,
            opentide_falco::tenants_shown(&tenants)
        );
        let diagnostic = match severity {
            Severity::Error => Diagnostic::error(codes::SYSDIG_FALCO_BASE_MISSING, message, here()),
            _ => Diagnostic::warning(codes::SYSDIG_FALCO_BASE_MISSING, message, here()),
        };
        Some(EntryFinding {
            entry,
            field: "name",
            diagnostic,
        })
    };
    [
        finding(errors, Severity::Error),
        finding(warnings, Severity::Warning),
    ]
    .into_iter()
    .flatten()
    .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_core::sysdig::TenantNames;
    use std::sync::Arc;

    fn entry(
        kind: DefinitionKind,
        name: &str,
        text: &str,
        append: bool,
        tenants: &[&str],
    ) -> Definition {
        Definition {
            kind,
            name: name.to_owned(),
            append,
            condition: if kind == DefinitionKind::Macro {
                text.to_owned()
            } else {
                String::new()
            },
            items: if kind == DefinitionKind::List {
                vec![text.to_owned()]
            } else {
                Vec::new()
            },
            tenants: tenants.iter().map(|t| (*t).to_owned()).collect(),
            path: "f".to_owned(),
        }
    }

    fn workspace(definitions: Vec<Definition>) -> FalcoWorkspace {
        FalcoWorkspace {
            definitions: Arc::from(definitions),
            tenants: vec!["eu3".to_owned(), "us2".to_owned()],
        }
    }

    fn codes_of(findings: &[EntryFinding]) -> Vec<(&str, &str)> {
        findings
            .iter()
            .map(|f| (f.diagnostic.code.as_str(), f.field))
            .collect()
    }

    /// A macro's condition is parsed, and its fields are judged by the
    /// source that knows them: a Kubernetes audit field is no error, one no
    /// source has is.
    #[test]
    fn a_macro_condition_is_parsed_against_every_custom_source() {
        let check = |text: &str| {
            falco_entry_diagnostics(
                &workspace(vec![entry(
                    DefinitionKind::Macro,
                    "m",
                    text,
                    false,
                    &["eu3"],
                )]),
                None,
            )
        };
        assert!(check("evt.type = execve").is_empty());
        let k8s = check("ka.verb = create");
        assert!(
            k8s.is_empty(),
            "{:?}",
            k8s.iter().map(|f| &f.diagnostic).collect::<Vec<_>>()
        );
        let unknown = check("proc.nmae = x");
        assert_eq!(codes_of(&unknown), [("falco_unknown_field", "condition")]);
        let parse = check("evt.type = = execve");
        assert_eq!(parse[0].diagnostic.code, "falco_parse_error");
    }

    /// An append is parsed after its base's text: the file's, a snapshot's,
    /// a default's; with none, after the placeholder.
    #[test]
    fn an_append_is_parsed_after_its_base() {
        let base = entry(
            DefinitionKind::Macro,
            "m",
            "evt.type = execve",
            false,
            &["eu3"],
        );
        let good = entry(
            DefinitionKind::Macro,
            "m",
            "and proc.name = x",
            true,
            &["eu3"],
        );
        assert!(
            falco_entry_diagnostics(&workspace(vec![base.clone(), good.clone()]), None).is_empty()
        );
        // Fine after any base, an error after none: `and` alone leaves a
        // dangling operator whatever precedes it.
        let dangling = entry(DefinitionKind::Macro, "m", "and", true, &["eu3"]);
        let found = falco_entry_diagnostics(&workspace(vec![base, dangling]), None);
        assert_eq!(found[0].diagnostic.code, "falco_parse_error");
        // After a snapshot's base.
        let mut names = TenantNames::default();
        names
            .macros
            .insert("hook".to_owned(), "evt.type = open".to_owned());
        let snapshots: Tenants = [("eu3".to_owned(), Arc::new(names))].into_iter().collect();
        let append = entry(
            DefinitionKind::Macro,
            "hook",
            "or proc.name = x",
            true,
            &["eu3"],
        );
        assert!(falco_entry_diagnostics(&workspace(vec![append]), Some(&snapshots)).is_empty());
        // After a default's: `spawned_process` is a default macro.
        let append = entry(
            DefinitionKind::Macro,
            "spawned_process",
            "and proc.name = x",
            true,
            &["eu3"],
        );
        assert!(falco_entry_diagnostics(&workspace(vec![append]), None).is_empty());
    }

    /// `sysdig_falco_base_missing`: an error on a tenant with a snapshot that
    /// lacks the base, a warning on one without a snapshot and no default;
    /// both are reported when both kinds are there; a base in the file, the
    /// snapshot or the defaults means none.
    #[test]
    fn an_append_with_no_base_is_reported_per_kind_of_tenant() {
        let mut names = TenantNames::default();
        names.lists.insert("has".to_owned(), vec!["a".to_owned()]);
        let snapshots: Tenants = [("eu3".to_owned(), Arc::new(names))].into_iter().collect();
        let append =
            |name: &str, tenants: &[&str]| entry(DefinitionKind::List, name, "x", true, tenants);
        let found = falco_entry_diagnostics(
            &workspace(vec![append("hook", &["eu3", "us2"])]),
            Some(&snapshots),
        );
        assert_eq!(
            codes_of(&found),
            [
                ("sysdig_falco_base_missing", "name"),
                ("sysdig_falco_base_missing", "name")
            ]
        );
        assert_eq!(found[0].diagnostic.severity, Severity::Error);
        assert!(found[0].diagnostic.message.contains("tenant `eu3`"));
        assert_eq!(found[1].diagnostic.severity, Severity::Warning);
        assert!(found[1].diagnostic.message.contains("tenant `us2`"));
        // The snapshot has the base on eu3; us2 has neither a snapshot nor a
        // default.
        let found = falco_entry_diagnostics(
            &workspace(vec![append("has", &["eu3", "us2"])]),
            Some(&snapshots),
        );
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].diagnostic.severity, Severity::Warning);
        // A list base of the file for eu3 only.
        let base = entry(DefinitionKind::List, "hook", "a", false, &["eu3"]);
        let found = falco_entry_diagnostics(
            &workspace(vec![base, append("hook", &["eu3", "us2"])]),
            None,
        );
        assert_eq!(found.len(), 1);
        assert!(found[0].diagnostic.message.contains("tenant `us2`"));
        assert_eq!(found[0].entry, 1);
        // A default list is a base without a snapshot.
        let default_list = opentide_falco::Catalog::cached()
            .lists
            .keys()
            .next()
            .cloned()
            .unwrap();
        let found =
            falco_entry_diagnostics(&workspace(vec![append(&default_list, &["us2"])]), None);
        assert!(found.is_empty());
    }
}

/// The semantic tokens of the Falco in `platforms/sysdig-falco.toml`: each
/// macro's `condition` as the Falco engine highlights it, and each list item
/// as a value (`number` or `string`), every token at the bytes of the file
/// that wrote it, whether the string is basic or literal, on one line or
/// many ([`crate::toml_string`]). A string the file does not write well, and
/// a token that would span two lines, get none.
pub fn highlight_tokens(text: &str) -> Vec<opentide_highlight::HighlightToken> {
    use opentide_core::ByteSpan;
    use toml_edit::{Document, Item, Value};

    let Ok(document) = Document::parse(text) else {
        return Vec::new();
    };
    let mut spans: Vec<(ByteSpan, &'static str)> = Vec::new();
    let mut place = |range: std::ops::Range<usize>, capture: &'static str| {
        let one_line = text
            .get(range.clone())
            .is_some_and(|written| !written.contains('\n'));
        if one_line && range.start < range.end {
            spans.push((ByteSpan::new(range.start, range.end), capture));
        }
    };
    let decoded = |value: &Value| -> Option<crate::toml_string::Decoded> {
        let span = value.span()?;
        crate::toml_string::decode(text.get(span.clone())?, span.start)
    };
    let tables = |name: &str| {
        document
            .get(name)
            .and_then(Item::as_array_of_tables)
            .map(|tables| tables.iter().collect::<Vec<_>>())
            .unwrap_or_default()
    };
    for table in tables("macros") {
        let append = table.get("append").and_then(Item::as_bool).unwrap_or(false);
        let Some(condition) = table.get("condition").and_then(Item::as_value) else {
            continue;
        };
        let Some(decoded) = decoded(condition) else {
            continue;
        };
        let context = opentide_falco::Context {
            sysdig: true,
            macro_condition: true,
            append: (!append).then_some(false),
            ..opentide_falco::Context::default()
        };
        for token in opentide_falco::analyze_with(&decoded.text, &context).tokens {
            let Some(span) = decoded.source_span(token.span.start, token.span.end) else {
                continue;
            };
            let capture = token.capture.as_str();
            if let Some(known) = FALCO_CAPTURES.iter().find(|known| **known == capture) {
                place(span, known);
            }
        }
    }
    for table in tables("lists") {
        let Some(items) = table.get("items").and_then(Item::as_array) else {
            continue;
        };
        for item in items {
            match item {
                Value::String(_) => {
                    let Some(decoded) = decoded(item) else {
                        continue;
                    };
                    let capture = if decoded.text.trim().parse::<f64>().is_ok() {
                        "number"
                    } else {
                        "string"
                    };
                    if let Some(span) = decoded.source_span(0, decoded.text.len()) {
                        place(span, capture);
                    }
                }
                Value::Integer(_) | Value::Float(_) => {
                    if let Some(span) = item.span() {
                        place(span, "number");
                    }
                }
                _ => {}
            }
        }
    }
    let Ok(spec) = opentide_highlight::HighlightSpec::shared() else {
        return Vec::new();
    };
    opentide_highlight::tokens_from_spans(spec, text, &spans).unwrap_or_default()
}

/// The captures of the Falco engine's tokens that a condition in the file
/// gets: the ones the LSP legend colours.
const FALCO_CAPTURES: [&str; 11] = [
    "property", "keyword", "operator", "string", "number", "macro", "function", "constant",
    "boolean", "variable", "comment",
];

/// One diagnostic of `platforms/sysdig-falco.toml`, at a byte span of its
/// text.
#[cfg(feature = "queries")]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FileDiagnostic {
    /// The code.
    pub code: String,
    /// Error or warning.
    pub severity: Severity,
    /// What is wrong.
    pub message: String,
    /// Where, in bytes of the file's text.
    pub span: std::ops::Range<usize>,
}

/// Every diagnostic of the file's `text`: what its reader finds wrong
/// (`opentide_workspace::sysdig_falco::read`: shape, tenants, names,
/// duplicates, cycles), then what the Falco engine finds in each macro's
/// condition and in each append ([`falco_entry_diagnostics`]), against the
/// Sysdig tenants `tenants` of `platforms/sysdig.toml` and the tenants'
/// `snapshots`. The one function an editor needs for the file.
#[cfg(feature = "queries")]
pub fn file_diagnostics(
    text: &str,
    tenants: &[String],
    snapshots: Option<&Tenants>,
) -> Vec<FileDiagnostic> {
    use opentide_workspace::sysdig_falco::{FILE, read};
    let fs = opentide_workspace::MemoryFs::new();
    let root = std::path::Path::new("/file");
    fs.write(root.join(FILE), text);
    let read = read(&fs, root, tenants);
    let mut out: Vec<FileDiagnostic> = read
        .issues
        .iter()
        .map(|issue| FileDiagnostic {
            code: issue.code.to_owned(),
            severity: Severity::Error,
            message: issue.message.clone(),
            span: issue.span.clone(),
        })
        .collect();
    let entries: Vec<&opentide_workspace::sysdig_falco::Entry> =
        read.entries.iter().filter(|e| e.enabled).collect();
    let workspace = FalcoWorkspace {
        definitions: entries
            .iter()
            .map(|e| opentide_workspace::catalogs::falco::definition(e))
            .collect(),
        tenants: tenants.to_vec(),
    };
    for finding in falco_entry_diagnostics(&workspace, snapshots) {
        let Some(entry) = entries.get(finding.entry) else {
            continue;
        };
        let span = if finding.field == "condition" {
            &entry.body_span
        } else {
            &entry.name_span
        };
        out.push(FileDiagnostic {
            code: finding.diagnostic.code,
            severity: finding.diagnostic.severity,
            message: finding.diagnostic.message,
            span: span.clone(),
        });
    }
    out
}

#[cfg(all(test, feature = "queries"))]
mod file_tests {
    use super::*;

    const FILE_TEXT: &str = "[[macros]]\nname = \"m\"\ntenants = [\"eu3\", \"nope\"]\ncondition = \"evt.type = = execve\"\n\n[[macros]]\nname = \"hook\"\ntenants = [\"eu3\"]\nappend = true\ncondition = \"and proc.name = x\"\n";

    /// Every diagnostic of the file from its text, each at its byte span: the
    /// reader's (a tenant the workspace does not configure), then the
    /// engine's (a condition that does not parse, an append with no base).
    #[test]
    fn every_diagnostic_of_the_file_comes_from_its_text() {
        let tenants = vec!["eu3".to_owned()];
        let found = file_diagnostics(FILE_TEXT, &tenants, None);
        let codes: Vec<(&str, Severity)> = found
            .iter()
            .map(|f| (f.code.as_str(), f.severity))
            .collect();
        assert_eq!(
            codes,
            [
                ("sysdig_falco_tenant", Severity::Error),
                ("falco_parse_error", Severity::Error),
                ("sysdig_falco_base_missing", Severity::Warning),
            ]
        );
        let at = |i: usize| FILE_TEXT.get(found[i].span.clone()).unwrap_or_default();
        assert!(at(0).contains("nope"), "{}", at(0));
        assert!(at(1).contains("= ="), "{}", at(1));
        assert_eq!(at(2), "\"hook\"");
        // A clean file has none; a file that is not there has none.
        assert!(file_diagnostics("", &tenants, None).is_empty());
        assert!(
            file_diagnostics(
                "[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = \"evt.type = execve\"\n",
                &tenants,
                None
            )
            .is_empty()
        );
    }
}

#[cfg(test)]
mod highlight_tests {
    use super::*;

    /// `(text the token covers, capture)` of each token of `text`.
    fn tokens(text: &str) -> Vec<(String, String)> {
        highlight_tokens(text)
            .into_iter()
            .map(|t| {
                (
                    text.get(t.span.start..t.span.end).unwrap().to_owned(),
                    t.capture,
                )
            })
            .collect()
    }

    fn has(found: &[(String, String)], text: &str, capture: &str) -> bool {
        found.iter().any(|(t, c)| t == text && c == capture)
    }

    #[test]
    fn a_condition_is_highlighted_where_a_basic_or_a_literal_string_wrote_it() {
        let basic = "[[macros]]\nname = \"m\"\ncondition = \"proc.name in (\\\"a b\\\", 8080) and some_macro\"\n";
        let found = tokens(basic);
        assert!(has(&found, "proc.name", "property"), "{found:?}");
        assert!(has(&found, "in", "keyword"), "{found:?}");
        // A quoted value is written with its escaped quotes.
        assert!(has(&found, "\\\"a b\\\"", "string"), "{found:?}");
        assert!(has(&found, "8080", "number"), "{found:?}");
        assert!(has(&found, "some_macro", "macro"), "{found:?}");

        let literal = "[[macros]]\nname = 'm'\ncondition = 'proc.name = \"x\" and some_macro'\n";
        let found = tokens(literal);
        assert!(has(&found, "proc.name", "property"), "{found:?}");
        assert!(has(&found, "\"x\"", "string"), "{found:?}");
        assert!(has(&found, "some_macro", "macro"), "{found:?}");
    }

    #[test]
    fn a_multi_line_condition_is_highlighted_line_by_line() {
        let text = "[[macros]]\nname = \"m\"\ncondition = \"\"\"\n  proc.name = x\n  and \\\n  some_macro\n\"\"\"\n";
        let found = tokens(text);
        assert!(has(&found, "proc.name", "property"), "{found:?}");
        assert!(has(&found, "and", "keyword"), "{found:?}");
        assert!(has(&found, "some_macro", "macro"), "{found:?}");
        let lines: Vec<u32> = highlight_tokens(text)
            .iter()
            .filter(|t| t.capture == "macro")
            .map(|t| t.range.start.line)
            .collect();
        assert_eq!(lines, [5]);
    }

    #[test]
    fn an_append_is_a_fragment_and_list_items_are_values() {
        let text = "[[macros]]\nname = \"m\"\nappend = true\ncondition = \"and proc.name = x\"\n\n[[lists]]\nname = \"l\"\nitems = [\"gitlab-runner\", 8080, 1.5, '42', true, \"a\\tb\"]\n";
        let found = tokens(text);
        assert!(has(&found, "and", "keyword"), "{found:?}");
        assert!(
            has(&found, "\"gitlab-runner\"", "string") || has(&found, "gitlab-runner", "string"),
            "{found:?}"
        );
        assert!(has(&found, "8080", "number"), "{found:?}");
        assert!(has(&found, "1.5", "number"), "{found:?}");
        assert!(has(&found, "42", "number"), "{found:?}");
        assert!(has(&found, "a\\tb", "string"), "{found:?}");
        // A boolean is no item of a list.
        assert!(!found.iter().any(|(t, _)| t == "true"), "{found:?}");
    }

    #[test]
    fn a_file_that_is_not_toml_or_a_string_that_is_not_one_has_none() {
        assert!(highlight_tokens("[[macros\n").is_empty());
        assert!(highlight_tokens("").is_empty());
        assert!(highlight_tokens("[[macros]]\nname = \"m\"\ncondition = 5\n").is_empty());
        assert!(highlight_tokens("[[macros]]\nname = \"m\"\ncondition = \"a\\qb\"\n").is_empty());
    }
}
