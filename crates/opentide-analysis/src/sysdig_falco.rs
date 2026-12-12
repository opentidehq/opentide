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
/// fewest unknown fields in it (`syscall` on a tie), and a field no source has
/// is `falco_unknown_field`.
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

/// The text of `definition`'s base, for an append to be parsed after: the
/// file's base for one of its tenants, else a snapshot's on one of its tenants, else (only for a
/// tenant with no snapshot) a bundled default's; `None` when there is none.
fn base_text(
    workspace: &FalcoWorkspace,
    snapshots: Option<&Tenants>,
    definition: &Definition,
) -> Option<String> {
    let in_file = workspace
        .definitions
        .iter()
        .find(|d| {
            !d.append
                && d.kind == definition.kind
                && d.name == definition.name
                // The base defined for the same tenant, not for another.
                && definition.tenants.iter().any(|t| d.deploys_to(t))
        })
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
        // Step 4 is only for a tenant without a snapshot.
        let unsnapshotted = definition
            .tenants
            .iter()
            .any(|tenant| snapshots.is_none_or(|all| !all.contains_key(tenant)));
        if !unsnapshotted {
            return None;
        }
        Catalog::cached()
            .macros
            .get(&definition.name)
            .map(|m| m.condition.clone())
    };
    in_file.or_else(in_snapshot).or_else(in_defaults)
}

fn condition_diagnostics(
    workspace: &FalcoWorkspace,
    snapshots: Option<&Tenants>,
    definition: &Definition,
) -> Vec<Diagnostic> {
    let mut placeholder = false;
    let text = if definition.append {
        // An append that does not join (`falco_append_condition`) is the
        // file's reader's finding: it does not parse after its base either,
        // and is not said twice.
        if !definition
            .condition
            .trim_start()
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .next()
            .is_some_and(|word| word == "and" || word == "or")
        {
            return Vec::new();
        }
        let base = base_text(workspace, snapshots, definition).unwrap_or_else(|| {
            // No base: `sysdig_falco_base_missing` says so, and the append
            // is parsed after a placeholder that is no unknown macro.
            placeholder = true;
            "(never_true)".to_owned()
        });
        format!("{base} {}", definition.condition)
    } else {
        definition.condition.clone()
    };
    let context = |source: &str| Context {
        sysdig: true,
        macro_condition: true,
        source: Some(source.to_owned()),
        macros: if placeholder {
            [("never_true".to_owned(), "evt.type = none".to_owned())]
                .into_iter()
                .collect()
        } else {
            std::collections::BTreeMap::new()
        },
        tenants: snapshots
            .map(|all| {
                all.iter()
                    .filter(|(tenant, _)| definition.deploys_to(tenant))
                    .map(|(tenant, names)| (tenant.clone(), std::sync::Arc::clone(names)))
                    .collect()
            })
            .unwrap_or_default(),
        definitions: Some(std::sync::Arc::clone(&workspace.definitions)),
        // The macro's own tenants are the ones it reaches: the workspace's
        // configured tenants only stand in when a block names none.
        block_tenants: Some(definition.tenants.clone()),
        ..Context::default()
    };
    // A macro names no source, so each custom source judges its condition
    // and the one with the fewest unknown fields wins (`syscall`, the
    // default, on a tie). A field only another source knows picks that
    // source, even when its operator or argument is wrong there: the
    // finding then names the real problem. Some sources only warn of an
    // unknown field (Sysdig runs no validator for them), so every unknown
    // field counts, whatever its severity.
    let faults = |found: &[Diagnostic]| {
        found
            .iter()
            .filter(|d| d.code == codes::FALCO_UNKNOWN_FIELD)
            .count()
    };
    let mut sources: Vec<&str> = opentide_core::sysdig::SOURCES
        .iter()
        .filter(|source| source.custom_rules)
        .map(|source| source.name)
        .collect();
    sources.sort_by_key(|name| *name != opentide_core::sysdig::DEFAULT_SOURCE);
    let mut best: Option<Vec<Diagnostic>> = None;
    for source in sources {
        let found = opentide_falco::analyze_with(&text, &context(source)).diagnostics;
        if best
            .as_ref()
            .is_none_or(|kept| faults(&found) < faults(kept))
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
        // The source that reports it is `syscall`'s: not one that only
        // warns of an unknown field.
        assert_eq!(unknown[0].diagnostic.severity, Severity::Error);
        assert!(
            unknown[0].diagnostic.message.contains("syscall"),
            "{}",
            unknown[0].diagnostic.message
        );
        // A field only one source knows picks that source, and its fault is
        // the one reported, though the operator or argument is wrong there.
        let aws = check("ec2.imageids = x");
        assert_eq!(codes_of(&aws), [("falco_operator_type", "condition")]);
        let k8s_argument = check("ka.req.binding.subject.has_name exists");
        assert_eq!(
            codes_of(&k8s_argument),
            [("falco_field_argument", "condition")]
        );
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

    fn snapshot_of(tenant: &str, macros: &[(&str, &str)]) -> Tenants {
        let mut names = TenantNames::default();
        for (name, condition) in macros {
            names
                .macros
                .insert((*name).to_owned(), (*condition).to_owned());
        }
        [(tenant.to_owned(), Arc::new(names))].into_iter().collect()
    }

    /// An append's base text: the file's base of the same kind and name
    /// that deploys to one of its tenants, else a snapshot's, else (only for
    /// a tenant with no snapshot) the bundled default's.
    #[test]
    fn an_appends_base_text_is_the_first_base_that_reaches_it() {
        let append = entry(DefinitionKind::Macro, "hook", "and a = b", true, &["eu3"]);
        // Nothing anywhere: none.
        assert_eq!(
            base_text(&workspace(vec![append.clone()]), None, &append),
            None
        );
        // A list of the same name is no macro's base; another name is none.
        let list = entry(DefinitionKind::List, "hook", "x", false, &["eu3"]);
        let other = entry(
            DefinitionKind::Macro,
            "other",
            "evt.type = open",
            false,
            &["eu3"],
        );
        let base = entry(
            DefinitionKind::Macro,
            "hook",
            "evt.type = execve",
            false,
            &["eu3"],
        );
        let ws = workspace(vec![list, other, base, append.clone()]);
        assert_eq!(
            base_text(&ws, None, &append).as_deref(),
            Some("evt.type = execve")
        );
        // The file's base wins over a snapshot's.
        let snapshots = snapshot_of("eu3", &[("hook", "evt.type = snap")]);
        assert_eq!(
            base_text(&ws, Some(&snapshots), &append).as_deref(),
            Some("evt.type = execve")
        );
        // Without one in the file, the snapshot's.
        let ws = workspace(vec![append.clone()]);
        assert_eq!(
            base_text(&ws, Some(&snapshots), &append).as_deref(),
            Some("evt.type = snap")
        );
        // A bundled default is a base for a tenant with no snapshot only.
        let (name, condition) = {
            let catalog = Catalog::cached();
            let (name, m) = catalog.macros.iter().next().expect("a default macro");
            (name.clone(), m.condition.clone())
        };
        let default_append = entry(DefinitionKind::Macro, &name, "and a = b", true, &["eu3"]);
        let ws = workspace(vec![default_append.clone()]);
        assert_eq!(
            base_text(&ws, None, &default_append).as_deref(),
            Some(condition.as_str())
        );
        let elsewhere = snapshot_of("us2", &[]);
        assert_eq!(
            base_text(&ws, Some(&elsewhere), &default_append).as_deref(),
            Some(condition.as_str())
        );
        let held = snapshot_of("eu3", &[]);
        assert_eq!(base_text(&ws, Some(&held), &default_append), None);
    }

    /// A macro's condition is parsed with what its tenants know: their
    /// snapshots' macros, the file's other definitions and where they
    /// deploy, and Sysdig's own rules for a `k8s_audit` list operator.
    #[test]
    fn a_macro_condition_sees_its_tenants_names() {
        let check = |condition: &str, others: Vec<Definition>, snapshots: Option<&Tenants>| {
            let mut all = vec![entry(
                DefinitionKind::Macro,
                "m",
                condition,
                false,
                &["eu3"],
            )];
            all.extend(others);
            codes_of(&falco_entry_diagnostics(&workspace(all), snapshots))
                .into_iter()
                .map(|(code, _)| code.to_owned())
                .collect::<Vec<_>>()
        };
        // The tenant's snapshot knows `tenant_spawn`; without it the name is
        // unknown.
        let snapshots = snapshot_of("eu3", &[("tenant_spawn", "evt.type = execve")]);
        assert!(check("tenant_spawn and proc.name = x", vec![], Some(&snapshots)).is_empty());
        assert_eq!(
            check("tenant_spawn and proc.name = x", vec![], None),
            ["falco_unknown_macro"]
        );
        // The file's definition resolves a name, where it deploys.
        let ws_macro = |tenants: &[&str]| {
            entry(
                DefinitionKind::Macro,
                "ws_macro",
                "evt.type = open",
                false,
                tenants,
            )
        };
        assert!(check("ws_macro and proc.name = x", vec![ws_macro(&["eu3"])], None).is_empty());
        // A definition for another tenant is not deployed to this macro's.
        assert_eq!(
            check("ws_macro and proc.name = x", vec![ws_macro(&["us2"])], None),
            ["sysdig_falco_not_deployed"]
        );
        // Sysdig's `k8s_audit` refuses a bare list operand; a field only
        // that source knows is judged by it.
        assert_eq!(
            check("ka.verb in create", vec![], None),
            ["falco_bare_list_operand"]
        );
    }

    /// An append is judged when it joins (`and`, `or`) and is the reader's
    /// otherwise.
    #[test]
    fn an_append_joins_with_and_or_or() {
        let found = |text: &str| {
            falco_entry_diagnostics(
                &workspace(vec![
                    entry(
                        DefinitionKind::Macro,
                        "hook",
                        "evt.type = execve",
                        false,
                        &["eu3"],
                    ),
                    entry(DefinitionKind::Macro, "hook", text, true, &["eu3"]),
                ]),
                None,
            )
            .into_iter()
            .filter(|f| f.entry == 1)
            .map(|f| f.diagnostic.code)
            .collect::<Vec<_>>()
        };
        assert_eq!(found("and proc.nmae = x"), ["falco_unknown_field"]);
        assert_eq!(found("or proc.nmae = x"), ["falco_unknown_field"]);
        assert!(found("proc.nmae = x").is_empty());
    }

    /// An append's base that is broken is broken in the append's text too,
    /// and only the base of the same kind and name counts.
    #[test]
    fn an_append_is_parsed_after_the_right_base() {
        let found = |others: Vec<Definition>| {
            let mut all = others;
            all.push(entry(
                DefinitionKind::Macro,
                "hook",
                "and proc.name = x",
                true,
                &["eu3"],
            ));
            let at = all.len() - 1;
            falco_entry_diagnostics(&workspace(all), None)
                .into_iter()
                .filter(|f| f.entry == at)
                .map(|f| f.diagnostic.code)
                .collect::<Vec<_>>()
        };
        let broken = |name: &str| {
            entry(
                DefinitionKind::Macro,
                name,
                "evt.type = = a",
                false,
                &["eu3"],
            )
        };
        let good = entry(
            DefinitionKind::Macro,
            "hook",
            "evt.type = execve",
            false,
            &["eu3"],
        );
        assert!(found(vec![broken("other"), good.clone()]).is_empty());
        assert!(
            found(vec![
                entry(DefinitionKind::List, "hook", "a", false, &["eu3"]),
                good,
            ])
            .is_empty()
        );
        assert_eq!(found(vec![broken("hook")]), ["falco_parse_error"]);
    }
}

/// The semantic tokens of the Falco in `platforms/sysdig-falco.toml`: each
/// macro's `condition` as the Falco engine highlights it, and each list item
/// as a value (`number` or `string`), every token at the bytes of the file
/// that wrote it, whether the string is basic or literal, on one line or
/// many ([`crate::toml_string`]). The entries and their spans are the file
/// reader's (`opentide_workspace::sysdig_falco::parse`, which keeps the
/// entries that read when another does not): the condition's value, and each
/// item's own element. A string the file does not write well, and a token
/// that would span two lines, get none.
#[cfg(feature = "sysdig-falco")]
pub fn highlight_tokens(text: &str) -> Vec<opentide_highlight::HighlightToken> {
    use opentide_core::ByteSpan;
    use opentide_workspace::sysdig_falco::{Body, parse};

    let mut spans: Vec<(ByteSpan, &'static str)> = Vec::new();
    let mut place = |range: std::ops::Range<usize>, capture: &'static str| {
        let one_line = text
            .get(range.clone())
            .is_some_and(|written| !written.contains('\n'));
        if one_line && range.start < range.end {
            spans.push((ByteSpan::new(range.start, range.end), capture));
        }
    };
    let decode = |span: &std::ops::Range<usize>| {
        crate::toml_string::decode(text.get(span.clone())?, span.start)
    };
    for entry in &parse(text, &[]).entries {
        match &entry.body {
            Body::Condition(_) => {
                let Some(decoded) = decode(&entry.body_span) else {
                    continue;
                };
                let context = opentide_falco::Context {
                    sysdig: true,
                    macro_condition: true,
                    append: (!entry.append).then_some(false),
                    ..opentide_falco::Context::default()
                };
                for token in opentide_falco::analyze_with(&decoded.text, &context).tokens {
                    let Some(span) = decoded.source_span(token.span.start, token.span.end) else {
                        continue;
                    };
                    if let Some(known) = FALCO_CAPTURES
                        .iter()
                        .find(|known| **known == token.capture.as_str())
                    {
                        place(span, known);
                    }
                }
            }
            Body::Items(_) => {
                for item in &entry.item_spans {
                    let Some(written) = text.get(item.clone()) else {
                        continue;
                    };
                    if written.starts_with(['"', '\'']) {
                        let Some(decoded) = decode(item) else {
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
                    } else if written.parse::<f64>().is_ok() {
                        // An integer or a float as written; a boolean is no item.
                        place(item.clone(), "number");
                    }
                }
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
#[cfg(feature = "sysdig-falco")]
const FALCO_CAPTURES: [&str; 11] = [
    "property", "keyword", "operator", "string", "number", "macro", "function", "constant",
    "boolean", "variable", "comment",
];

/// One diagnostic of `platforms/sysdig-falco.toml`, at a byte span of its
/// text.
#[cfg(feature = "sysdig-falco")]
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

/// Where in the file the engine's finding on a macro's condition is: the
/// token it names, when the condition is the text the engine read (a whole
/// condition, its lines as written); else the whole value. An append is read
/// after its base's text, so its columns are not the file's.
#[cfg(feature = "sysdig-falco")]
fn condition_span(
    text: &str,
    entry: &opentide_workspace::sysdig_falco::Entry,
    found: &opentide_core::Diagnostic,
) -> std::ops::Range<usize> {
    use opentide_workspace::sysdig_falco::Body;
    let narrowed = (|| {
        let Body::Condition(joined) = &entry.body else {
            return None;
        };
        let decoded =
            crate::toml_string::decode(text.get(entry.body_span.clone())?, entry.body_span.start)?;
        // The engine read the condition with its lines joined: the offsets
        // of the text are the file's only where the two are one text.
        if entry.append || decoded.text != *joined {
            return None;
        }
        let lines = opentide_core::LineIndex::new(&decoded.text);
        let start = lines.offset(found.range.start);
        let end = lines.offset(found.range.end);
        decoded.source_span(start, end.min(decoded.text.len()))
    })();
    narrowed.unwrap_or_else(|| entry.body_span.clone())
}

/// Every diagnostic of the file's `text`, one composition for `opentide
/// validate` and the editor: what its reader finds wrong
/// (`opentide_workspace::sysdig_falco::read`: shape, tenants, names,
/// duplicates, cycles), then what the Falco engine finds in each macro's
/// condition and in each append ([`falco_entry_diagnostics`]), against the
/// Sysdig tenants `tenants` of `platforms/sysdig.toml` and the tenants'
/// `snapshots`. The one function a caller needs for the file.
#[cfg(feature = "sysdig-falco")]
pub fn diagnostics(
    text: &str,
    tenants: &[String],
    snapshots: Option<&Tenants>,
) -> Vec<FileDiagnostic> {
    // Parsed from the text, so an unsaved buffer is checked as it is.
    let read = opentide_workspace::sysdig_falco::parse(text, tenants);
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
            condition_span(text, entry, &finding.diagnostic)
        } else {
            entry.name_span.clone()
        };
        out.push(FileDiagnostic {
            code: finding.diagnostic.code,
            severity: finding.diagnostic.severity,
            message: finding.diagnostic.message,
            span,
        });
    }
    out
}

#[cfg(all(test, feature = "sysdig-falco"))]
mod file_tests {
    use super::*;
    use opentide_core::sysdig::TenantNames;
    use std::sync::Arc;

    const FILE_TEXT: &str = "[[macros]]\nname = \"m\"\ntenants = [\"eu3\", \"nope\"]\ncondition = \"evt.type = = execve\"\n\n[[macros]]\nname = \"hook\"\ntenants = [\"eu3\"]\nappend = true\ncondition = \"and proc.name = x\"\n";

    /// Every diagnostic of the file from its text, each at its byte span: the
    /// reader's (a tenant the workspace does not configure), then the
    /// engine's (a condition that does not parse, an append with no base).
    #[test]
    fn every_diagnostic_of_the_file_comes_from_its_text() {
        let tenants = vec!["eu3".to_owned()];
        let found = diagnostics(FILE_TEXT, &tenants, None);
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
        // At the second `=`, the token the engine names, not the whole value.
        assert_eq!(at(1), "=");
        assert_eq!(found[1].span.start, FILE_TEXT.find("= =").unwrap() + 2);
        assert_eq!(at(2), "\"hook\"");
        // A clean file has none; a file that is not there has none.
        assert!(diagnostics("", &tenants, None).is_empty());
        assert!(
            diagnostics(
                "[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = \"evt.type = execve\"\n",
                &tenants,
                None
            )
            .is_empty()
        );
    }

    /// The text a diagnostic of `text` is at.
    fn covered<'a>(text: &'a str, found: &FileDiagnostic) -> &'a str {
        text.get(found.span.clone()).unwrap_or_default()
    }

    /// An unknown tenant is found at its own element, and an engine finding
    /// on a whole one-line condition at the token it names; a condition over
    /// several lines, or an append (read after its base), at the whole value.
    #[test]
    fn a_finding_is_at_the_smallest_place_that_is_the_files() {
        let tenants = vec!["eu3".to_owned()];
        let one = "[[macros]]\nname = \"m\"\ntenants = [\"eu3\", \"nope\", \"other\"]\ncondition = \"evt.type = open and container.nope = 1\"\n";
        let found = diagnostics(one, &tenants, None);
        let tenant: Vec<&str> = found
            .iter()
            .filter(|f| f.code == "sysdig_falco_tenant")
            .map(|f| covered(one, f))
            .collect();
        assert_eq!(tenant, ["\"nope\"", "\"other\""]);
        let field = found
            .iter()
            .find(|f| f.code == "falco_unknown_field" && f.message.contains("container.nope"))
            .unwrap();
        assert_eq!(covered(one, field), "container.nope");

        let many = "[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = \"\"\"\n  evt.type = open\n  and container.nope = 1\n\"\"\"\n";
        let found = diagnostics(many, &tenants, None);
        let field = found
            .iter()
            .find(|f| f.code == "falco_unknown_field" && f.message.contains("container.nope"))
            .unwrap();
        assert!(
            covered(many, field).starts_with("\"\"\"\n"),
            "{}",
            covered(many, field)
        );

        // `container` is a macro of the Falco defaults: an append to it is
        // read after its text, and marked whole.
        let append = "[[macros]]\nname = \"container\"\nappend = true\ntenants = [\"eu3\"]\ncondition = \"and container.nope = 1\"\n";
        let found = diagnostics(append, &tenants, None);
        let field = found
            .iter()
            .find(|f| f.code == "falco_unknown_field" && f.message.contains("container.nope"))
            .unwrap();
        assert_eq!(covered(append, field), "\"and container.nope = 1\"");
    }

    /// An append is read after its base's text, so the engine's columns are
    /// the base's and the fragment's together: its finding is at the whole
    /// value, whatever the length of the base in the file.
    #[test]
    fn an_append_is_marked_whole_even_after_a_short_base_in_the_file() {
        let tenants = vec!["eu3".to_owned()];
        let text = "[[macros]]\nname = \"b\"\ntenants = [\"eu3\"]\ncondition = \"a\"\n\n[[macros]]\nname = \"b\"\nappend = true\ntenants = [\"eu3\"]\ncondition = \"and container.nope = 1\"\n";
        let found = diagnostics(text, &tenants, None);
        let field = found
            .iter()
            .find(|f| f.code == "falco_unknown_field" && f.message.contains("container.nope"))
            .unwrap_or_else(|| panic!("{found:?}"));
        assert_eq!(covered(text, field), "\"and container.nope = 1\"");
    }

    /// An append is parsed after the base of its own tenant: another
    /// tenant's base is no base for it.
    #[test]
    fn an_append_is_parsed_after_its_tenants_base() {
        let tenants = vec!["eu3".to_owned(), "us2".to_owned()];
        let text = |base_tenant: &str| {
            format!(
                "[[macros]]\nname = \"ws_hook\"\ntenants = [\"{base_tenant}\"]\ncondition = \"evt.type = execve\"\n\n[[macros]]\nname = \"ws_hook\"\ntenants = [\"eu3\"]\nappend = true\ncondition = \"and proc.name = x\"\n"
            )
        };
        let codes = |text: &str| -> Vec<String> {
            diagnostics(text, &tenants, None)
                .into_iter()
                .map(|f| f.code)
                .collect()
        };
        assert!(codes(&text("eu3")).is_empty());
        // The base is for us2 only: eu3's append has none.
        assert_eq!(codes(&text("us2")), ["sysdig_falco_base_missing"]);
    }

    /// An append is one finding for one fault, counting every code: one that
    /// does not join is `falco_append_condition` and nothing else, one with
    /// no base is `sysdig_falco_base_missing` and no unknown placeholder,
    /// and a default is no base for a tenant with a snapshot.
    #[test]
    fn an_append_fault_is_said_once() {
        let tenants = vec!["eu3".to_owned()];
        let codes = |text: &str, snapshots: Option<&Tenants>| -> Vec<String> {
            diagnostics(text, &tenants, snapshots)
                .into_iter()
                .map(|f| f.code)
                .collect()
        };
        let append = |name: &str, condition: &str| {
            format!(
                "[[macros]]\nname = \"{name}\"\ntenants = [\"eu3\"]\nappend = true\ncondition = \"{condition}\"\n"
            )
        };
        // Does not join: the reader's finding alone, on a known base.
        assert_eq!(
            codes(&append("spawned_process", "proc.name = x"), None),
            ["falco_append_condition"]
        );
        // No base, no snapshot: the base's absence alone.
        assert_eq!(
            codes(&append("ws_hook", "and proc.name = x"), None),
            ["sysdig_falco_base_missing"]
        );
        // And both faults: each once.
        assert_eq!(
            codes(&append("ws_hook", "proc.name = x"), None),
            ["falco_append_condition", "sysdig_falco_base_missing"]
        );
        // A snapshot that lacks a default's name: no default for the tenant.
        let snapshots: Tenants = [("eu3".to_owned(), Arc::new(TenantNames::default()))]
            .into_iter()
            .collect();
        assert_eq!(
            codes(
                &append("spawned_process", "and proc.name = x"),
                Some(&snapshots)
            ),
            ["sysdig_falco_base_missing"]
        );
        // With a snapshot that has it, the base is its text.
        let mut names = TenantNames::default();
        names
            .macros
            .insert("spawned_process".to_owned(), "evt.type = execve".to_owned());
        let snapshots: Tenants = [("eu3".to_owned(), Arc::new(names))].into_iter().collect();
        assert!(
            codes(
                &append("spawned_process", "and proc.name = x"),
                Some(&snapshots)
            )
            .is_empty()
        );
    }
}

#[cfg(all(test, feature = "sysdig-falco"))]
mod highlight_tests {
    use super::*;

    /// `(text the token covers, capture)` of each token of `text`.
    fn tokens(text: &str) -> Vec<(String, String)> {
        highlight_tokens(text)
            .into_iter()
            .map(|t| {
                (
                    text.get(t.span.start..t.span.end)
                        .unwrap_or_default()
                        .to_owned(),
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
        let basic = "[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = \"proc.name in (\\\"a b\\\", 8080) and some_macro\"\n";
        let found = tokens(basic);
        assert!(has(&found, "proc.name", "property"), "{found:?}");
        assert!(has(&found, "in", "keyword"), "{found:?}");
        // A quoted value is written with its escaped quotes.
        assert!(has(&found, "\\\"a b\\\"", "string"), "{found:?}");
        assert!(has(&found, "8080", "number"), "{found:?}");
        assert!(has(&found, "some_macro", "macro"), "{found:?}");

        let literal = "[[macros]]\nname = 'm'\ntenants = [\"eu3\"]\ncondition = 'proc.name = \"x\" and some_macro'\n";
        let found = tokens(literal);
        assert!(has(&found, "proc.name", "property"), "{found:?}");
        assert!(has(&found, "\"x\"", "string"), "{found:?}");
        assert!(has(&found, "some_macro", "macro"), "{found:?}");
    }

    #[test]
    fn a_multi_line_condition_is_highlighted_line_by_line() {
        let text = "[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = \"\"\"\n  proc.name = x\n  and \\\n  some_macro\n\"\"\"\n";
        let found = tokens(text);
        assert!(has(&found, "proc.name", "property"), "{found:?}");
        assert!(has(&found, "and", "keyword"), "{found:?}");
        assert!(has(&found, "some_macro", "macro"), "{found:?}");
        let lines: Vec<u32> = highlight_tokens(text)
            .iter()
            .filter(|t| t.capture == "macro")
            .map(|t| t.range.start.line)
            .collect();
        assert_eq!(lines, [6]);
    }

    #[test]
    fn an_append_is_a_fragment_and_list_items_are_values() {
        let text = "[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\nappend = true\ncondition = \"and proc.name = x\"\n\n[[lists]]\nname = \"l\"\ntenants = [\"eu3\"]\nitems = [\"gitlab-runner\", 8080, 1.5, '42', \"a\\tb\"]\n";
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
        // A list with a boolean among its items is not read: no token of it.
        let bad =
            "[[lists]]\nname = \"l\"\ntenants = [\"eu3\"]\nitems = [\"gitlab-runner\", true]\n";
        assert!(tokens(bad).is_empty(), "{:?}", tokens(bad));
    }

    #[test]
    fn an_entry_that_does_not_read_leaves_the_others_highlighted() {
        // The first list holds a boolean and the first macro names no tenant.
        let text = "[[lists]]\nname = \"bad\"\ntenants = [\"eu3\"]\nitems = [true]\n\n[[macros]]\nname = \"no_tenant\"\ncondition = \"proc.name = a\"\n\n[[macros]]\nname = \"good\"\ntenants = [\"eu3\"]\ncondition = \"proc.name = b\"\n";
        let found = tokens(text);
        assert!(has(&found, "proc.name", "property"), "{found:?}");
        let at = highlight_tokens(text)
            .iter()
            .filter(|t| t.capture == "property")
            .map(|t| t.range.start.line)
            .collect::<Vec<_>>();
        // Only the good macro's condition (line 12), not the one without a tenant (line 7).
        assert_eq!(at, [12]);
    }

    #[test]
    fn a_file_that_is_not_toml_or_a_string_that_is_not_one_has_none() {
        assert!(highlight_tokens("[[macros\n").is_empty());
        assert!(highlight_tokens("").is_empty());
        assert!(
            highlight_tokens("[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = 5\n")
                .is_empty()
        );
        assert!(
            highlight_tokens(
                "[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = \"a\\qb\"\n"
            )
            .is_empty()
        );
    }
}
