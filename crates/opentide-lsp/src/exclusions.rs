//! A rule's exclusions in the editor (exclusions 1.0, "The language server").
//!
//! The findings on a rule are `validate`'s, which compiles each query the
//! rule is deployed as with deploy's compiler
//! ([`opentide_workspace::exclusions`]); this module adds what only an editor
//! shows: the findings of an open `exclusions.toml` against the rules, the
//! links between a failing query and its entry, the code lenses and the
//! `opentide/compiledExclusions` request.
//!
//! Verus: out of scope (rule 3): maps the workspace's answers to protocol values

use std::path::{Path, PathBuf};

use lsp_types as lsp;
use opentide_analysis::{ConfigIssue, place_configuration_issues};
use opentide_schema::platforms::PlatformId;
use opentide_workspace::Workspace;
use opentide_workspace::exclusions::Unsafe;
use opentide_workspace::validate::exclusions::{CompiledBlock, Instead};
use serde_json::{Value, json};

use crate::handlers::{custom, file_uri, lsp_range};
use crate::session::{Session, workspace_path};
use crate::uri::uri_to_path;

/// The command a lens over a block's query runs: a client shows what
/// `opentide/compiledExclusions` answers for its arguments, a document's URI
/// and a platform (see docs/engine/EDITORS.md).
pub(crate) const SHOW_COMPILED: &str = "opentide.showCompiledExclusions";

/// The platforms whose queries hold exclusions.
fn compiling() -> impl Iterator<Item = PlatformId> {
    PlatformId::ALL
        .into_iter()
        .filter(|id| opentide_workspace::exclusions::compiles(*id))
}

/// Whether `path` is an `exclusions.toml` of a configuration folder.
pub(crate) fn is_exclusions_file(path: &str) -> bool {
    path.replace('\\', "/")
        .ends_with("/.opentide/configurations/exclusions.toml")
}

/// What `read` finds in the workspace of root `root` with the open buffers,
/// and `path` as that workspace names it.
fn in_workspace<T>(
    session: &Session,
    root: Option<usize>,
    path: &str,
    read: impl FnOnce(&Workspace, &Path) -> T,
) -> Option<T> {
    let r = session.roots.get(root?)?;
    let buffers = session.buffers(root);
    let mut checks = r.checks.try_borrow_mut().ok()?;
    let path = checks.resolve(&workspace_path(path));
    checks
        .workspace(&r.path, buffers)
        .map(|workspace| read(workspace, &path))
}

/// The range of the key at `field_path` in the TOML `text`.
fn toml_range(text: &str, field_path: Vec<String>) -> Option<lsp::Range> {
    let issue = ConfigIssue {
        code: String::new(),
        field_path,
        severity: opentide_core::Severity::Hint,
        message: String::new(),
    };
    place_configuration_issues(text, vec![issue])
        .first()
        .map(|placed| lsp_range(placed.range))
}

/// Where `why` points in the rule `text`, its block at `block`: the
/// occurrence it names of its text within the value it names, else the key
/// that holds the value.
fn found(text: &str, block: [&str; 2], why: &Unsafe) -> Option<lsp::Range> {
    let document = opentide_schema::node::load(text).ok()?;
    let path: Vec<String> = block
        .into_iter()
        .map(str::to_owned)
        .chain(why.at.iter().cloned())
        .collect();
    let value = path.iter().try_fold(document.root_node()?, |node, step| {
        match step.parse::<usize>() {
            Ok(index) => node.items()?.into_iter().nth(index),
            Err(_) => node.get(step),
        }
    });
    let lines: Vec<&str> = text.lines().collect();
    let marked = value.filter(|_| !why.find.is_empty()).and_then(|value| {
        let (start, end) = (value.start(), value.end());
        (start.line()..=end.line())
            .filter_map(|line| Some((line, *lines.get(line.checked_sub(1)?)?)))
            .flat_map(|(line, written)| {
                // Columns count characters, from 1.
                let byte = |column: usize| {
                    written
                        .char_indices()
                        .nth(column.saturating_sub(1))
                        .map_or(written.len(), |(at, _)| at)
                };
                let from = if line == start.line() {
                    byte(start.column())
                } else {
                    0
                };
                let to = if line == end.line() {
                    byte(end.column())
                } else {
                    written.len()
                };
                written
                    .get(from..to)
                    .into_iter()
                    .flat_map(|held| held.match_indices(why.find.as_str()))
                    .map(move |(at, _)| (line, written, from + at))
            })
            .nth(why.nth)
    });
    let units = |text: &str| u32::try_from(text.encode_utf16().count()).ok();
    let (line, start, end) = if let Some((line, written, at)) = marked {
        (
            line,
            units(written.get(..at)?)?,
            units(written.get(..at + why.find.len())?)?,
        )
    } else {
        let span = document.span(&path, true)?;
        let written = *lines.get(span.line.checked_sub(1)?)?;
        let column = |column: usize| {
            units(
                &written
                    .chars()
                    .take(column.saturating_sub(1))
                    .collect::<String>(),
            )
        };
        (span.line, column(span.column)?, column(span.end_column)?)
    };
    let line = u32::try_from(line.checked_sub(1)?).ok()?;
    Some(lsp::Range::new(
        lsp::Position::new(line, start),
        lsp::Position::new(line, end),
    ))
}

/// The text of `file` as the server reads it: an open buffer, else the disk.
fn text_of(session: &Session, root: Option<usize>, file: &Path) -> Option<String> {
    session
        .roots
        .get(root?)?
        .checks
        .try_borrow()
        .ok()?
        .read_text(file)
}

impl Session {
    /// What `validate` reports on the open `exclusions.toml` at `path`
    /// against the rules of its root, and the queries its entries break,
    /// placed in `text`.
    pub(crate) fn exclusion_file_findings(
        &self,
        root: Option<usize>,
        path: &str,
        text: &str,
    ) -> Vec<opentide_core::Diagnostic> {
        let found = in_workspace(self, root, path, |workspace, this| {
            let (findings, _) = workspace.exclusion_file_report();
            findings
                .into_iter()
                .filter(|finding| {
                    finding
                        .file_path
                        .as_deref()
                        .is_some_and(|file| workspace.fs().resolve(file) == this)
                })
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
        let issues = found
            .iter()
            .map(|finding| ConfigIssue {
                code: finding.code.clone(),
                field_path: finding.field_path.clone(),
                severity: if finding.is_error() {
                    opentide_core::Severity::Error
                } else {
                    opentide_core::Severity::Warning
                },
                message: finding.message.clone(),
            })
            .collect();
        let mut placed = place_configuration_issues(text, issues);
        for (diagnostic, finding) in placed.iter_mut().zip(&found) {
            diagnostic.object_uuid =
                (!finding.object_uuid.is_empty()).then(|| finding.object_uuid.clone());
        }
        placed
    }

    /// The text of the rule that refuses the entry `exclusion_adds_alerts` is
    /// on: `![...]`, a trigger's operator, an aggregation.
    pub(crate) fn refusing_form_related(
        &self,
        root: Option<usize>,
        path: &str,
        d: &opentide_core::Diagnostic,
    ) -> Vec<lsp::DiagnosticRelatedInformation> {
        self.refusing_form(root, path, d).into_iter().collect()
    }

    fn refusing_form(
        &self,
        root: Option<usize>,
        path: &str,
        d: &opentide_core::Diagnostic,
    ) -> Option<lsp::DiagnosticRelatedInformation> {
        let field = d.field_path.as_deref()?;
        let file = is_exclusions_file(path);
        // `exclusions.<i>.match.<platform>` in the file,
        // `configurations.<platform>.exclusions[.<i>.<key>]` in a rule.
        let platform = PlatformId::parse(if file { field.last() } else { field.get(1) }?)?;
        let uuid = d.object_uuid.as_deref()?;
        let name = d.message.strip_prefix("exclusion `")?.split('`').next()?;
        // A finding on the whole list is one of the file, on a rule.
        let shared = file || field.len() == 3;
        let (rule, why) = in_workspace(self, root, path, |workspace, _| {
            workspace.refusing_form(uuid, platform, name, shared)
        })??;
        let text = text_of(self, root, &rule)?;
        let range = found(&text, ["configurations", platform.as_str()], &why)?;
        Some(lsp::DiagnosticRelatedInformation {
            location: lsp::Location {
                uri: file_uri(&rule.display().to_string())?,
                range,
            },
            message: why.has,
        })
    }

    /// Where an `exclusion_query` on `path` comes from: for a rule's query
    /// that an entry of `exclusions.toml` breaks, the entry; for an entry, the
    /// query of the rule it breaks.
    pub(crate) fn exclusion_related(
        &self,
        root: Option<usize>,
        path: &str,
        d: &opentide_core::Diagnostic,
    ) -> Vec<lsp::DiagnosticRelatedInformation> {
        let Some(field) = d.field_path.as_deref() else {
            return Vec::new();
        };
        let related = if is_exclusions_file(path) {
            self.related_rule(root, path, d, field)
        } else {
            self.related_entry(root, path, d, field)
        };
        related.into_iter().collect()
    }

    fn related_rule(
        &self,
        root: Option<usize>,
        path: &str,
        d: &opentide_core::Diagnostic,
        field: &[String],
    ) -> Option<lsp::DiagnosticRelatedInformation> {
        let uuid = d.object_uuid.as_deref()?;
        let platform = PlatformId::parse(field.last()?)?;
        let (file, line) = in_workspace(self, root, path, |workspace, _| {
            let rule = workspace.index().rules().find(|rule| rule.uuid == uuid)?;
            let block = workspace.compiled_exclusions(&rule.path, platform, Instead::default())?;
            Some((rule.path.clone(), block.query_line?))
        })??;
        let line = u32::try_from(line).ok()?;
        Some(lsp::DiagnosticRelatedInformation {
            location: lsp::Location {
                uri: file_uri(&file.display().to_string())?,
                range: lsp::Range::new(lsp::Position::new(line, 0), lsp::Position::new(line, 0)),
            },
            message: format!("the {} query of rule {uuid}", platform.as_str()),
        })
    }

    fn related_entry(
        &self,
        root: Option<usize>,
        path: &str,
        d: &opentide_core::Diagnostic,
        field: &[String],
    ) -> Option<lsp::DiagnosticRelatedInformation> {
        // On the block's query only an entry of the file, or the entries
        // together, are reported.
        let [_, platform, key] = field else {
            return None;
        };
        if !matches!(key.as_str(), "query" | "queries" | "events") {
            return None;
        }
        let name = d.message.strip_prefix("exclusion `")?.split('`').next()?;
        let (file, index): (PathBuf, usize) = in_workspace(self, root, path, |workspace, _| {
            let exclusions = &workspace.configuration().resolved.exclusions;
            let entry = exclusions.entries.iter().find(|entry| entry.name == name)?;
            let (layer, index) = entry.place;
            Some((PathBuf::from(exclusions.files.get(layer)?), index))
        })??;
        let text = text_of(self, root, &file)?;
        let range = toml_range(
            &text,
            vec![
                "exclusions".to_owned(),
                index.to_string(),
                "match".to_owned(),
                platform.clone(),
            ],
        )?;
        Some(lsp::DiagnosticRelatedInformation {
            location: lsp::Location {
                uri: file_uri(&file.display().to_string())?,
                range,
            },
            message: format!("exclusion `{name}` of exclusions.toml"),
        })
    }

    /// The compiled blocks of the rule open at `uri`.
    fn compiled_blocks(&self, uri: &str) -> Vec<(PlatformId, CompiledBlock)> {
        let root = self.root_for(&uri_to_path(uri));
        in_workspace(self, root, &uri_to_path(uri), |workspace, path| {
            compiling()
                .filter_map(|platform| {
                    let block =
                        workspace.compiled_exclusions(path, platform, Instead::default())?;
                    Some((platform, block))
                })
                .collect()
        })
        .unwrap_or_default()
    }

    /// `3 exclusions · 2 variants` over the query of each block that takes
    /// some.
    pub(crate) fn rule_exclusion_lenses(&self, uri: &str) -> Vec<lsp::CodeLens> {
        self.compiled_blocks(uri)
            .into_iter()
            .filter_map(|(platform, block)| {
                let names: std::collections::BTreeSet<&str> = block
                    .variants
                    .iter()
                    .flat_map(|variant| &variant.entries)
                    .map(|(_, entry)| entry.name.as_str())
                    .collect();
                if names.is_empty() {
                    return None;
                }
                let line = u32::try_from(block.query_line?).ok()?;
                let plural = |n: usize| if n == 1 { "" } else { "s" };
                let (entries, variants) = (names.len(), block.variants.len());
                Some(lsp::CodeLens {
                    range: lsp::Range::new(
                        lsp::Position::new(line, 0),
                        lsp::Position::new(line, 0),
                    ),
                    command: Some(lsp::Command {
                        title: format!(
                            "{entries} exclusion{} · {variants} variant{}",
                            plural(entries),
                            plural(variants)
                        ),
                        command: SHOW_COMPILED.into(),
                        arguments: Some(vec![json!(uri), json!(platform.as_str())]),
                    }),
                    data: None,
                })
            })
            .collect()
    }

    /// What each entry of the open `exclusions.toml` at `uri` reaches.
    pub(crate) fn exclusion_file_lenses(&self, uri: &str) -> Vec<lsp::CodeLens> {
        let path = uri_to_path(uri);
        let Some(doc) = self.docs.get(uri).filter(|_| is_exclusions_file(&path)) else {
            return Vec::new();
        };
        let reach = in_workspace(self, doc.root, &path, |workspace, this| {
            let (_, reach) = workspace.exclusion_file_report();
            reach
                .into_iter()
                .filter(|reach| workspace.fs().resolve(&reach.file) == this)
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
        let plural = |n: usize| if n == 1 { "" } else { "s" };
        reach
            .into_iter()
            .filter_map(|reach| {
                let range = toml_range(
                    &doc.text,
                    vec![
                        "exclusions".to_owned(),
                        reach.index.to_string(),
                        "name".to_owned(),
                    ],
                )?;
                let title = if reach.rules == 0 {
                    "reaches no rule".to_owned()
                } else {
                    format!(
                        "reaches {} rule{}, {} tenant{}",
                        reach.rules,
                        plural(reach.rules),
                        reach.tenants,
                        plural(reach.tenants)
                    )
                };
                Some(lsp::CodeLens {
                    range,
                    command: Some(lsp::Command {
                        title,
                        command: String::new(),
                        arguments: None,
                    }),
                    data: None,
                })
            })
            .collect()
    }

    /// The `opentide/compiledExclusions` answer: no variant for a document
    /// that is no rule of a workspace, a platform that compiles no
    /// exclusions, or a block with no query.
    pub(crate) fn compiled_exclusions(&self, params: &custom::CompiledExclusionsParams) -> Value {
        let path = uri_to_path(&params.uri);
        let block = PlatformId::parse(&params.platform).and_then(|platform| {
            in_workspace(self, self.root_for(&path), &path, |workspace, path| {
                workspace.compiled_exclusions(path, platform, Instead::default())
            })
            .flatten()
        });
        let variants: Vec<Value> = block
            .into_iter()
            .flat_map(|block| block.variants)
            .filter(|variant| {
                params
                    .tenant
                    .as_ref()
                    .is_none_or(|tenant| variant.tenants.contains(tenant))
            })
            .map(|variant| {
                let exclusions: Vec<Value> = variant
                    .entries
                    .iter()
                    .map(|(source, entry)| {
                        json!({
                            "name": entry.name,
                            "source": source,
                            // An entry that does not apply is in no variant.
                            "status": "applied",
                            "expires": entry.expires,
                        })
                    })
                    .collect();
                json!({
                    "tenants": variant.tenants,
                    "exclusions": exclusions,
                    "compiled": variant.compiled,
                })
            })
            .collect();
        json!({ "variants": variants })
    }

    /// `query` with the exclusions of the rule at `uri` for `tenant`: those of
    /// its first KQL block whose platform compiles them (the registry's order);
    /// `None` without such a rule.
    pub(crate) fn compiled_with_exclusions(
        &self,
        uri: &str,
        query: &str,
        tenant: &str,
    ) -> Option<String> {
        if uri.is_empty() {
            return None;
        }
        let path = uri_to_path(uri);
        let instead = Instead {
            query: (!query.is_empty()).then_some(query),
            tenant: Some(tenant),
        };
        let block = PlatformId::ALL
            .into_iter()
            .filter(|id| {
                opentide_workspace::exclusions::compiles(*id)
                    && opentide_schema::objects::platform::exclusion::is_kql(id.as_str())
            })
            .find_map(|id| {
                in_workspace(self, self.root_for(&path), &path, |workspace, path| {
                    workspace.compiled_exclusions(path, id, instead)
                })?
            })?;
        block.variants.into_iter().next().map(|v| v.compiled)
    }
}
