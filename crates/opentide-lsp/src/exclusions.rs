//! A rule's exclusions in the editor (exclusions 1.0, "The language server").
//!
//! The findings on a rule are `validate`'s, which compiles each query the
//! rule is deployed as with deploy's compiler
//! ([`opentide_workspace::exclusions`]); this module adds what only an editor
//! shows: the findings of an open `exclusions.toml` against the rules, the
//! links between a failing query and its entry, the code lenses, the
//! `opentide/compiledExclusions` request, and help before the error: which
//! entries a rule takes, on a hover of its `exclusions` and in the completion
//! of an entry's `field`, and the fields a condition can be on there.
//!
//! Verus: out of scope (rule 3): maps the workspace's answers to protocol values

use std::path::{Path, PathBuf};

use lsp_types as lsp;
use opentide_analysis::tide::{YamlCursor, yaml_cursor};
use opentide_analysis::{ConfigIssue, place_configuration_issues};
use opentide_core::json::Json;
use opentide_schema::platforms::PlatformId;
use opentide_workspace::Workspace;
use opentide_workspace::exclusions::{Lands, Reach, Takes, Unsafe, lands, offered_fields, takes};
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

/// The platform of the rule block whose `exclusions` hold `cursor`, and the
/// keys below `exclusions` that lead to it.
fn in_exclusions(cursor: &YamlCursor) -> Option<(PlatformId, &[String])> {
    match cursor.path.as_slice() {
        [configurations, platform, exclusions, rest @ ..]
            if configurations == "configurations" && exclusions == "exclusions" =>
        {
            Some((PlatformId::parse(platform)?, rest))
        }
        _ => None,
    }
}

/// The `platform` block of the rule `text`; `None` when the text does not load
/// or has no such block.
fn block_of(text: &str, platform: PlatformId) -> Option<Json> {
    let document = opentide_schema::node::load(text).ok()?;
    let block = document
        .root_node()?
        .get("configurations")?
        .get(platform.as_str())?;
    Some(Json::from_node(block))
}

/// The names of `keys` as Markdown.
fn listed(keys: &[String]) -> String {
    format!("`{}`", keys.join("`, `"))
}

/// What the hover of a block's `exclusions` key adds to the field's
/// documentation: which entries the rule takes ([`takes`], as `opentide
/// exclusions explain` says it), why not the others, and where the filter
/// lands. `None` anywhere else.
pub(crate) fn reach_hover(text: &str, offset: usize) -> Option<String> {
    let (text, offset) = opentide_core::strip_bom_at(text, offset);
    let cursor = yaml_cursor(text, offset);
    let (platform, []) = in_exclusions(&cursor)? else {
        return None;
    };
    if !cursor.on_key {
        return None;
    }
    let block = block_of(text, platform)?;
    let block = Some(&block);
    let mut said = match takes(platform, block) {
        Takes::Every => "**This rule takes every exclusion.**".to_owned(),
        Takes::Keys(keys) => {
            let what = if platform == PlatformId::GoogleSecops {
                "on the event variables"
            } else {
                "whose conditions are all on"
            };
            let why = Reach::of(platform, block).limit().unwrap_or_default();
            format!(
                "**This rule takes only an exclusion {what} {}**: {why}.",
                listed(&keys)
            )
        }
        // No filter is compiled, so there is nowhere for one to land.
        Takes::None(why) => return Some(format!("**This rule takes no exclusion**: {why}.")),
    };
    said.push_str(match lands(platform, block) {
        Some(Lands::Rows) => "\n\nThe filter lands on rows: those the query returns.",
        Some(Lands::Events) => {
            "\n\nThe filter lands on events, before the rule groups or orders them."
        }
        None => "",
    });
    Some(said)
}

/// Where the value of the `field` key being typed at the end of `before`
/// starts, in bytes; `None` when none is. The key may be in a block or a flow
/// mapping, and the value quoted.
fn field_value_start(before: &str) -> Option<usize> {
    let line_start = before.rfind('\n').map_or(0, |at| at + 1);
    let line = before.get(line_start..)?;
    let key = line.rfind("field:")?;
    let lead = line.get(..key)?;
    let opens = lead.trim_end().is_empty()
        || lead.trim_start() == "- "
        || lead.trim_end().ends_with(['{', ',', '[']);
    let after = line.get(key + "field:".len()..)?;
    let value = after.trim_start_matches([' ', '\t']);
    // A blank has to part the key from its value.
    if !opens || value.len() == after.len() {
        return None;
    }
    let value = value.strip_prefix(['"', '\'']).unwrap_or(value);
    (!value.contains([',', '}', ']', '"', '\'', '#', ' '])).then(|| before.len() - value.len())
}

/// The fields a rule offers an entry's `field`, when it does not take every
/// entry or the fields where the filter lands are known.
pub(crate) struct FieldChoices {
    /// Where the value they replace starts.
    pub(crate) start: usize,
    /// Each one's label and the text it inserts.
    pub(crate) fields: Vec<(String, String)>,
    /// What each one is.
    pub(crate) detail: &'static str,
}

/// The completion of `configurations.<platform>.exclusions[].match[].field`
/// at byte `offset`: on a rule that takes an entry only on its keys, or none
/// ([`takes`]), and on one that takes every entry, the fields `known` says
/// the block's filter can be on. `None` elsewhere, and where those are not
/// known: the completion of the document is then offered as it is.
pub(crate) fn field_choices(
    text: &str,
    offset: usize,
    known: impl FnOnce(PlatformId, &Json) -> Option<Vec<String>>,
) -> Option<FieldChoices> {
    let before = text.get(..offset)?;
    let start = field_value_start(before)?;
    let (stripped, at) = opentide_core::strip_bom_at(text, offset);
    let cursor = yaml_cursor(stripped, at);
    let (platform, rest) = in_exclusions(&cursor)?;
    // In a flow mapping the cursor stands on `match`, whose value holds it.
    let rest: Vec<&str> = rest.iter().map(String::as_str).collect();
    if !matches!(rest.as_slice(), ["match"] | ["match", "field"]) {
        return None;
    }
    // What is being typed can keep the document from loading (`@`): without
    // it, the rest of the line kept, the block reads the same.
    let block = block_of(stripped, platform).or_else(|| {
        let after = text.get(offset..)?;
        let rest = after
            .find('\n')
            .map_or("", |end| after.get(end..).unwrap_or(""));
        let cut = format!("{}{rest}", text.get(..start)?.trim_end_matches(['"', '\'']));
        block_of(opentide_core::strip_bom(&cut), platform)
    })?;
    let secops = platform == PlatformId::GoogleSecops;
    let keys = match takes(platform, Some(&block)) {
        Takes::Every => {
            let detail = match lands(platform, Some(&block))? {
                Lands::Rows => "a column of the query's result",
                Lands::Events => "an ECS field",
            };
            let fields = known(platform, &block)?.into_iter();
            return Some(FieldChoices {
                start,
                fields: fields.map(|name| (name.clone(), name)).collect(),
                detail,
            });
        }
        Takes::Keys(keys) => keys,
        Takes::None(_) => Vec::new(),
    };
    Some(FieldChoices {
        start,
        fields: keys
            .into_iter()
            .map(|key| {
                // A field of a YARA-L event follows its variable.
                let inserted = if secops {
                    format!("{key}.")
                } else {
                    key.clone()
                };
                (key, inserted)
            })
            .collect(),
        detail: if secops {
            "an event variable this rule takes an exclusion on"
        } else {
            "a key of this rule"
        },
    })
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
    /// [`field_choices`] at `offset` of the rule `text` open at `uri`, with
    /// the datasets its workspace declares.
    pub(crate) fn exclusion_field_choices(
        &self,
        uri: &str,
        text: &str,
        offset: usize,
    ) -> Option<FieldChoices> {
        field_choices(text, offset, |platform, block| {
            let path = uri_to_path(uri);
            in_workspace(self, self.root_for(&path), &path, |workspace, _| {
                workspace.offered_exclusion_fields(platform, block)
            })
            // Outside a workspace, the datasets in use.
            .unwrap_or_else(|| offered_fields(platform, block))
        })
    }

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

    /// Where what only a compiled query shows on `path` comes from: for a rule's query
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
        let [_, platform, key, ..] = field else {
            return None;
        };
        if key == "exclusions" {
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

#[cfg(test)]
mod tests {
    use super::*;

    /// A rule whose `platform` block is `block` and one entry, its `field`
    /// written as `field`.
    fn rule(platform: &str, block: &str, field: &str) -> String {
        format!(
            "name: A\nmetadata:\n  schema: rule::1.0\nconfigurations:\n  {platform}:\n{block}    \
             exclusions:\n      - name: a\n        match:\n          - field: {field}\n            \
             is: x\n"
        )
    }

    /// The labels and inserted texts offered after `typed`, on the `field` of
    /// the rule's entry.
    fn offered(platform: &str, block: &str, typed: &str) -> Option<Vec<(String, String)>> {
        let text = rule(platform, block, typed);
        let marker = format!("- field: {typed}");
        let offset = text.find(&marker).unwrap_or_default() + marker.len();
        let found = field_choices(&text, offset, offered_fields)?;
        assert_eq!(
            text.get(found.start..offset),
            Some(typed.trim_start_matches('"'))
        );
        Some(found.fields)
    }

    fn same(names: &[&str]) -> Vec<(String, String)> {
        names
            .iter()
            .map(|name| ((*name).to_owned(), (*name).to_owned()))
            .collect()
    }

    const NEW_TERMS: &str =
        "    type: new_terms\n    new_terms:\n      fields: [user.name, host.ip]\n";
    const SEQUENCE: &str = "    type: eql\n    query: |\n      \
                            sequence by user.name with maxspan=1h\n        \
                            [any where true]\n        ![any where true]\n";
    const SECOPS: &str = "    events: |\n      $on.metadata.event_type = \"A\"\n      \
                          $off.metadata.event_type = \"B\"\n    condition: $off and !$on\n";

    #[test]
    fn field_completion_is_narrowed_to_the_keys_of_the_rule() {
        // `host.ip` is a list in ECS, so no entry is taken on it.
        for typed in ["", "us", "user.", "\"us", "@"] {
            assert_eq!(
                offered("elastic", NEW_TERMS, typed),
                Some(same(&["user.name"])),
                "{typed:?}"
            );
        }
        assert_eq!(offered("elastic", SEQUENCE, ""), Some(same(&["user.name"])));
        assert_eq!(
            offered("google_secops", SECOPS, "$o"),
            Some(vec![("$off".to_owned(), "$off.".to_owned())])
        );
        // No entry is taken: no field is offered.
        assert_eq!(
            offered("sentinel", "    trigger:\n      operator: LessThan\n", ""),
            Some(Vec::new())
        );
        // Every entry is, and the fields are not known: the document's own
        // completion stands.
        assert_eq!(offered("sentinel", "    query: A\n", ""), None);
        assert_eq!(offered("elastic", "    type: query\n", ""), None);
    }

    #[test]
    fn field_completion_reads_a_flow_mapping_and_no_other_key() {
        let flow = format!(
            "configurations:\n  elastic:\n{NEW_TERMS}    exclusions:\n      - name: a\n        \
             match: [{{field: us, is: x}}]\n"
        );
        let at = flow.find("us, is").unwrap_or_default() + 2;
        let found = field_choices(&flow, at, offered_fields);
        assert_eq!(found.map(|found| found.fields), Some(same(&["user.name"])));
        let text = rule("elastic", NEW_TERMS, "user.name");
        for at in ["name: a", "is: x", "type: new_terms"] {
            let offset = text.find(at).unwrap_or_default() + at.len();
            assert!(
                field_choices(&text, offset, offered_fields).is_none(),
                "{at}"
            );
        }
    }

    /// The names offered on a `platform` rule whose query is `query`.
    fn columns(platform: &str, kind: &str, query: &str) -> Option<Vec<String>> {
        let block = format!("{kind}    query: |\n      {query}\n");
        let found = offered(platform, &block, "")?;
        Some(found.into_iter().map(|(label, _)| label).collect())
    }

    fn named(names: &[&str]) -> Option<Vec<String>> {
        Some(names.iter().map(|name| (*name).to_owned()).collect())
    }

    #[test]
    fn field_completion_offers_the_columns_of_the_result() {
        for (platform, query, names) in [
            (
                "sentinel",
                "SigninLogs | project UserPrincipalName, IPAddress",
                &["UserPrincipalName", "IPAddress"][..],
            ),
            (
                "sentinel",
                "SigninLogs | summarize Failed = count() by UserPrincipalName",
                &["UserPrincipalName", "Failed"],
            ),
            (
                "microsoft_defender",
                "DeviceEvents | project Timestamp, DeviceId",
                &["Timestamp", "DeviceId"],
            ),
        ] {
            assert_eq!(columns(platform, "", query), named(names), "{query}");
        }
        // A table with no `project`: its documented columns, each once.
        let all = columns("sentinel", "", "SigninLogs | extend Mine = 1").unwrap_or_default();
        for name in ["UserPrincipalName", "IPAddress", "Mine"] {
            assert_eq!(all.iter().filter(|held| *held == name).count(), 1, "{name}");
        }
        // An ES|QL rule, where the query says its columns.
        let esql = "    type: esql\n";
        assert_eq!(
            columns("elastic", esql, "FROM logs-* | KEEP user.name, host.name"),
            named(&["user.name", "host.name"])
        );
        // A column no entry can name (`count(*)`) is not offered.
        assert_eq!(
            columns("elastic", esql, "FROM logs-* | STATS count(*) BY user.name"),
            named(&["user.name"])
        );
    }

    #[test]
    fn field_completion_offers_no_column_it_does_not_know() {
        for (platform, kind, query) in [
            ("sentinel", "", "Custom_CL | project A, B"),
            (
                "sentinel",
                "",
                "SigninLogs | evaluate bag_unpack(DeviceDetail)",
            ),
            ("sentinel", "", "union SigninLogs, Custom_CL"),
            ("sentinel", "", "SigninLogs |"),
            ("elastic", "    type: esql\n", "FROM logs-*"),
            ("splunk", "", "index=a | table user"),
        ] {
            assert_eq!(columns(platform, kind, query), None, "{query}");
        }
    }

    #[test]
    fn field_completion_offers_ecs_fields_to_filters_on_ecs_indices() {
        let block = |index: &str| format!("    type: query\n    index: [{index}]\n");
        let found = offered("elastic", &block("logs-*"), "user.").unwrap_or_default();
        assert!(found.iter().any(|(label, _)| label == "user.name"));
        assert_eq!(offered("elastic", &block("my-index"), ""), None);
    }

    /// The hover on the `exclusions` key of a rule with `block`.
    fn hovered(platform: &str, block: &str) -> Option<String> {
        let text = rule(platform, block, "a");
        reach_hover(&text, text.find("exclusions:").unwrap_or_default() + 1)
    }

    #[test]
    fn the_hover_of_exclusions_says_what_the_rule_takes() {
        assert_eq!(
            hovered("sentinel", "    query: A\n").as_deref(),
            Some(
                "**This rule takes every exclusion.**\n\nThe filter lands on rows: those the \
                 query returns."
            )
        );
        assert_eq!(
            hovered("elastic", NEW_TERMS).as_deref(),
            Some(
                "**This rule takes only an exclusion whose conditions are all on `user.name`**: \
                 the rule has `type: new_terms`. The history loses the excluded events too, so a \
                 value seen only in them looks new.\n\nThe filter lands on events, before the \
                 rule groups or orders them."
            )
        );
        assert_eq!(
            hovered("google_secops", SECOPS).as_deref(),
            Some(
                "**This rule takes only an exclusion on the event variables `$off`**: the rule's \
                 condition has `!$on`. An excluded event no longer counts as having happened, so \
                 the rule can alert because it is gone.\n\nThe filter lands on events, before \
                 the rule groups or orders them."
            )
        );
        assert_eq!(
            hovered("sentinel", "    trigger:\n      operator: LessThan\n").as_deref(),
            Some(
                "**This rule takes no exclusion**: the rule has `trigger.operator: LessThan`, \
                 which fewer results can satisfy. Fewer results is what the rule alerts on."
            )
        );
        assert_eq!(
            hovered("elastic", "    type: machine_learning\n").as_deref(),
            Some(
                "**This rule takes no exclusion**: a machine_learning rule of elastic cannot take \
                 exclusions."
            )
        );
        // Only the key: not a key below it, nor another of the block.
        let text = rule("sentinel", "    query: A\n", "a");
        for at in ["query:", "name: a", "field:"] {
            assert!(reach_hover(&text, text.find(at).unwrap_or_default() + 1).is_none());
        }
    }
}
