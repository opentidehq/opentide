//! `sharing.toml`, merged block by block.
//!
//! [`super::merge::merge_layers`] replaces every list, so a later layer restating only a
//! block's `name` and `enabled` would drop its `url`: each integration array
//! is merged by block `name` instead, key by key, later layers winning. Each
//! merged block is then checked with [`MispIntegration`] and what the model
//! cannot say (a status `deployment.toml` does not declare, a literal API
//! key). Messages never hold a secret.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use regex::Regex;

use super::Severity;
use super::codes;
use super::merge::Plan;
use super::models::{MispIntegration, ObjectFamily, Redacted, is_table_array};
use super::repr;
use crate::from_node::{Context, FromNode};
use crate::tree::{Builder, Node, NodeRef, Scalar, Value};

/// The one sharing integration of sharing 1.0.
pub const INTEGRATION_MISP: &str = "misp";
/// What replaces a literal API key in messages.
pub const REDACTION_MARKER: &str = "[REDACTED]";

/// One sharing finding (`SharingIssue`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SharingIssue {
    /// The code.
    pub code: &'static str,
    /// The message.
    pub message: String,
    /// `error` or `warning`.
    pub severity: Severity,
    /// The block's name, when it has one.
    pub block: Option<String>,
    /// The integration (`misp`), when the finding is about a block.
    pub integration: Option<String>,
    /// The key the finding is about.
    pub field_name: Option<String>,
    /// `(layer, index)`: the layer's position in the merge, and the block's
    /// in that layer's array (`None` for a top-level key). For a merged
    /// block, the layer that set `field_name`.
    pub location: Option<(usize, Option<usize>)>,
    /// Every `(layer, index)` the block appears at, in merge order.
    pub occurrences: Vec<(usize, usize)>,
}

impl SharingIssue {
    fn error(code: &'static str, message: String) -> Self {
        Self {
            code,
            message,
            severity: Severity::Error,
            block: None,
            integration: None,
            field_name: None,
            location: None,
            occurrences: Vec::new(),
        }
    }
}

/// A block and where it was written.
struct Located<'n> {
    layer: usize,
    index: usize,
    table: Node<'n>,
}

impl Located<'_> {
    fn name(&self) -> Option<&str> {
        self.table.get("name").and_then(|name| name.as_str())
    }
}

/// A block merged across layers, with where each key was set.
struct Merged<'n> {
    raw: Vec<(String, Node<'n>)>,
    provenance: BTreeMap<String, (usize, usize)>,
    occurrences: Vec<(usize, usize)>,
}

impl<'n> Merged<'n> {
    fn location(&self, field: &str) -> (usize, Option<usize>) {
        let (layer, index) = self
            .provenance
            .get(field)
            .copied()
            .or_else(|| self.occurrences.last().copied())
            .unwrap_or_default();
        (layer, Some(index))
    }

    fn get(&self, key: &str) -> Option<Node<'n>> {
        self.raw
            .iter()
            .find(|(name, _)| name == key)
            .map(|(_, value)| *value)
    }

    /// The block as one mapping: each key at its value's start, each value
    /// the layer's own node.
    fn to_tree(&self) -> NodeRef {
        let mut builder = Builder::new();
        builder.at(crate::node::Mark::default()).map();
        for (key, value) in &self.raw {
            builder
                .scalar_between(Scalar::Str(key), value.start(), value.start(), None)
                .graft(*value);
        }
        builder.at(crate::node::Mark::default()).end();
        // Keys and values alternate in one mapping, so the builder makes a tree.
        builder
            .finish()
            .unwrap_or_else(|_| NodeRef::null_at(crate::node::Mark::default()))
    }
}

/// One merged `[[misp]]` destination (`MispBlock`), as the files say it:
/// the API key is the value written (`${NAME}`, or a literal), which the
/// host resolves from its environment.
#[derive(Clone, PartialEq, Eq)]
pub struct MispBlock {
    /// The block's name.
    pub name: String,
    /// The instance's URL, without a trailing `/`.
    pub url: String,
    /// The highest TLP shared.
    pub max_tlp: String,
    /// `api_key` as written; `None` when unset or empty.
    pub api_key: Option<String>,
    /// `enabled`.
    pub enabled: bool,
    /// `object_types`.
    pub object_types: Vec<String>,
    /// `rule_statuses`.
    pub rule_statuses: Vec<String>,
    /// `organisation_uuid`.
    pub organisation_uuid: Option<String>,
    /// `publish`.
    pub publish: bool,
    /// `verify_ssl`.
    pub verify_ssl: bool,
}

impl std::fmt::Debug for MispBlock {
    /// Every field, the API key as [`REDACTION_MARKER`] (#1933).
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Self {
            name,
            url,
            max_tlp,
            api_key,
            enabled,
            object_types,
            rule_statuses,
            organisation_uuid,
            publish,
            verify_ssl,
        } = self;
        f.debug_struct("MispBlock")
            .field("name", name)
            .field("url", url)
            .field("max_tlp", max_tlp)
            .field("api_key", &api_key.as_ref().map(|_| Redacted))
            .field("enabled", enabled)
            .field("object_types", object_types)
            .field("rule_statuses", rule_statuses)
            .field("organisation_uuid", organisation_uuid)
            .field("publish", publish)
            .field("verify_ssl", verify_ssl)
            .finish()
    }
}

/// The merged blocks and the findings (`SharingConfig`); `blocks` is empty
/// when a finding is an error.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Sharing {
    /// The destinations, in the order their names first appear.
    pub blocks: Vec<MispBlock>,
    /// The findings.
    pub issues: Vec<SharingIssue>,
}

/// Merges `layers` (parsed `sharing.toml` documents, in order) and checks
/// each merged block. `status_names` are the merged `deployment.toml`
/// statuses; `tlp_names` the `tlp` vocabulary's names.
pub fn merge_sharing_documents(
    layers: &[Node<'_>],
    status_names: &[String],
    tlp_names: &[String],
) -> Vec<SharingIssue> {
    merge_sharing(layers, status_names, tlp_names).issues
}

/// [`merge_sharing_documents`] with the blocks it merged
/// (`merge_sharing_documents`' `SharingConfig`).
pub fn merge_sharing(
    layers: &[Node<'_>],
    status_names: &[String],
    tlp_names: &[String],
) -> Sharing {
    let mut issues = Vec::new();
    let mut known: Vec<Located<'_>> = Vec::new();
    for (layer_index, layer) in layers.iter().enumerate() {
        let Value::Map(entries) = layer.value() else {
            continue;
        };
        let mut arrays: Vec<(String, Vec<Located<'_>>)> = Vec::new();
        for entry in entries {
            let key = entry.key.to_string();
            if !is_table_array(entry.value) {
                issues.push(SharingIssue {
                    field_name: Some(key.clone()),
                    location: Some((layer_index, None)),
                    ..SharingIssue::error(
                        codes::UNKNOWN_KEY,
                        format!(
                            "Unknown key {}. The only sharing integration is \
                             [[{INTEGRATION_MISP}]].",
                            repr::quote(&key)
                        ),
                    )
                });
                continue;
            }
            let Value::Seq(items) = entry.value.value() else {
                continue;
            };
            let located = items
                .iter()
                .enumerate()
                .map(|(index, table)| Located {
                    layer: layer_index,
                    index,
                    table,
                })
                .collect();
            if key != INTEGRATION_MISP {
                issues.push(SharingIssue {
                    severity: Severity::Warning,
                    integration: Some(key.clone()),
                    field_name: Some(key.clone()),
                    location: Some((layer_index, None)),
                    ..SharingIssue::error(
                        codes::UNKNOWN_CONNECTOR,
                        format!(
                            "Unknown sharing integration {} was skipped.",
                            repr::quote(&key)
                        ),
                    )
                });
            }
            match arrays.iter_mut().find(|(name, _)| *name == key) {
                Some((_, existing)) => *existing = located,
                None => arrays.push((key, located)),
            }
        }
        let duplicated = reject_duplicate_names(&arrays, &mut issues);
        for (integration, items) in arrays {
            if integration == INTEGRATION_MISP {
                known.extend(items.into_iter().filter(|item| {
                    item.name()
                        .is_none_or(|name| !duplicated.contains(&name.to_owned()))
                }));
            }
        }
    }
    let mut blocks = Vec::new();
    for merged in merge_named(&known, INTEGRATION_MISP, &mut issues) {
        let (block, found) = misp_block(&merged, status_names, tlp_names);
        let failed = found.iter().any(|issue| issue.severity == Severity::Error);
        issues.extend(found);
        if let Some(block) = block
            && !failed
        {
            blocks.push(block);
        }
    }
    if issues.iter().any(|issue| issue.severity == Severity::Error) {
        blocks.clear();
    }
    Sharing { blocks, issues }
}

fn reject_duplicate_names(
    arrays: &[(String, Vec<Located<'_>>)],
    issues: &mut Vec<SharingIssue>,
) -> Vec<String> {
    let mut owners: Vec<(String, Vec<(&str, &Located<'_>)>)> = Vec::new();
    for (integration, items) in arrays {
        for item in items {
            if let Some(name) = item.name() {
                match owners.iter_mut().find(|(owner, _)| owner == name) {
                    Some((_, users)) => users.push((integration, item)),
                    None => owners.push((name.to_owned(), vec![(integration, item)])),
                }
            }
        }
    }
    let mut duplicated = Vec::new();
    for (name, users) in owners {
        if users.len() < 2 {
            continue;
        }
        let place = users
            .iter()
            .map(|(integration, item)| format!("[[{integration}]] #{}", item.index + 1))
            .collect::<Vec<_>>()
            .join(", ");
        let occurrences: Vec<(usize, usize)> = users
            .iter()
            .map(|(_, item)| (item.layer, item.index))
            .collect();
        for (integration, item) in &users {
            issues.push(SharingIssue {
                block: Some(name.clone()),
                integration: Some((*integration).to_owned()),
                field_name: Some("name".to_owned()),
                location: Some((item.layer, Some(item.index))),
                occurrences: occurrences.clone(),
                ..SharingIssue::error(
                    codes::DUPLICATE_NAME,
                    format!(
                        "Name {} is used by more than one block in one layer: {place}.",
                        repr::quote(&name)
                    ),
                )
            });
        }
        duplicated.push(name);
    }
    duplicated
}

/// The `[[integration]]` blocks merged by `name`, layer over layer: the
/// blocks in the order their names first appear, each block's keys in the
/// order they first appear, a later layer's value of a key replacing the
/// earlier one in its place. Both are the proved plan of a keyed merge
/// (`merge::Plan`: `group_keys` and `chain_groups`), which
/// `merge::fold::lemma_plan_is_the_fold` proves is the documented pairwise
/// merge; with a value replacing the one before it, a key's merged value is
/// its last (`lemma_replace_is_the_last`).
fn merge_named<'n>(
    items: &[Located<'n>],
    integration: &str,
    issues: &mut Vec<SharingIssue>,
) -> Vec<Merged<'n>> {
    let names: Vec<Option<&str>> = items.iter().map(Located::name).collect();
    for (item, name) in items.iter().zip(&names) {
        if name.is_none() {
            issues.push(SharingIssue {
                integration: Some(integration.to_owned()),
                field_name: Some("name".to_owned()),
                location: Some((item.layer, Some(item.index))),
                ..SharingIssue::error(
                    codes::MISSING_FIELD,
                    format!("A [[{integration}]] block is missing name."),
                )
            });
        }
    }
    let bytes: Vec<Option<&[u8]>> = names.iter().map(|name| name.map(str::as_bytes)).collect();
    let blocks = Plan::new(&bytes, 0);
    let mut merged = Vec::with_capacity(blocks.count);
    for block in 0..blocks.count {
        let mut current = Merged {
            raw: Vec::new(),
            provenance: BTreeMap::new(),
            occurrences: Vec::new(),
        };
        // The block's entries, layer by layer: each key with its value and
        // the block it was set in.
        let mut entries: Vec<(String, Node<'n>, (usize, usize))> = Vec::new();
        for at in blocks.members(block) {
            let Some(item) = items.get(at) else {
                continue;
            };
            current.occurrences.push((item.layer, item.index));
            if let Value::Map(table) = item.table.value() {
                entries.extend(
                    table.into_iter().map(|entry| {
                        (entry.key.to_string(), entry.value, (item.layer, item.index))
                    }),
                );
            }
        }
        let keys: Vec<Option<&[u8]>> = entries
            .iter()
            .map(|(key, ..)| Some(key.as_bytes()))
            .collect();
        let fields = Plan::new(&keys, 0);
        for field in 0..fields.count {
            let (Some(first), Some(last)) = (
                fields.lead.get(field).and_then(|&at| entries.get(at)),
                fields.members(field).last().and_then(|at| entries.get(at)),
            ) else {
                continue;
            };
            current.raw.push((first.0.clone(), last.1));
            current.provenance.insert(first.0.clone(), last.2);
        }
        merged.push(current);
    }
    merged
}

/// The code of an invalid value, by its key (the spec checker's codes).
fn spec_code(field: &str) -> &'static str {
    match field {
        "name" => codes::NAME_INVALID,
        "url" => codes::URL_INVALID,
        "max_tlp" => codes::MAX_TLP_UNKNOWN,
        "organisation_uuid" => codes::ORGANISATION_UUID_INVALID,
        "object_types" => codes::OBJECT_TYPE_UNKNOWN,
        "rule_statuses" => codes::RULE_STATUS_UNKNOWN,
        _ => codes::INVALID_VALUE,
    }
}

fn api_key_pattern() -> &'static Regex {
    static REGEX: OnceLock<Regex> = OnceLock::new();
    super::types::compiled(&REGEX, r"^\$\{([A-Z][A-Z0-9_]*)\}$")
}

/// One finding: `(code, key, list entry)`.
type Found = (&'static str, String, Option<String>);

fn misp_block(
    merged: &Merged<'_>,
    status_names: &[String],
    tlp_names: &[String],
) -> (Option<MispBlock>, Vec<SharingIssue>) {
    let block = merged
        .get("name")
        .and_then(|name| name.as_str())
        .map(str::to_owned);
    let mut found: Vec<Found> = Vec::new();
    let tree = merged.to_tree();
    let node = tree.node();
    let mut cx = Context::new();
    let model = MispIntegration::from_node(node, &mut cx);
    let errors = cx.into_errors();
    let model = if errors.is_empty() { model } else { None };
    if let Some(model) = &model {
        if !tlp_names.iter().any(|name| name == model.max_tlp.name()) {
            found.push((codes::MAX_TLP_UNKNOWN, "max_tlp".to_owned(), None));
        }
    } else {
        found.extend(model_findings(&errors, merged));
    }
    if let Some(Value::Seq(statuses)) = merged.get("rule_statuses").map(Node::value) {
        for status in statuses {
            if let Value::Str(text) = status.value()
                && !text.is_empty()
                && !status_names.iter().any(|known| known == text)
            {
                found.push((
                    codes::RULE_STATUS_UNKNOWN,
                    "rule_statuses".to_owned(),
                    Some(repr::quote(text)),
                ));
            }
        }
    }
    if let Some(Value::Str(key)) = merged.get("api_key").map(Node::value)
        && !key.is_empty()
        && !api_key_pattern().is_match(key)
    {
        found.push((codes::API_KEY_LITERAL, "api_key".to_owned(), None));
    }
    let issues = found
        .into_iter()
        .map(|(code, field, entry)| issue(code, &field, block.as_deref(), merged, entry))
        .collect();
    let block = model.map(|model| MispBlock {
        name: model.name.as_str().to_owned(),
        url: model.url.as_str().trim_end_matches('/').to_owned(),
        max_tlp: model.max_tlp.name().to_owned(),
        api_key: Some(model.api_key.0.clone()).filter(|key| !key.is_empty()),
        enabled: model.enabled,
        object_types: model
            .object_types
            .iter()
            .map(|family| {
                match family {
                    ObjectFamily::Threat => "threat",
                    ObjectFamily::Objective => "objective",
                    ObjectFamily::Rule => "rule",
                    ObjectFamily::Falco => "falco",
                }
                .to_owned()
            })
            .collect(),
        rule_statuses: model
            .rule_statuses
            .iter()
            .map(|status| status.0.clone())
            .collect(),
        organisation_uuid: model
            .organisation_uuid
            .as_ref()
            .map(|uuid| uuid.as_str().to_owned()),
        publish: model.publish,
        verify_ssl: model.verify_ssl,
    });
    (block, issues)
}

/// `(code, key, entry)` per `MispIntegration` error. Inputs are never echoed,
/// except list entries.
fn model_findings(errors: &[crate::SchemaError], merged: &Merged<'_>) -> Vec<Found> {
    let mut found = Vec::new();
    for error in errors {
        let Some(crate::PathSegment::Key(field)) = error.path.first() else {
            continue;
        };
        let kind = error.kind;
        let empty = merged
            .get(field)
            .is_some_and(|value| value.as_str() == Some(""));
        let code = if kind == crate::ErrorKind::UnknownKey {
            codes::UNKNOWN_KEY
        } else if kind == crate::ErrorKind::Missing || (empty && field != "name") {
            codes::MISSING_FIELD
        } else {
            spec_code(field)
        };
        let mut entry = None;
        if (code == codes::OBJECT_TYPE_UNKNOWN || code == codes::RULE_STATUS_UNKNOWN)
            && let (Some(crate::PathSegment::Index(index)), Some(Value::Seq(items))) =
                (error.path.get(1), merged.get(field).map(Node::value))
            && let Some(item) = items.get(*index)
        {
            entry = Some(repr::node(item));
        }
        found.push((code, field.clone(), entry));
    }
    found
}

fn issue(
    code: &'static str,
    field: &str,
    block: Option<&str>,
    merged: &Merged<'_>,
    entry: Option<String>,
) -> SharingIssue {
    let place = block.map_or_else(
        || format!("[[{INTEGRATION_MISP}]] block without a name"),
        |name| format!("[[{INTEGRATION_MISP}]] block {}", repr::quote(name)),
    );
    let entry = entry.unwrap_or_default();
    let message = match code {
        codes::MISSING_FIELD => format!("{place} is missing {field}."),
        codes::UNKNOWN_KEY => format!("Unknown key {field:?} in {place}."),
        codes::NAME_INVALID => "Block name must be 1–64 characters of lowercase letters, \
                                digits, hyphen, and underscore."
            .to_owned(),
        codes::URL_INVALID => format!("{place} url must be an http(s) URL."),
        codes::MAX_TLP_UNKNOWN => format!("{place} max_tlp is not a tlp vocabulary name."),
        codes::ORGANISATION_UUID_INVALID => {
            format!("{place} organisation_uuid must be a 36-character hex UUID (8-4-4-4-12).")
        }
        codes::OBJECT_TYPE_UNKNOWN => format!("{place} object_types entry {entry} is unknown."),
        codes::RULE_STATUS_UNKNOWN => format!("{place} rule_statuses entry {entry} is unknown."),
        codes::API_KEY_LITERAL => format!(
            "{place} api_key is a literal. Use ${{ENV_VAR}}. The value was replaced with \
             {REDACTION_MARKER}."
        ),
        _ => format!("{place} {field} has an invalid value."),
    };
    let (layer, index) = merged.location(field);
    SharingIssue {
        code,
        message,
        severity: if code == codes::API_KEY_LITERAL {
            Severity::Warning
        } else {
            Severity::Error
        },
        block: block.map(str::to_owned),
        integration: Some(INTEGRATION_MISP.to_owned()),
        field_name: Some(field.to_owned()),
        location: Some((layer, index)),
        occurrences: merged.occurrences.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::configuration::toml::parse;

    /// Blocks merge by name across layers in the order their names first
    /// appear, and a block's keys in the order they first appear, a later
    /// layer's value replacing the earlier one in its place (#2626: the plan
    /// `lemma_plan_is_the_fold` proves is the pairwise merge).
    #[test]
    fn blocks_merge_by_name_and_keys_keep_their_place() {
        let layers = [
            parse("[[misp]]\nname = \"a\"\nurl = \"u1\"\nmax_tlp = \"red\"\n[[misp]]\nname = \"b\"\nurl = \"v\"\n").unwrap(),
            parse("[[misp]]\nurl = \"none\"\n[[misp]]\nname = \"c\"\n").unwrap(),
            parse("[[misp]]\nmax_tlp = \"amber\"\nname = \"a\"\nenabled = false\n").unwrap(),
        ];
        let items: Vec<Located<'_>> = layers
            .iter()
            .enumerate()
            .flat_map(|(layer, tree)| {
                let Value::Seq(blocks) = tree.node().get("misp").unwrap().value() else {
                    unreachable!()
                };
                blocks
                    .into_iter()
                    .enumerate()
                    .map(move |(index, table)| Located {
                        layer,
                        index,
                        table,
                    })
            })
            .collect();
        let mut issues = Vec::new();
        let merged = merge_named(&items, "misp", &mut issues);
        let summary: Vec<Vec<(String, String)>> = merged
            .iter()
            .map(|block| {
                block
                    .raw
                    .iter()
                    .map(|(key, value)| (key.clone(), value.to_string()))
                    .collect()
            })
            .collect();
        let pairs = |all: &[(&str, &str)]| -> Vec<(String, String)> {
            all.iter()
                .map(|(key, value)| ((*key).to_owned(), (*value).to_owned()))
                .collect()
        };
        assert_eq!(
            summary,
            [
                pairs(&[
                    ("name", "a"),
                    ("url", "u1"),
                    ("max_tlp", "amber"),
                    ("enabled", "false")
                ]),
                pairs(&[("name", "b"), ("url", "v")]),
                pairs(&[("name", "c")]),
            ]
        );
        assert_eq!(merged[0].occurrences, [(0, 0), (2, 0)]);
        assert_eq!(merged[0].provenance["url"], (0, 0));
        assert_eq!(merged[0].provenance["max_tlp"], (2, 0));
        // The block with no name is left out, with its finding.
        assert_eq!(issues.len(), 1);
        assert_eq!(issues[0].code, codes::MISSING_FIELD);
        assert_eq!(issues[0].location, Some((1, Some(0))));
    }
}
