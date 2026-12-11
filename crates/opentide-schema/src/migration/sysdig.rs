//! The sysdig-1.1 rewrite of a rule's Sysdig block (`opentide migrate
//! sysdig`, #3447; sysdig-1.1, Upgrade from 1.0): the block's `schema`
//! `platform::sysdig::1.0` becomes `platform::sysdig::1.1`, a `source` the
//! registry refuses with a fix (`aws_cloudtrail`) becomes the fix, and each
//! policy name becomes the Sysdig policy id the command resolved, with the
//! name as a trailing YAML comment.
//!
//! This module decides and edits text; it reads no file and no tenant. Each
//! value is replaced over the exact characters its scalar occupies, so
//! comments, quoting, key order and line endings survive, and [`verify`]
//! reads the result back: the planned values landed, and nothing else
//! changed.

use std::collections::BTreeMap;

use crate::migration::vocab_scope::{Scalar, scalars};
use crate::node;
use crate::objects::platform::sysdig::source_issue_of;

/// The block's `schema`.
pub const SCHEMA: &[&str] = &["configurations", "sysdig", "schema"];
/// The block's `source`.
pub const SOURCE: &[&str] = &["configurations", "sysdig", "source"];
/// The block's `policies`.
pub const POLICIES: &[&str] = &["configurations", "sysdig", "policies"];
/// The block's `tenants`.
pub const TENANTS: &[&str] = &["configurations", "sysdig", "tenants"];
/// The block's `append_to_rule`: a tuning joins no policy.
pub const APPEND_TO_RULE: &[&str] = &["configurations", "sysdig", "append_to_rule"];

/// The revision a 1.0 block is rewritten from.
pub const FROM: &str = "platform::sysdig::1.0";
/// The revision it is rewritten to.
pub const TO: &str = "platform::sysdig::1.1";

/// What a document's Sysdig block holds that the migration reads.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Block {
    /// `schema`, when it names 1.0.
    pub old_schema: Option<Scalar>,
    /// `source` as written, when it has one.
    pub source: Option<String>,
    /// The source a fix replaces it with (`aws_cloudtrail` → `awscloudtrail`).
    pub source_fix: Option<&'static str>,
    /// The policy names among `policies` (quoted, or text that is no
    /// integer), each once, in order.
    pub names: Vec<String>,
    /// `tenants`, when the block limits itself to some.
    pub tenants: Vec<String>,
    /// Whether the block tunes a rule (`append_to_rule`).
    pub tuning: bool,
}

impl Block {
    /// Whether anything of the block is left from sysdig-1.0.
    pub fn needs_migration(&self) -> bool {
        self.old_schema.is_some() || self.source_fix.is_some() || !self.names.is_empty()
    }
}

/// Whether *scalar*, as *text* holds it, is a policy name: anything but a
/// plain integer (a quoted `'102'` is a name: its quotes are not digits).
fn is_name(text: &str, scalar: &Scalar) -> bool {
    let written = text.get(scalar.start..scalar.end).unwrap_or_default();
    written.is_empty() || !written.bytes().all(|byte| byte.is_ascii_digit())
}

/// The document's Sysdig block, or `None` when it has none.
pub fn block(document: &node::Document) -> Option<Block> {
    let root = document.root_node()?;
    let sysdig = crate::configuration::merge::to_json(root)
        .get("configurations")?
        .get("sysdig")
        .cloned()?;
    if !sysdig.is_object() {
        return None;
    }
    let text = document.source();
    let old_schema = scalars(document, SCHEMA)
        .into_iter()
        .find(|scalar| scalar.value == FROM);
    let source = scalars(document, SOURCE)
        .into_iter()
        .next()
        .map(|scalar| scalar.value);
    let tuning = sysdig
        .get("append_to_rule")
        .is_some_and(|value| !value.is_null());
    let source_fix = source
        .as_deref()
        .filter(|_| !tuning)
        .and_then(source_issue_of)
        .and_then(|issue| issue.suggestion);
    let mut names: Vec<String> = Vec::new();
    for scalar in scalars(document, POLICIES) {
        if is_name(text, &scalar) && !names.contains(&scalar.value) {
            names.push(scalar.value);
        }
    }
    let tenants = scalars(document, TENANTS)
        .into_iter()
        .map(|scalar| scalar.value)
        .collect();
    Some(Block {
        old_schema,
        source,
        source_fix,
        names,
        tenants,
        tuning,
    })
}

/// What to write: the schema, the source's fix, and each policy name's id.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Plan {
    /// Rewrite `schema` to [`TO`].
    pub schema: bool,
    /// The source to write instead, when there is one.
    pub source: Option<&'static str>,
    /// Each policy name, with the id that replaces it.
    pub ids: BTreeMap<String, i64>,
}

impl Plan {
    /// Whether the plan changes nothing.
    pub fn is_empty(&self) -> bool {
        !self.schema && self.source.is_none() && self.ids.is_empty()
    }
}

/// *document*'s text with *plan* applied: each value replaced over its exact
/// span (a quoted schema or source keeps its quotes), each policy name by its
/// id, and the names an edited line lost written once as a trailing comment
/// (`- 101  # opentide runtime detections`), unless the line already holds
/// one.
pub fn rewrite(document: &node::Document, plan: &Plan) -> String {
    let text = document.source();
    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let quoted = |scalar: &Scalar, value: &str| {
        let original = text.get(scalar.start..scalar.end).unwrap_or_default();
        // A scalar that starts with a quote is quoted, and ends with it.
        match original.chars().next() {
            Some(quote @ ('"' | '\'')) => format!("{quote}{value}{quote}"),
            _ => value.to_owned(),
        }
    };
    if plan.schema
        && let Some(scalar) = scalars(document, SCHEMA)
            .into_iter()
            .find(|scalar| scalar.value == FROM)
    {
        edits.push((scalar.start, scalar.end, quoted(&scalar, TO)));
    }
    if let Some(source) = plan.source
        && let Some(scalar) = scalars(document, SOURCE).into_iter().next()
    {
        edits.push((scalar.start, scalar.end, quoted(&scalar, source)));
    }
    // The names each line lost, by the offset of the line's end.
    let mut comments: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    for scalar in scalars(document, POLICIES) {
        if !is_name(text, &scalar) {
            continue;
        }
        let Some(id) = plan.ids.get(&scalar.value) else {
            continue;
        };
        edits.push((scalar.start, scalar.end, id.to_string()));
        let after = text.get(scalar.end..).unwrap_or_default();
        let line_end = after
            .find(['\n', '\r'])
            .map_or(text.len(), |offset| scalar.end + offset);
        let rest = text.get(scalar.end..line_end).unwrap_or_default();
        if !rest.contains('#') {
            let names = comments.entry(line_end).or_default();
            if !names.contains(&scalar.value) {
                names.push(scalar.value.clone());
            }
        }
    }
    for (line_end, names) in comments {
        edits.push((line_end, line_end, format!("  # {}", names.join(", "))));
    }
    // From the end, so each span still holds; a comment at a line's end goes
    // after the replacement that ends there.
    edits.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
    let mut out = text.to_owned();
    for (start, end, rendered) in &edits {
        out.replace_range(*start..*end, rendered);
    }
    out
}

/// Why *updated*, the rewrite of *original* by *plan*, is unsafe, or `None`
/// when it is sound: it reads, the block holds the planned schema, source
/// and ids (the other policies as they were), and nothing else differs.
pub fn verify(original: &node::Document, updated: &str, plan: &Plan) -> Option<String> {
    let after = match node::load_keeping_repeated_keys(updated) {
        Ok(after) => after,
        Err(error) => return Some(format!("the rewrite does not read as YAML: {error}")),
    };
    let json = |document: &node::Document| {
        document
            .root_node()
            .map(crate::configuration::merge::to_json)
            .unwrap_or(serde_json::Value::Null)
    };
    let (mut before, mut now) = (json(original), json(&after));
    let block =
        |value: &mut serde_json::Value| -> Option<serde_json::Map<String, serde_json::Value>> {
            value
                .get_mut("configurations")?
                .get_mut("sysdig")?
                .as_object_mut()
                .map(std::mem::take)
        };
    let (Some(mut old), Some(mut new)) = (block(&mut before), block(&mut now)) else {
        return Some("the rewrite lost the Sysdig block".to_owned());
    };
    if plan.schema {
        if new.get("schema").and_then(serde_json::Value::as_str) != Some(TO) {
            return Some(format!("the rewrite did not set schema to {TO}"));
        }
        old.remove("schema");
        new.remove("schema");
    }
    if let Some(source) = plan.source {
        if new.get("source").and_then(serde_json::Value::as_str) != Some(source) {
            return Some(format!("the rewrite did not set source to {source}"));
        }
        old.remove("source");
        new.remove("source");
    }
    if let Some(serde_json::Value::Array(items)) = old.get_mut("policies") {
        for item in items.iter_mut() {
            if let Some(id) = item.as_str().and_then(|name| plan.ids.get(name)) {
                *item = serde_json::Value::from(*id);
            }
        }
    }
    (before != now || old != new).then(|| "the rewrite changed more than the plan".to_owned())
}

/// A tenant of `platforms/sysdig.toml` whose setup still names its
/// policies (the 1.0 `policies = ["Name", ...]`): its place among the
/// `[[tenants]]`, its `name` and the names, in order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NamedTenant {
    /// Its index among the file's `[[tenants]]`.
    pub index: usize,
    /// Its `name`.
    pub name: String,
    /// The policy names its setup lists.
    pub names: Vec<String>,
}

/// A policy a tenant name resolved to: its type, id and name, which
/// `[tenants.setup.policies]` keeps as the label.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TenantPolicy {
    /// Its policy type (`falco`, `awscloudtrail`, ...).
    pub kind: String,
    /// Its Sysdig id.
    pub id: i64,
    /// Its name on the tenant.
    pub name: String,
}

/// The tenants of `text`, a `platforms/sysdig.toml`, whose setup lists its
/// policies by name. A file that does not parse is the reason it does not.
///
/// # Errors
///
/// `text` is not TOML.
pub fn named_tenants(text: &str) -> Result<Vec<NamedTenant>, String> {
    let document = text
        .parse::<toml_edit::DocumentMut>()
        .map_err(|error| error.message().to_owned())?;
    let Some(tenants) = document
        .get("tenants")
        .and_then(toml_edit::Item::as_array_of_tables)
    else {
        return Ok(Vec::new());
    };
    Ok(tenants
        .iter()
        .enumerate()
        .filter_map(|(index, tenant)| {
            let listed = tenant
                .get("setup")
                .and_then(|setup| setup.get("policies"))
                .and_then(toml_edit::Item::as_array)?;
            Some(NamedTenant {
                index,
                name: tenant
                    .get("name")
                    .and_then(toml_edit::Item::as_str)
                    .unwrap_or_default()
                    .to_owned(),
                names: listed
                    .iter()
                    .filter_map(|item| item.as_str().map(str::to_owned))
                    .collect(),
            })
        })
        .collect())
}

/// `text` with each tenant of `resolved` (by index) given its policies as
/// sysdig-1.1 writes them: `policies` becomes a table keyed by policy type,
/// each policy `{ id, name }`, the types in the order their first policy
/// came. Everything else, the line's comment included, is kept.
///
/// # Errors
///
/// `text` is not TOML, or a tenant of `resolved` has no `[tenants.setup]`
/// table holding `policies`.
pub fn rewrite_tenants(
    text: &str,
    resolved: &BTreeMap<usize, Vec<TenantPolicy>>,
) -> Result<String, String> {
    let mut document = text
        .parse::<toml_edit::DocumentMut>()
        .map_err(|error| error.message().to_owned())?;
    let tenants = document
        .get_mut("tenants")
        .and_then(toml_edit::Item::as_array_of_tables_mut)
        .ok_or_else(|| "the file has no [[tenants]]".to_owned())?;
    for (index, policies) in resolved {
        let setup = tenants
            .get_mut(*index)
            .and_then(|tenant| tenant.get_mut("setup"))
            .and_then(toml_edit::Item::as_table_like_mut)
            .ok_or_else(|| format!("tenant {index} has no [tenants.setup]"))?;
        let mut table = toml_edit::InlineTable::new();
        for policy in policies {
            let mut entry = toml_edit::InlineTable::new();
            entry.insert("id", policy.id.into());
            entry.insert("name", policy.name.as_str().into());
            let listed = table
                .entry(&policy.kind)
                .or_insert_with(|| toml_edit::Array::new().into());
            if let Some(listed) = listed.as_array_mut() {
                listed.push(entry);
            }
        }
        let mut value = toml_edit::Value::InlineTable(table);
        let held = setup
            .get_mut("policies")
            .and_then(toml_edit::Item::as_value_mut)
            .ok_or_else(|| format!("tenant {index}'s setup has no policies"))?;
        *value.decor_mut() = held.decor().clone();
        *held = value;
    }
    Ok(document.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn document(text: &str) -> node::Document {
        node::load_keeping_repeated_keys(text).unwrap()
    }

    const RULE: &str = "name: R\nconfigurations:\n  sysdig:\n    schema: platform::sysdig::1.0\n    \
                        status: STAGING\n    source: aws_cloudtrail\n    condition: ct.name = x\n";

    #[test]
    fn a_block_reads_what_is_left_from_1_0() {
        let text = format!(
            "{RULE}    tenants: [eu3]\n    policies:\n      - Runtime detections\n      - 101\n      \
             - '102'\n      - Runtime detections\n"
        );
        let found = block(&document(&text)).unwrap();
        assert_eq!(
            found.old_schema.as_ref().map(|s| s.value.as_str()),
            Some(FROM)
        );
        assert_eq!(found.source.as_deref(), Some("aws_cloudtrail"));
        assert_eq!(found.source_fix, Some("awscloudtrail"));
        assert_eq!(found.names, ["Runtime detections", "102"]);
        assert_eq!(found.tenants, ["eu3"]);
        assert!(!found.tuning);
        assert!(found.needs_migration());
        let done = block(&document(
            "configurations:\n  sysdig:\n    schema: platform::sysdig::1.1\n    status: S\n    \
             condition: c\n    source: awscloudtrail\n    policies: [101]\n",
        ))
        .unwrap();
        assert!(!done.needs_migration(), "{done:?}");
        assert_eq!(block(&document("name: R\n")), None);
        assert_eq!(block(&document("configurations:\n  sysdig: x\n")), None);
        // A tuning's source is not the block's to fix (sysdig_tuning_keys).
        let tuning = block(&document(
            "configurations:\n  sysdig:\n    status: S\n    append_to_rule: R\n    source: \
             aws_cloudtrail\n    condition: and x\n",
        ))
        .unwrap();
        assert!(tuning.tuning);
        assert_eq!(tuning.source_fix, None);
    }

    /// Each part alone needs a migration, and makes a plan.
    #[test]
    fn one_part_alone_needs_a_migration_and_makes_a_plan() {
        let scalar = Scalar {
            value: FROM.to_owned(),
            start: 0,
            end: 1,
        };
        for (block, plan) in [
            (
                Block {
                    old_schema: Some(scalar),
                    ..Block::default()
                },
                Plan {
                    schema: true,
                    ..Plan::default()
                },
            ),
            (
                Block {
                    source_fix: Some("awscloudtrail"),
                    ..Block::default()
                },
                Plan {
                    source: Some("awscloudtrail"),
                    ..Plan::default()
                },
            ),
            (
                Block {
                    names: vec!["P".to_owned()],
                    ..Block::default()
                },
                Plan {
                    ids: BTreeMap::from([("P".to_owned(), 1)]),
                    ..Plan::default()
                },
            ),
        ] {
            assert!(block.needs_migration(), "{block:?}");
            assert!(!plan.is_empty(), "{plan:?}");
        }
        assert!(!Block::default().needs_migration());
        assert!(Plan::default().is_empty());
    }

    #[test]
    fn the_rewrite_writes_ids_with_their_names_as_comments() {
        let text = format!(
            "{RULE}    policies:\n      - Runtime detections\n      - \"AWS detections\"  # kept\n      \
             - 103\n    tags: [a]\n"
        );
        let original = document(&text);
        let plan = Plan {
            schema: true,
            source: Some("awscloudtrail"),
            ids: BTreeMap::from([
                ("Runtime detections".to_owned(), 101),
                ("AWS detections".to_owned(), 102),
            ]),
        };
        let updated = rewrite(&original, &plan);
        assert_eq!(
            updated,
            "name: R\nconfigurations:\n  sysdig:\n    schema: platform::sysdig::1.1\n    status: \
             STAGING\n    source: awscloudtrail\n    condition: ct.name = x\n    policies:\n      \
             - 101  # Runtime detections\n      - 102  # kept\n      - 103\n    tags: [a]\n"
        );
        assert_eq!(verify(&original, &updated, &plan), None);
    }

    #[test]
    fn a_flow_list_gets_one_comment_with_every_name() {
        let text = "configurations:\n  sysdig:\n    status: S\n    condition: c\n    policies: [A, \
                    'B', 7]\r\n    tags: [t]\r\n";
        let original = document(text);
        let plan = Plan {
            ids: BTreeMap::from([("A".to_owned(), 1), ("B".to_owned(), 2)]),
            ..Plan::default()
        };
        let updated = rewrite(&original, &plan);
        assert_eq!(
            updated,
            "configurations:\n  sysdig:\n    status: S\n    condition: c\n    policies: [1, 2, 7]  \
             # A, B\r\n    tags: [t]\r\n"
        );
        assert_eq!(verify(&original, &updated, &plan), None);
    }

    #[test]
    fn a_quoted_schema_keeps_its_quotes_and_an_unplanned_name_stays() {
        let text = "configurations:\n  sysdig:\n    schema: \"platform::sysdig::1.0\"\n    status: \
                    S\n    condition: c\n    policies: [A, B]\n";
        let original = document(text);
        let plan = Plan {
            schema: true,
            ids: BTreeMap::from([("A".to_owned(), 1)]),
            ..Plan::default()
        };
        let updated = rewrite(&original, &plan);
        assert!(
            updated.contains("schema: \"platform::sysdig::1.1\""),
            "{updated}"
        );
        assert!(updated.contains("policies: [1, B]  # A"), "{updated}");
        assert_eq!(verify(&original, &updated, &plan), None);
        assert!(Plan::default().is_empty());
        assert!(!plan.is_empty());
    }

    #[test]
    fn verify_refuses_a_rewrite_that_missed_or_overreached() {
        let original = document(RULE);
        let plan = Plan {
            schema: true,
            ..Plan::default()
        };
        assert_eq!(
            verify(&original, RULE, &plan).as_deref(),
            Some("the rewrite did not set schema to platform::sysdig::1.1")
        );
        let overreach = rewrite(&original, &plan).replace("name: R", "name: S");
        assert_eq!(
            verify(&original, &overreach, &plan).as_deref(),
            Some("the rewrite changed more than the plan")
        );
        let source = Plan {
            source: Some("awscloudtrail"),
            ..Plan::default()
        };
        assert_eq!(
            verify(&original, RULE, &source).as_deref(),
            Some("the rewrite did not set source to awscloudtrail")
        );
        assert_eq!(
            verify(&original, "name: R\n", &Plan::default()).as_deref(),
            Some("the rewrite lost the Sysdig block")
        );
        assert!(
            verify(&original, "a: [", &Plan::default())
                .unwrap()
                .starts_with("the rewrite does not read as YAML")
        );
    }

    const TENANT_FILE: &str = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"eu\"\n\
                               [tenants.setup]\nurl = \"https://e\"\npolicies = [\"Runtime\", \
                               \"AWS\"]  # ours\ntags = [\"t\"]\n\n[[tenants]]\nname = \
                               \"us\"\n[tenants.setup]\nurl = \"https://u\"\n\
                               policies = { falco = [{ id = 9 }] }\n";

    #[test]
    fn a_tenant_naming_its_policies_is_found_and_one_naming_ids_is_not() {
        assert_eq!(
            named_tenants(TENANT_FILE).unwrap(),
            [NamedTenant {
                index: 0,
                name: "eu".to_owned(),
                names: vec!["Runtime".to_owned(), "AWS".to_owned()],
            }]
        );
        assert!(named_tenants("[platform]\n").unwrap().is_empty());
        assert!(named_tenants("[[tenants]\n").is_err());
    }

    #[test]
    fn a_tenants_names_become_policies_keyed_by_type_in_place() {
        let policy = |kind: &str, id: i64, name: &str| TenantPolicy {
            kind: kind.to_owned(),
            id,
            name: name.to_owned(),
        };
        let resolved = BTreeMap::from([(
            0,
            vec![
                policy("falco", 101, "Runtime"),
                policy("awscloudtrail", 102, "AWS"),
                policy("falco", 103, "Runtime 2"),
            ],
        )]);
        let updated = rewrite_tenants(TENANT_FILE, &resolved).unwrap();
        assert_eq!(
            updated,
            TENANT_FILE.replace(
                "policies = [\"Runtime\", \"AWS\"]  # ours",
                "policies = { falco = [{ id = 101, name = \"Runtime\" }, { id = 103, name = \
                 \"Runtime 2\" }], awscloudtrail = [{ id = 102, name = \"AWS\" }] }  # ours"
            )
        );
        assert!(named_tenants(&updated).unwrap().is_empty());
        let refused = rewrite_tenants(TENANT_FILE, &BTreeMap::from([(5, Vec::new())]));
        assert_eq!(refused.unwrap_err(), "tenant 5 has no [tenants.setup]");
        let refused = rewrite_tenants("[platform]\n", &resolved);
        assert_eq!(refused.unwrap_err(), "the file has no [[tenants]]");
        let no_policies = "[[tenants]]\nname = \"x\"\n[tenants.setup]\nurl = \"u\"\n";
        let refused = rewrite_tenants(no_policies, &resolved);
        assert_eq!(refused.unwrap_err(), "tenant 0's setup has no policies");
    }
}
