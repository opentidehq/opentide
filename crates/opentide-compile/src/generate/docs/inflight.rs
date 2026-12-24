//! The inflight preview: open pull requests' objects, published as shards in
//! `.opentide/inflight/`, overlaid on the index for documentation. Only
//! preview output reads them: deploy and validate read the object files
//! alone.

use std::path::Path;
use std::sync::Arc;

use indexmap::IndexMap;
use opentide_schema::node::load;
use opentide_schema::tree::{Node, Value};
use opentide_workspace::Index;
use serde_json::Value as JsonValue;

use crate::generate::inflight::{Preview, Skipped, vet};
use crate::json::Json;

/// Whether `body` is a shard envelope (`schema: inflight.shard…`).
fn is_wrapped(body: &JsonValue) -> bool {
    body.get("schema")
        .and_then(JsonValue::as_str)
        .is_some_and(|schema| schema.starts_with("inflight.shard"))
}

/// The object a shard carries (`shard_object`): the envelope's `object`, or
/// a legacy raw shard itself.
fn shard_object(body: &JsonValue) -> &JsonValue {
    if is_wrapped(body)
        && let Some(object) = body.get("object").filter(|object| object.is_object())
    {
        return object;
    }
    body
}

fn json_text(value: &JsonValue) -> Option<String> {
    match value {
        JsonValue::String(text) if !text.is_empty() => Some(text.clone()),
        JsonValue::Null | JsonValue::String(_) | JsonValue::Bool(false) => None,
        JsonValue::Array(items) if items.is_empty() => None,
        JsonValue::Object(map) if map.is_empty() => None,
        other => Some(other.to_string()),
    }
}

/// An object's UUID: `uuid`, else `metadata.uuid`.
fn object_uuid(object: &JsonValue) -> Option<String> {
    object
        .get("uuid")
        .and_then(json_text)
        .or_else(|| object.get("metadata")?.get("uuid").and_then(json_text))
}

/// An object's family: its schema's, else by the block it
/// has.
fn object_family(object: &JsonValue) -> Option<String> {
    if let Some(schema) = object
        .get("metadata")
        .and_then(|metadata| metadata.get("schema"))
        .and_then(JsonValue::as_str)
        && let Some((family, _)) = schema.split_once("::")
    {
        return Some(family.to_owned());
    }
    let has = |key: &str| object.get(key).and_then(json_text).is_some();
    if has("threat") {
        Some("threat".to_owned())
    } else if has("objective") {
        Some("objective".to_owned())
    } else if has("configurations") {
        Some("rule".to_owned())
    } else {
        None
    }
}

/// A version as an integer, 0 when it is not one.
fn version_number(text: &str) -> i64 {
    text.trim().replace('_', "").parse().unwrap_or(0)
}

fn json_version(object: &JsonValue) -> i64 {
    match object
        .get("metadata")
        .and_then(|metadata| metadata.get("version"))
    {
        Some(JsonValue::Number(number)) => number
            .as_i64()
            .or_else(|| {
                #[expect(clippy::cast_possible_truncation, reason = "int() truncates")]
                number.as_f64().map(|float| float.trunc() as i64)
            })
            .unwrap_or(0),
        Some(JsonValue::String(text)) => version_number(text),
        Some(JsonValue::Bool(flag)) => i64::from(*flag),
        _ => 0,
    }
}

fn node_version(root: Node<'_>) -> i64 {
    match root
        .get("metadata")
        .and_then(|metadata| metadata.get("version"))
        .map(Node::value)
    {
        Some(Value::Int(number)) => number,
        #[expect(clippy::cast_possible_truncation, reason = "int() truncates")]
        Some(Value::Float(float)) => float.trunc() as i64,
        Some(Value::Str(text)) => version_number(text),
        Some(Value::Bool(flag)) => i64::from(flag),
        _ => 0,
    }
}

/// The shards of `folder` by object UUID, a later file winning: files that are not JSON objects
/// are skipped.
fn shards(folder: &Path) -> IndexMap<String, (std::path::PathBuf, JsonValue)> {
    let mut paths: Vec<std::path::PathBuf> = opentide_workspace::fs::list(folder)
        .unwrap_or_default()
        .into_iter()
        .map(opentide_workspace::fs::Listed::into_path)
        .filter(|path| path.extension().is_some_and(|ext| ext == "json") && path.is_file())
        .collect();
    paths.sort();
    let mut found = IndexMap::new();
    for path in paths {
        let Ok(text) = std::fs::read_to_string(&path) else {
            continue;
        };
        let Ok(body) = serde_json::from_str::<JsonValue>(&text) else {
            continue;
        };
        if !body.is_object() {
            continue;
        }
        if let Some(uuid) = object_uuid(shard_object(&body)) {
            found.insert(uuid, (path, body));
        }
    }
    found
}

/// `index` with the shards of `folder` overlaid, or `None` when there are
/// none to apply, and the previews left out: a shard adds an object, or
/// replaces one of a lower version, or of the same version when it is an
/// envelope, unless its object does not hold up ([`vet`]).
pub fn overlay(index: &Index, folder: &Path) -> (Option<Index>, Vec<Skipped>) {
    let shards = shards(folder);
    let mut previews = Vec::new();
    for (uuid, (path, shard)) in shards {
        let object = shard_object(&shard);
        let Some(family) = object_family(object) else {
            continue;
        };
        if !index.objects.contains_key(&family) {
            continue;
        }
        let replace = match index
            .object(&family, &uuid)
            .and_then(|existing| existing.root())
        {
            None => true,
            Some(existing) => {
                let (candidate, current) = (json_version(object), node_version(existing));
                candidate > current || (candidate == current && is_wrapped(&shard))
            }
        };
        if !replace {
            continue;
        }
        // JSON is YAML: the object is read as any object file is.
        let Ok(document) = load(&object.to_string()) else {
            continue;
        };
        let change = is_wrapped(&shard)
            .then(|| shard.get("change"))
            .flatten()
            .and_then(|change| load(&change.to_string()).ok())
            .and_then(|change| change.root_node().map(Json::from_node));
        previews.push(Preview {
            family,
            uuid,
            path,
            document: Arc::new(document),
            change,
        });
    }
    let count = previews.len();
    if count == 0 {
        return (None, Vec::new());
    }
    let (overlaid, skipped) = vet(index, previews, &super::catalog::check_model);
    ((skipped.len() < count).then_some(overlaid), skipped)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn families_uuids_and_versions() {
        let wrapped = serde_json::json!({
            "schema": "inflight.shard::1.0",
            "object": {"name": "x", "metadata": {"uuid": "u", "schema": "rule::1.1", "version": "3"}}
        });
        let object = shard_object(&wrapped);
        assert!(is_wrapped(&wrapped));
        assert_eq!(object_uuid(object).as_deref(), Some("u"));
        assert_eq!(object_family(object).as_deref(), Some("rule"));
        assert_eq!(json_version(object), 3);
        let raw =
            serde_json::json!({"uuid": "v", "threat": {"a": 1}, "metadata": {"version": 2.7}});
        assert!(!is_wrapped(&raw));
        assert_eq!(object_family(shard_object(&raw)).as_deref(), Some("threat"));
        assert_eq!(json_version(&raw), 2);
        assert_eq!(version_number("x"), 0);
        assert_eq!(version_number(" 4 "), 4);
    }

    /// A shard of a family the index holds no objects of is not previewed: it is left out
    /// without a word (not as a skipped preview), and the shards of the families it does hold
    /// are overlaid.
    #[test]
    fn a_shard_of_a_family_the_index_lacks_is_ignored() {
        let dir = tempfile::tempdir().unwrap();
        let mut index = Index::default();
        index.objects.entry("threat".to_owned()).or_default();
        index.overlay(
            "threat",
            "t1",
            std::path::PathBuf::from("t1.yaml"),
            Arc::new(load("metadata: {uuid: t1, version: 1}\nthreat: {a: 1}\n").unwrap()),
        );
        let threat = serde_json::json!({
            "name": "New",
            "criticality": "High",
            "metadata": {
                "uuid": "t2", "schema": "threat::1.0", "version": 1,
                "created": "2026-01-01", "modified": "2026-01-01", "tlp": "clear"
            },
            "threat": {
                "description": "d", "severity": "s", "impact": ["i"], "leverage": ["l"],
                "viability": "v", "terrain": "t", "surface": ["s"], "mitre_attack": ["T1059"]
            }
        });
        std::fs::write(dir.path().join("a.json"), threat.to_string()).unwrap();
        let rule = serde_json::json!({
            "metadata": {"uuid": "r1", "schema": "rule::1.1", "version": 1},
            "configurations": {"a": {}}
        });
        std::fs::write(dir.path().join("b.json"), rule.to_string()).unwrap();
        let (overlaid, skipped) = overlay(&index, dir.path());
        assert!(skipped.is_empty(), "{skipped:?}");
        let overlaid = overlaid.expect("the threat is previewed");
        assert!(overlaid.objects["threat"].contains_key("t2"));
        assert!(!overlaid.objects.contains_key("rule"));
    }
}
