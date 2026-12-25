//! Turns Rapid7's event-type JSON Schemas (draft 2020-12) into the catalogue: the generator,
//! and the fetch that `opentide catalogs sync rapid7` calls.
//!
//! The crate does no I/O and never calls Rapid7 by itself: the caller passes `fetch`.
//!
//! Verus: out of scope (rule 1): a reader of someone else's JSON, held by unit tests

use crate::catalog::Catalog;
use crate::catalog_model::{CatalogData, EventType, FORMAT, Key, KeyType};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// The event types Rapid7 publishes a schema for (2026-12-24).
pub const EVENT_TYPES: [&str; 31] = [
    "ad_admin",
    "advanced_malware",
    "asset_auth",
    "cloud_service_activity",
    "cloud_service_admin",
    "dns",
    "domain_admin_added",
    "file_access",
    "file_modification",
    "firewall",
    "flow",
    "general_activity",
    "general_admin_activity",
    "generic_syslog",
    "host_name_to_ip",
    "ids",
    "ingress_auth",
    "job_status",
    "local_account_creation",
    "local_service_installed",
    "log_deletion",
    "network_honeypot_connection",
    "process_start_event",
    "protocol_poison",
    "sso",
    "sysmon",
    "third_party_alert",
    "virus",
    "waf_activity",
    "web_proxy",
    "web_traffic",
];

/// Keys below these are whatever the event source sent.
const OPEN_SUBTREES: [&str; 2] = ["source_json", "custom_data"];

/// The deepest a schema's keys are read, and `$ref`s followed.
const MAX_SCHEMA_DEPTH: usize = 24;

/// Where the schema of `event_type` is published.
#[must_use]
pub fn schema_url(event_type: &str) -> String {
    format!(
        "https://log-entry-schema.idr.insight.rapid7.com/schemas/{event_type}/latest/{event_type}.schema.json"
    )
}

/// Why a sync failed. Nothing is written then: a partial catalogue would report keys as unknown.
#[derive(Debug, thiserror::Error)]
pub enum SyncError {
    /// A schema could not be fetched.
    #[error("cannot fetch {url}: {message}")]
    Fetch {
        /// The schema's address.
        url: String,
        /// What the caller said.
        message: String,
    },
    /// A schema is not JSON, or has no keys.
    #[error("{event_type}: not an event-type schema: {message}")]
    Schema {
        /// The event type.
        event_type: String,
        /// What is wrong with it.
        message: String,
    },
}

/// Fetches the schema of every event type through `fetch`, which is given its URL, and builds
/// the catalogue, recording `fetched` (`YYYY-MM-DD`) and a SHA-256 per schema.
///
/// # Errors
///
/// On the first schema that cannot be fetched or read.
pub fn sync(
    fetched: &str,
    mut fetch: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<Catalog, SyncError> {
    let mut schemas = Vec::new();
    for name in EVENT_TYPES {
        let url = schema_url(name);
        match fetch(&url) {
            Ok(bytes) => schemas.push((name.to_owned(), bytes)),
            Err(message) => return Err(SyncError::Fetch { url, message }),
        }
    }
    generate(fetched, &schemas)
}

/// The catalogue of `schemas`, each an event type's name and its schema's bytes.
///
/// # Errors
///
/// When a schema is not JSON or declares no keys.
pub fn generate(fetched: &str, schemas: &[(String, Vec<u8>)]) -> Result<Catalog, SyncError> {
    let mut event_types = Vec::new();
    for (name, bytes) in schemas {
        event_types.push(event_type(name, bytes)?);
    }
    infer_types(&mut event_types);
    Ok(Catalog::new(CatalogData {
        format: FORMAT,
        fetched: fetched.to_owned(),
        event_types,
    }))
}

pub(crate) fn sha256(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .fold(String::new(), |mut hex, byte| {
            // Writing to a `String` cannot fail.
            let _ = write!(hex, "{byte:02x}");
            hex
        })
}

/// What the schemas say of one path, over every alternative that declares it.
#[derive(Default)]
struct Found {
    types: BTreeSet<String>,
    formats: BTreeSet<String>,
    patterns: BTreeSet<String>,
    values: BTreeSet<String>,
    /// An alternative takes any string: no closed list.
    free: bool,
    aliases: BTreeSet<String>,
    properties: bool,
    attributed: bool,
    description: String,
}

fn event_type(name: &str, bytes: &[u8]) -> Result<EventType, SyncError> {
    let error = |message: String| SyncError::Schema {
        event_type: name.to_owned(),
        message,
    };
    let schema: Value = serde_json::from_slice(bytes).map_err(|e| error(e.to_string()))?;
    let mut found: BTreeMap<String, Found> = BTreeMap::new();
    properties(&schema, &schema, "", 0, &mut found);
    if found.is_empty() {
        return Err(error("it declares no properties".to_owned()));
    }
    let keys = found.into_iter().map(|(path, f)| key(path, f)).collect();
    Ok(EventType {
        name: name.to_owned(),
        url: schema_url(name),
        sha256: sha256(bytes),
        description: text(&schema, "description"),
        keys,
    })
}

fn text(node: &Value, name: &str) -> String {
    node.get(name)
        .and_then(Value::as_str)
        .unwrap_or_default()
        .to_owned()
}

/// `node` and every schema it stands for: its `$ref`, and the branches of `allOf`, `anyOf` and
/// `oneOf`.
fn alternatives<'a>(root: &'a Value, node: &'a Value, depth: usize, out: &mut Vec<&'a Value>) {
    if depth > MAX_SCHEMA_DEPTH {
        return;
    }
    out.push(node);
    if let Some(target) = node
        .get("$ref")
        .and_then(Value::as_str)
        .and_then(|r| r.strip_prefix('#'))
        .and_then(|pointer| root.pointer(pointer))
    {
        alternatives(root, target, depth + 1, out);
    }
    for keyword in ["allOf", "anyOf", "oneOf"] {
        for branch in node
            .get(keyword)
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
        {
            alternatives(root, branch, depth + 1, out);
        }
    }
}

fn properties<'a>(
    root: &'a Value,
    node: &'a Value,
    prefix: &str,
    depth: usize,
    found: &mut BTreeMap<String, Found>,
) {
    if depth > MAX_SCHEMA_DEPTH {
        return;
    }
    let mut all = Vec::new();
    alternatives(root, node, 0, &mut all);
    for part in &all {
        // A list's keys are its items' keys.
        if let Some(items) = part.get("items") {
            properties(root, items, prefix, depth + 1, found);
        }
        let Some(map) = part.get("properties").and_then(Value::as_object) else {
            continue;
        };
        for (name, child) in map {
            let path = if prefix.is_empty() {
                name.clone()
            } else {
                format!("{prefix}.{name}")
            };
            describe(root, child, found.entry(path.clone()).or_default());
            properties(root, child, &path, depth + 1, found);
        }
    }
}

fn describe(root: &Value, node: &Value, found: &mut Found) {
    let mut all = Vec::new();
    alternatives(root, node, 0, &mut all);
    for part in all {
        match part.get("type") {
            Some(Value::String(kind)) => {
                found.types.insert(kind.clone());
            }
            Some(Value::Array(kinds)) => found.types.extend(
                kinds
                    .iter()
                    .filter_map(Value::as_str)
                    .filter(|k| *k != "null")
                    .map(str::to_owned),
            ),
            _ => {}
        }
        for (name, set) in [
            ("format", &mut found.formats),
            ("pattern", &mut found.patterns),
        ] {
            if let Some(value) = part.get(name).and_then(Value::as_str) {
                set.insert(value.to_owned());
            }
        }
        let listed = part
            .get("enum")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .chain(part.get("const"));
        for value in listed.filter_map(Value::as_str) {
            found.values.insert(value.to_owned());
        }
        found.properties |= part.get("properties").is_some();
        found.attributed |= part.get("x-isAttributed") == Some(&Value::Bool(true));
        for alias in part
            .get("x-aliases")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
        {
            found.aliases.insert(alias.to_owned());
        }
        if found.description.is_empty() {
            found.description = text(part, "description");
        }
    }
    found.free |= !closed(root, node, 0);
}

/// Whether `node` takes only listed values: it lists them, or its `$ref` or a branch of
/// `allOf` does, or every branch of an `anyOf` or `oneOf` but `null` does. A list that one
/// open alternative stands beside is not closed.
fn closed(root: &Value, node: &Value, depth: usize) -> bool {
    if depth > MAX_SCHEMA_DEPTH {
        return false;
    }
    let next = |n| closed(root, n, depth + 1);
    let branches = |keyword| node.get(keyword).and_then(Value::as_array);
    node.get("enum").is_some()
        || node.get("const").is_some()
        || node
            .get("$ref")
            .and_then(Value::as_str)
            .and_then(|r| r.strip_prefix('#'))
            .and_then(|pointer| root.pointer(pointer))
            .is_some_and(next)
        || branches("allOf").is_some_and(|all| all.iter().any(next))
        || ["anyOf", "oneOf"].into_iter().any(|keyword| {
            branches(keyword).is_some_and(|any| {
                let mut values = any
                    .iter()
                    .filter(|b| b.get("type").and_then(Value::as_str) != Some("null"))
                    .peekable();
                values.peek().is_some() && values.all(next)
            })
        })
}

fn key(path: String, found: Found) -> Key {
    let has = |set: &BTreeSet<String>, value: &str| set.contains(value);
    let array = has(&found.types, "array");
    let object = has(&found.types, "object") || found.properties;
    let kind = if found.properties {
        KeyType::Object
    } else if has(&found.formats, "ipv4") || has(&found.formats, "ipv6") {
        KeyType::Address
    } else if has(&found.formats, "date-time") {
        KeyType::Datetime
    } else if has(&found.types, "integer")
        || has(&found.types, "number")
        || found.patterns.iter().any(|p| p == "\\d+" || p == "^\\d+$")
    {
        KeyType::Number
    } else if has(&found.types, "boolean") || has(&found.patterns, "true|false") {
        KeyType::Boolean
    } else if object {
        KeyType::Object
    } else {
        KeyType::Text
    };
    let last = path.rsplit('.').next().unwrap_or(&path);
    // An object with no declared keys holds anything.
    let open = OPEN_SUBTREES.contains(&last) || (object && !found.properties && !array);
    let values = if found.free {
        Vec::new()
    } else {
        found.values.into_iter().collect()
    };
    Key {
        path,
        kind,
        format: found.formats.into_iter().collect::<Vec<_>>().join(","),
        values,
        aliases: found.aliases.into_iter().collect(),
        open,
        array,
        attributed: found.attributed,
        description: found.description,
    }
}

/// A key a schema leaves as plain text, but that another event type types as a number or an
/// address under the same name, is one: `destination_port` has its digit pattern in some
/// schemas only.
fn infer_types(event_types: &mut [EventType]) {
    let mut typed: BTreeMap<String, KeyType> = BTreeMap::new();
    for key in event_types.iter().flat_map(|e| &e.keys) {
        if matches!(key.kind, KeyType::Number | KeyType::Address) {
            typed.insert(key.path.clone(), key.kind);
        }
    }
    for key in event_types.iter_mut().flat_map(|e| &mut e.keys) {
        if key.kind == KeyType::Text
            && key.values.is_empty()
            && let Some(&kind) = typed.get(&key.path)
        {
            key.kind = kind;
        }
    }
}
