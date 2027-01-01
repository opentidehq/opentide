//! Verus: out of scope (rule 3): reading and rendering a JSON file, each rule held by a fixture test.
//!
//! The inflight id record (`inflight.deployment::1.0`, deployment-state
//! "Inflight id record"): `.opentide/inflight/deployment/<uuid>.json`, what
//! pull or merge request runs created or adopted for one rule, per platform
//! and tenant. It reads a binding as a shard does ([`super::shard`]) and
//! adds the platforms that keep no id (their derived address), the pull or
//! merge requests that hold each binding ([`Change`]) and the bindings a
//! fold displaced or found in conflict.
//!
//! The text is the shard's canonical form: sorted keys, a two-space indent,
//! one trailing newline, root keys this version does not know kept as
//! written ([`DeploymentRecord::render`]).
//!
//! The name-keyed records of Sysdig Falco definitions and Splunk search
//! macros ([`FalcoRecord`], [`MacrosRecord`], deployment-state "Name-keyed
//! state in pull requests") are in a submodule: they share this module's
//! [`Change`] lists and canonical form, and are keyed by name, per tenant.

use opentide_schema::platforms::PlatformId;
use std::cmp::Ordering;
use std::path::{Path, PathBuf};

use indexmap::IndexMap;
use jiff::Timestamp;
use serde_json::{Map, Value};

mod named;

pub use named::{
    FALCO_SCHEMA, FalcoEntry, FalcoId, FalcoRecord, MACROS_SCHEMA, MacroEntry, MacroKey,
    MacrosRecord, falco_record_dir, macros_record_dir,
};

use super::shard::{
    ExternalId, Shard, StateError, canonical, gone, json_kind, json_stem, normalise_external_id,
    not_a_uuid, ordered_keys, ordered_platforms, pretty_state, read_tenants, shard_entries,
    shard_name, shard_names, shard_stem, surely_absent, tenant_key,
};
use super::stores_ids;
use super::sysdig::{self, SysdigBinding};
use crate::fs::{FileSystem, WriteFs};

/// The `schema` a record declares.
pub const DEPLOYMENT_SCHEMA: &str = "inflight.deployment::1.0";
/// The one platform that keeps ids and addresses some of its rules by their
/// UUID: a Sigma rule's address is the rule's own.
const HARFANGLAB: &str = PlatformId::Harfanglab.as_str();

/// The root keys the record's model reads; any other is kept as written.
const ROOT_KEYS: [&str; 7] = [
    "changes",
    "displaced",
    "duplicates",
    "joined",
    "object_uuid",
    "platforms",
    "schema",
];

/// The section of the policies recorded beside the shard
/// ([`DeploymentRecord::joined`]).
const JOINED: &str = "joined";

/// The keys of a change, `version` aside.
const CHANGE_KEYS: [&str; 5] = ["merged", "number", "platform", "recorded_at", "url"];

/// `.opentide/inflight/deployment/` of *workspace*.
pub fn record_dir(workspace: &Path) -> PathBuf {
    workspace
        .join(".opentide")
        .join("inflight")
        .join("deployment")
}

/// The forge a change is on (`changes…[].platform`). Declared in the order
/// of the names, so sorting by forge is sorting by [`Forge::as_str`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Forge {
    /// `azure`: an Azure DevOps pull request.
    Azure,
    /// `github`: a GitHub pull request.
    GitHub,
    /// `gitlab`: a GitLab merge request.
    GitLab,
}

impl Forge {
    /// The name the record writes.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Azure => "azure",
            Self::GitHub => "github",
            Self::GitLab => "gitlab",
        }
    }

    /// The forge *name* names (exactly as written), or `None`.
    #[must_use]
    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "azure" => Some(Self::Azure),
            "github" => Some(Self::GitHub),
            "gitlab" => Some(Self::GitLab),
            _ => None,
        }
    }
}

/// A pull or merge request that holds a binding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Change {
    /// Its forge.
    pub forge: Forge,
    /// The pull request number or the merge request IID, at least 1.
    pub number: u64,
    /// Its URL.
    pub url: String,
    /// The rule's `metadata.version` it last deployed to the tenant, at
    /// least 1: in the deployment record only; the name-keyed records have
    /// none.
    pub version: Option<u64>,
    /// When it last deployed to the tenant (ISO-8601).
    pub recorded_at: String,
    /// Whether it merged into the default branch (set by the fold).
    pub merged: bool,
}

impl Change {
    /// The sort key: forge name, then number.
    fn key(&self) -> (Forge, u64) {
        (self.forge, self.number)
    }
}

/// The list of changes at *at* (a place in the file, for messages), read
/// from *value*: a non-empty array of objects with the spec's keys, sorted
/// by forge and number with no repeats.
fn parse_changes_at(
    path: &Path,
    at: &str,
    value: &Value,
    with_version: bool,
) -> Result<Vec<Change>, StateError> {
    let Value::Array(items) = value else {
        return Err(StateError::shape(
            path,
            &format!("{at} is {}, not a list", json_kind(value)),
        ));
    };
    if items.is_empty() {
        return Err(StateError::shape(path, &format!("{at} is an empty list")));
    }
    let mut list: Vec<Change> = Vec::with_capacity(items.len());
    for (index, item) in items.iter().enumerate() {
        let change = parse_change(path, &format!("{at}[{index}]"), item, with_version)?;
        if let Some(last) = list.last()
            && last.key() >= change.key()
        {
            let problem = if last.key() == change.key() {
                "repeats a change"
            } else {
                "is out of order (sorted by platform, then number)"
            };
            return Err(StateError::shape(path, &format!("{at}[{index}] {problem}")));
        }
        list.push(change);
    }
    Ok(list)
}

fn parse_change(
    path: &Path,
    at: &str,
    item: &Value,
    with_version: bool,
) -> Result<Change, StateError> {
    let Value::Object(object) = item else {
        return Err(StateError::shape(
            path,
            &format!("{at} is {}, not an object", json_kind(item)),
        ));
    };
    for key in object.keys() {
        if !(CHANGE_KEYS.contains(&key.as_str()) || (with_version && key == "version")) {
            return Err(StateError::shape(
                path,
                &format!("{at} has the unknown key {key:?}"),
            ));
        }
    }
    let text = |key: &str| -> Result<String, StateError> {
        match object.get(key) {
            Some(Value::String(text)) if !text.is_empty() => Ok(text.clone()),
            Some(other) => Err(StateError::shape(
                path,
                &format!("{at}.{key} is {}, not a non-empty string", json_kind(other)),
            )),
            None => Err(StateError::shape(path, &format!("{at} has no {key}"))),
        }
    };
    let count = |key: &str| -> Result<u64, StateError> {
        match object.get(key) {
            Some(value) => value.as_u64().filter(|n| *n >= 1).ok_or_else(|| {
                StateError::shape(path, &format!("{at}.{key} is not an integer of at least 1"))
            }),
            None => Err(StateError::shape(path, &format!("{at} has no {key}"))),
        }
    };
    let name = text("platform")?;
    let forge = Forge::parse(&name).ok_or_else(|| {
        StateError::shape(
            path,
            &format!("{at}.platform {name:?} is not github, gitlab or azure"),
        )
    })?;
    let merged = match object.get("merged") {
        None => false,
        Some(Value::Bool(true)) => true,
        Some(_) => {
            return Err(StateError::shape(
                path,
                &format!("{at}.merged is only written as true"),
            ));
        }
    };
    Ok(Change {
        forge,
        number: count("number")?,
        url: text("url")?,
        version: if with_version {
            Some(count("version")?)
        } else {
            None
        },
        recorded_at: text("recorded_at")?,
        merged,
    })
}

/// The changes *value* lists: a non-empty array of objects with exactly the
/// spec's keys (`version` only when *with_version*), sorted by forge and
/// number with no repeats.
///
/// # Errors
///
/// `deployment_state_shape` naming *path*, for any part out of shape.
pub fn parse_changes(
    path: &Path,
    value: &Value,
    with_version: bool,
) -> Result<Vec<Change>, StateError> {
    parse_changes_at(path, "changes", value, with_version)
}

/// *list* as the file writes it (`with_version` as [`parse_changes`]).
#[must_use]
pub fn render_changes(list: &[Change], with_version: bool) -> Value {
    Value::Array(
        list.iter()
            .map(|change| {
                let mut object = Map::new();
                object.insert("platform".into(), change.forge.as_str().into());
                object.insert("number".into(), change.number.into());
                object.insert("url".into(), change.url.clone().into());
                if with_version && let Some(version) = change.version {
                    object.insert("version".into(), version.into());
                }
                object.insert("recorded_at".into(), change.recorded_at.clone().into());
                if change.merged {
                    object.insert("merged".into(), true.into());
                }
                Value::Object(object)
            })
            .collect(),
    )
}

/// *change* as a record's reader requires it: a number of at least 1, a
/// non-empty `url` and `recorded_at`, and, with *with_version* (the
/// deployment record's), a version of at least 1; without it (the name-keyed
/// records'), no version at all.
fn check_change(
    path: &Path,
    at: &str,
    change: &Change,
    with_version: bool,
) -> Result<(), StateError> {
    if change.number < 1 {
        return Err(StateError::shape(
            path,
            &format!("{at}.number is not an integer of at least 1"),
        ));
    }
    if with_version {
        match change.version {
            Some(version) if version >= 1 => {}
            _ => {
                return Err(StateError::shape(
                    path,
                    &format!("{at}.version is not an integer of at least 1"),
                ));
            }
        }
    } else if change.version.is_some() {
        return Err(StateError::shape(
            path,
            &format!("{at} has a version, which this record's changes do not have"),
        ));
    }
    for (key, text) in [("url", &change.url), ("recorded_at", &change.recorded_at)] {
        if text.is_empty() {
            return Err(StateError::shape(
                path,
                &format!("{at}.{key} is not a non-empty string"),
            ));
        }
    }
    Ok(())
}

/// A list of changes as the reader requires it: non-empty, each change well
/// formed ([`check_change`], *with_version* as there), sorted by forge and
/// number with no repeats.
fn check_change_list(
    path: &Path,
    at: &str,
    list: &[Change],
    with_version: bool,
) -> Result<(), StateError> {
    if list.is_empty() {
        return Err(StateError::shape(path, &format!("{at} is an empty list")));
    }
    for (index, change) in list.iter().enumerate() {
        check_change(path, &format!("{at}[{index}]"), change, with_version)?;
        if index > 0 && list[index - 1].key() >= change.key() {
            let problem = if list[index - 1].key() == change.key() {
                "repeats a change"
            } else {
                "is out of order (sorted by platform, then number)"
            };
            return Err(StateError::shape(path, &format!("{at}[{index}] {problem}")));
        }
    }
    Ok(())
}

/// Adds *change* to *list*, keeping it sorted. A change already there (same
/// forge and number) takes *change*'s `url`, `version` and `recorded_at`, and
/// stays merged if either was.
pub fn add(list: &mut Vec<Change>, change: Change) {
    match list.binary_search_by_key(&change.key(), Change::key) {
        Ok(at) => {
            let held = &mut list[at];
            held.url = change.url;
            held.version = change.version;
            held.recorded_at = change.recorded_at;
            held.merged |= change.merged;
        }
        Err(at) => list.insert(at, change),
    }
}

/// The sorted union of *a* and *b*. A change in both is the newer: the
/// higher `version`, then the later `recorded_at` (compared as instants, so
/// `Z` and `+00:00` agree; text that is not RFC 3339 falls back to a text
/// comparison), then the later text and the greater `url`, so the union of
/// the same two sides is the same in either order; it is merged if either
/// side has it merged.
#[must_use]
pub fn union(a: &[Change], b: &[Change]) -> Vec<Change> {
    let mut out: Vec<Change> = a.to_vec();
    for change in b {
        match out.binary_search_by_key(&change.key(), Change::key) {
            Ok(at) => {
                let held = &mut out[at];
                let merged = held.merged || change.merged;
                let newer = change
                    .version
                    .cmp(&held.version)
                    .then_with(|| compare_instants(&change.recorded_at, &held.recorded_at))
                    // A total order, so the union does not depend on which
                    // side came first (the record replay commutes).
                    .then_with(|| change.recorded_at.cmp(&held.recorded_at))
                    .then_with(|| change.url.cmp(&held.url))
                    == Ordering::Greater;
                if newer {
                    *held = change.clone();
                }
                held.merged = merged;
            }
            Err(at) => out.insert(at, change.clone()),
        }
    }
    out
}

/// *a* against *b* as instants; as text when either is not RFC 3339.
pub(super) fn compare_instants(a: &str, b: &str) -> Ordering {
    match (a.parse::<Timestamp>(), b.parse::<Timestamp>()) {
        (Ok(a), Ok(b)) => a.cmp(&b),
        _ => a.cmp(b),
    }
}

/// One rule's inflight id record.
#[derive(Clone, Debug, PartialEq)]
pub struct DeploymentRecord {
    /// The file.
    pub path: PathBuf,
    /// The rule's canonical UUID.
    pub object_uuid: String,
    /// Each platform's tenants and their ids (a derived address, for a
    /// platform that keeps no id).
    pub platforms: IndexMap<String, IndexMap<String, String>>,
    /// Each tenant's Sysdig binding in the object form, by tenant, as the
    /// shard keeps it ([`Shard::sysdig`]).
    pub sysdig: Map<String, Value>,
    /// The changes that hold each binding: the same platforms and tenants as
    /// `platforms`.
    pub changes: IndexMap<String, IndexMap<String, Vec<Change>>>,
    /// Bindings the fold took out of the shard, by platform and tenant,
    /// sorted by id: a bare id, or a Sysdig object.
    pub displaced: IndexMap<String, IndexMap<String, Vec<Value>>>,
    /// Bindings found in conflict, in the same form.
    pub duplicates: IndexMap<String, IndexMap<String, Vec<Value>>>,
    /// The policies that a Sysdig rule was put in and that the binding which
    /// now names the rule does not, by platform and tenant (#4780): a run
    /// that could not write the shard put them in, or the entry that named
    /// them went. Each entry is a binding of the rule's id and name, with
    /// those policies alone. The next production run records them in the
    /// shard, or takes the rule out.
    pub joined: IndexMap<String, IndexMap<String, Vec<Value>>>,
    /// Root keys this version does not read, kept as written.
    pub extra: Map<String, Value>,
    /// Whether the file exists.
    pub exists: bool,
}

/// How a platform's binding is read.
enum Kind {
    /// The shard's binding: a vendor id.
    Stored,
    /// The address deploy derives: any non-blank string.
    Derived,
}

/// How the record reads *platform*, or `deployment_state_platform` when it
/// is not one of the built-in platforms.
fn kind_of(path: &Path, platform: &str) -> Result<Kind, StateError> {
    if !opentide_schema::platforms::is_builtin(platform) {
        return Err(StateError::new(
            "deployment_state_platform",
            format!(
                "{} names platform {platform:?}, which is not a platform an inflight id record takes",
                path.display()
            ),
        ));
    }
    Ok(if stores_ids(platform) {
        Kind::Stored
    } else {
        Kind::Derived
    })
}

/// A bare id's id, or a Sysdig object's, checked as a binding of *platform*;
/// and the value as the record keeps it.
fn read_binding(
    path: &Path,
    at: &str,
    platform: &str,
    value: &Value,
) -> Result<(String, Value), StateError> {
    let kind = kind_of(path, platform)?;
    if platform == sysdig::PLATFORM {
        let (id, recorded) = sysdig::read(value)
            .map_err(|problem| StateError::shape(path, &format!("{at} {problem}")))?;
        normalise_external_id(platform, &ExternalId::Text(id.clone()))
            .map_err(|error| StateError::shape(path, &format!("{at}: {}", error.message)))?;
        let object = sysdig::object(&id, &recorded);
        return Ok((id, object));
    }
    let Value::String(id) = value else {
        return Err(StateError::shape(
            path,
            &format!("{at} is {}, not a string", json_kind(value)),
        ));
    };
    match kind {
        Kind::Stored => {
            normalise_external_id(platform, &ExternalId::Text(id.clone()))
                .map_err(|error| StateError::shape(path, &format!("{at}: {}", error.message)))?;
        }
        Kind::Derived => {
            if id.trim().is_empty() {
                return Err(StateError::shape(path, &format!("{at} is a blank address")));
            }
        }
    }
    Ok((id.clone(), value.clone()))
}

/// The tenant names of a platform map, which must be trimmed and not empty.
fn tenant_name_problem(path: &Path, platform: &str, tenant: &str) -> Option<StateError> {
    if tenant.trim().is_empty() {
        return Some(StateError::shape(
            path,
            &format!("{platform} has an empty tenant name"),
        ));
    }
    (tenant != tenant.trim()).then(|| {
        StateError::shape(
            path,
            &format!(
                "{platform} tenant {tenant:?} has surrounding whitespace; the key must be the tenant name exactly ({:?})",
                tenant.trim()
            ),
        )
    })
}

/// A platform's name and its tenants, as a section holds them.
type Platform<'a> = (&'a String, &'a Map<String, Value>);

/// A section of platform to tenant to something, as an object of objects;
/// each platform checked against the record's platforms first.
fn section<'a>(path: &Path, name: &str, value: &'a Value) -> Result<Vec<Platform<'a>>, StateError> {
    let Value::Object(platforms) = value else {
        return Err(StateError::shape(
            path,
            &format!("{name} is {}, not an object", json_kind(value)),
        ));
    };
    let mut out = Vec::new();
    for (platform, tenants) in platforms {
        kind_of(path, platform)?;
        let Value::Object(tenants) = tenants else {
            return Err(StateError::shape(
                path,
                &format!("{name}.{platform} is {}, not an object", json_kind(tenants)),
            ));
        };
        out.push((platform, tenants));
    }
    Ok(out)
}

/// A platform that `displaced`, `duplicates` or `joined` may name: any for
/// `duplicates` (a platform that keeps no id lists the derived addresses a
/// later run replaced), for `displaced` only one that keeps a vendor id, and
/// for `joined` only Sysdig, whose rules are in policies.
fn check_keeps_ids(path: &Path, name: &str, platform: &str) -> Result<(), StateError> {
    kind_of(path, platform)?;
    if name == JOINED {
        return if platform == sysdig::PLATFORM {
            Ok(())
        } else {
            Err(StateError::shape(
                path,
                &format!("{name}.{platform} names a platform whose rules join no policy"),
            ))
        };
    }
    // A derived address a later run replaced goes to `duplicates`
    // (deployment-state 1.25); nothing is displaced on a platform that keeps
    // no id, since the fold only removes its bindings.
    if stores_ids(platform) || name == "duplicates" {
        return Ok(());
    }
    Err(StateError::shape(
        path,
        &format!("{name}.{platform} names a platform that keeps no id"),
    ))
}

/// One tenant's list of `displaced`, `duplicates` or `joined`: non-empty, each
/// a binding of *platform*, sorted by id with no repeats; the bindings as the
/// record keeps them.
fn read_binding_list(
    path: &Path,
    name: &str,
    platform: &str,
    tenant: &str,
    items: &[Value],
) -> Result<Vec<Value>, StateError> {
    if let Some(error) = tenant_name_problem(path, &format!("{name}.{platform}"), tenant) {
        return Err(error);
    }
    let at = format!("{name}.{platform}.{tenant}");
    if items.is_empty() {
        return Err(StateError::shape(path, &format!("{at} is an empty list")));
    }
    let mut bindings: Vec<Value> = Vec::with_capacity(items.len());
    let mut last: Option<String> = None;
    for (index, item) in items.iter().enumerate() {
        let (id, kept) = read_binding(path, &format!("{at}[{index}]"), platform, item)?;
        if let Some(last) = &last
            && *last >= id
        {
            let problem = if *last == id {
                "repeats an id"
            } else {
                "is out of order (sorted by id)"
            };
            return Err(StateError::shape(path, &format!("{at}[{index}] {problem}")));
        }
        last = Some(id);
        if name == JOINED
            && kept
                .get("policies")
                .and_then(Value::as_array)
                .is_none_or(Vec::is_empty)
        {
            return Err(StateError::shape(
                path,
                &format!("{at}[{index}] names no policy"),
            ));
        }
        bindings.push(kept);
    }
    Ok(bindings)
}

/// A derived address is either bound or listed under `duplicates` to be
/// deleted, never both (deployment-state 1.25): the staging cleanup would
/// delete the copy the record still binds.
fn check_derived_duplicates(
    path: &Path,
    platforms: &IndexMap<String, IndexMap<String, String>>,
    duplicates: &IndexMap<String, IndexMap<String, Vec<Value>>>,
) -> Result<(), StateError> {
    for (platform, tenants) in duplicates {
        if stores_ids(platform) {
            continue;
        }
        for (tenant, list) in tenants {
            let bound = platforms.get(platform).and_then(|bound| bound.get(tenant));
            if bound.is_some_and(|bound| list.iter().any(|item| item.as_str() == Some(bound))) {
                return Err(StateError::shape(
                    path,
                    &format!(
                        "duplicates.{platform}.{tenant} lists the address the record binds there"
                    ),
                ));
            }
        }
    }
    Ok(())
}

/// `displaced`, `duplicates` or `joined`: platform to tenant to a non-empty list of
/// bindings of that platform, sorted by id; no empty object at any level.
fn read_bindings_section(
    path: &Path,
    name: &str,
    value: &Value,
) -> Result<IndexMap<String, IndexMap<String, Vec<Value>>>, StateError> {
    let mut out: IndexMap<String, IndexMap<String, Vec<Value>>> = IndexMap::new();
    let platforms = section(path, name, value)?;
    if platforms.is_empty() {
        return Err(StateError::shape(
            path,
            &format!("{name} is an empty object"),
        ));
    }
    for (platform, tenants) in platforms {
        check_keeps_ids(path, name, platform)?;
        if tenants.is_empty() {
            return Err(StateError::shape(
                path,
                &format!("{name}.{platform} is an empty object"),
            ));
        }
        let mut by_tenant: IndexMap<String, Vec<Value>> = IndexMap::new();
        for (tenant, list) in tenants {
            let Value::Array(items) = list else {
                return Err(StateError::shape(
                    path,
                    &format!(
                        "{name}.{platform}.{tenant} is {}, not a list",
                        json_kind(list)
                    ),
                ));
            };
            by_tenant.insert(
                tenant.clone(),
                read_binding_list(path, name, platform, tenant, items)?,
            );
        }
        out.insert(platform.clone(), by_tenant);
    }
    Ok(out)
}

impl DeploymentRecord {
    /// Reads and checks the record of *object_uuid*. A missing file is an
    /// empty record. Another file in the folder that names the same rule is
    /// `deployment_state_uuid_mismatch`.
    ///
    /// # Errors
    ///
    /// The record cannot be used ([`StateError::code`] says why).
    // unproved(pending #5279): an empty record only where the rule's file is not there
    pub fn load(
        fs: &dyn FileSystem,
        workspace: &Path,
        object_uuid: &str,
    ) -> Result<Self, StateError> {
        let (canonical, name) = shard_name(object_uuid).ok_or_else(|| not_a_uuid(object_uuid))?;
        let dir = record_dir(workspace);
        let path = dir.join(&name);
        let entries = shard_entries(fs, &dir);
        let mut variants: Vec<&str> = entries
            .iter()
            .filter(|entry| {
                **entry != name && self::canonical(json_stem(entry)).as_deref() == Some(&canonical)
            })
            .map(String::as_str)
            .collect();
        if !variants.is_empty() {
            variants.sort_unstable();
            return Err(StateError::new(
                "deployment_state_uuid_mismatch",
                format!(
                    "{} holds {} for rule {canonical}; the only valid name is {name}. Merge the \
                     bindings into that file and delete the others",
                    dir.display(),
                    variants.join(", ")
                ),
            ));
        }
        if entries.contains(&name) && fs.is_file(&path) {
            let read = Self::from_file(fs, &path, Some(&canonical));
            if read.is_ok() || !gone(fs, &path) {
                return read;
            }
        }
        // As a shard: absent only when nothing is there.
        surely_absent(fs, &dir, &path)?;
        Ok(Self {
            path,
            object_uuid: canonical,
            platforms: IndexMap::new(),
            sysdig: Map::new(),
            changes: IndexMap::new(),
            displaced: IndexMap::new(),
            duplicates: IndexMap::new(),
            joined: IndexMap::new(),
            extra: Map::new(),
            exists: false,
        })
    }

    /// Parses one record file.
    ///
    /// # Errors
    ///
    /// The file cannot be used ([`StateError::code`] says why).
    pub fn from_file(
        fs: &dyn FileSystem,
        path: &Path,
        expected: Option<&str>,
    ) -> Result<Self, StateError> {
        let stem = shard_stem(path, expected)?;
        let text = fs
            .read(path)
            .map_err(|error| error.to_string())
            .and_then(|bytes| String::from_utf8(bytes).map_err(|error| error.to_string()))
            .map_err(|error| {
                StateError::shape(path, &format!("cannot be read as JSON: {error}"))
            })?;
        let payload: Value = serde_json::from_str(&text).map_err(|error| {
            StateError::shape(path, &format!("cannot be read as JSON: {error}"))
        })?;
        let Value::Object(payload) = payload else {
            return Err(StateError::shape(path, "is not a JSON object"));
        };
        let schema = payload.get("schema");
        if schema.and_then(Value::as_str) != Some(DEPLOYMENT_SCHEMA) {
            let shown = schema.map_or_else(|| "null".to_owned(), Value::to_string);
            return Err(StateError::shape(
                path,
                &format!("has schema {shown}, expected {DEPLOYMENT_SCHEMA:?}"),
            ));
        }
        let Some(object_uuid) = payload.get("object_uuid").and_then(Value::as_str) else {
            return Err(StateError::shape(path, "has no string object_uuid"));
        };
        if object_uuid != stem {
            return Err(StateError::new(
                "deployment_state_uuid_mismatch",
                format!(
                    "{} records object_uuid {object_uuid:?}, but its file name is {stem:?}",
                    path.display()
                ),
            ));
        }
        // A platform outside the record's, in any section, comes first.
        for name in ["platforms", "changes", "displaced", "duplicates", JOINED] {
            if let Some(value) = payload.get(name) {
                section(path, name, value)?;
            }
        }
        let Some(Value::Object(raw)) = payload.get("platforms") else {
            return Err(StateError::shape(path, "has no platforms object"));
        };
        let mut sysdig = Map::new();
        let platforms = read_platforms(path, &text, raw, &mut sysdig)?;
        let Some(changes) = payload.get("changes") else {
            return Err(StateError::shape(path, "has no changes object"));
        };
        let changes = read_changes(path, changes)?;
        check_same_keys(path, &platforms, &changes)?;
        let displaced = match payload.get("displaced") {
            Some(value) => read_bindings_section(path, "displaced", value)?,
            None => IndexMap::new(),
        };
        let duplicates = match payload.get("duplicates") {
            Some(value) => read_bindings_section(path, "duplicates", value)?,
            None => IndexMap::new(),
        };
        let joined = match payload.get(JOINED) {
            Some(value) => read_bindings_section(path, JOINED, value)?,
            None => IndexMap::new(),
        };
        check_derived_duplicates(path, &platforms, &duplicates)?;
        if platforms.is_empty()
            && displaced.is_empty()
            && duplicates.is_empty()
            && joined.is_empty()
        {
            return Err(StateError::shape(
                path,
                "holds no binding, displaced or duplicate id, or joined policy: a record with \
                 none is deleted",
            ));
        }
        let extra = payload
            .iter()
            .filter(|(key, _)| !ROOT_KEYS.contains(&key.as_str()))
            .map(|(key, value)| (key.clone(), value.clone()))
            .collect();
        Ok(Self {
            path: path.to_path_buf(),
            object_uuid: object_uuid.to_owned(),
            platforms,
            sysdig,
            changes,
            displaced,
            duplicates,
            joined,
            extra,
            exists: true,
        })
    }

    /// The file's text: sorted keys, a two-space indent, one trailing new
    /// line; `displaced`, `duplicates` and `joined` only when they hold
    /// something.
    ///
    /// # Errors
    ///
    /// When the record is one [`load`](Self::load) would refuse
    /// ([`Self::validate`]; `deployment_state_shape` in the message, kind
    /// `InvalidData`), when it holds nothing, when the payload does not
    /// serialise, or when a Sysdig id has no binding object to write.
    pub fn render(&self) -> std::io::Result<String> {
        self.validate().map_err(|error| {
            std::io::Error::new(std::io::ErrorKind::InvalidData, error.to_string())
        })?;
        if self.is_empty() {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!(
                    "deployment_state_shape: {} holds no binding, displaced or duplicate id, or \
                     joined policy: a record with none is deleted",
                    self.path.display()
                ),
            ));
        }
        let mut payload = self.extra.clone();
        payload.insert("schema".into(), DEPLOYMENT_SCHEMA.into());
        payload.insert("object_uuid".into(), self.object_uuid.clone().into());
        let mut platforms = Map::new();
        for (platform, tenants) in &self.platforms {
            let mut bindings = Map::new();
            for (tenant, id) in tenants {
                bindings.insert(tenant.clone(), self.binding_json(platform, tenant, id)?);
            }
            platforms.insert(platform.clone(), Value::Object(bindings));
        }
        payload.insert("platforms".into(), Value::Object(platforms));
        let mut changes = Map::new();
        for (platform, tenants) in &self.changes {
            let mut by_tenant = Map::new();
            for (tenant, list) in tenants {
                by_tenant.insert(tenant.clone(), render_changes(list, true));
            }
            changes.insert(platform.clone(), Value::Object(by_tenant));
        }
        payload.insert("changes".into(), Value::Object(changes));
        for (name, section) in [
            ("displaced", &self.displaced),
            ("duplicates", &self.duplicates),
            (JOINED, &self.joined),
        ] {
            if section.is_empty() {
                continue;
            }
            let mut out = Map::new();
            for (platform, tenants) in section {
                let mut by_tenant = Map::new();
                for (tenant, list) in tenants {
                    by_tenant.insert(tenant.clone(), Value::Array(list.clone()));
                }
                out.insert(platform.clone(), Value::Object(by_tenant));
            }
            payload.insert(name.into(), Value::Object(out));
        }
        let mut text = pretty_state(&Value::Object(payload))?;
        text.push('\n');
        Ok(text)
    }

    /// Whether what [`render`](Self::render) would write is a record
    /// [`load`](Self::load) takes back as it is: every rule the reader holds a
    /// file to, held to the record in memory. Every writer ([`Self::bind`],
    /// [`Self::bind_sysdig`], the `set_` methods, [`Self::save`]) goes through
    /// it, so a record that cannot be read back is never written.
    ///
    /// # Errors
    ///
    /// `deployment_state_shape` (`deployment_state_platform` for a platform
    /// the record does not take) naming the part out of shape.
    pub fn validate(&self) -> Result<(), StateError> {
        let path = &self.path;
        for (platform, tenants) in &self.platforms {
            kind_of(path, platform)?;
            if tenants.is_empty() {
                return Err(StateError::shape(
                    path,
                    &format!("platforms.{platform} has no tenant"),
                ));
            }
            for (tenant, id) in tenants {
                if let Some(error) =
                    tenant_name_problem(path, &format!("platforms.{platform}"), tenant)
                {
                    return Err(error);
                }
                let at = format!("platforms.{platform}.{tenant}");
                let value = self
                    .binding_json(platform, tenant, id)
                    .map_err(|error| StateError::shape(path, &format!("{at}: {error}")))?;
                let (read, _) = read_binding(path, &at, platform, &value)?;
                if stores_ids(platform) {
                    let stored = normalise_external_id(platform, &ExternalId::Text(read.clone()))
                        .map_err(|error| {
                        StateError::shape(path, &format!("{at}: {}", error.message))
                    })?;
                    if stored != *id {
                        return Err(StateError::shape(
                            path,
                            &format!("{at} is not in its stored form ({stored:?})"),
                        ));
                    }
                }
            }
        }
        for (platform, tenants) in &self.changes {
            kind_of(path, platform)?;
            if tenants.is_empty() {
                return Err(StateError::shape(
                    path,
                    &format!("changes.{platform} has no tenant"),
                ));
            }
            for (tenant, list) in tenants {
                if let Some(error) =
                    tenant_name_problem(path, &format!("changes.{platform}"), tenant)
                {
                    return Err(error);
                }
                check_change_list(path, &format!("changes.{platform}.{tenant}"), list, true)?;
            }
        }
        check_same_keys(path, &self.platforms, &self.changes)?;
        check_derived_duplicates(path, &self.platforms, &self.duplicates)?;
        for (name, held) in [
            ("displaced", &self.displaced),
            ("duplicates", &self.duplicates),
            (JOINED, &self.joined),
        ] {
            for (platform, tenants) in held {
                check_keeps_ids(path, name, platform)?;
                if tenants.is_empty() {
                    return Err(StateError::shape(
                        path,
                        &format!("{name}.{platform} is an empty object"),
                    ));
                }
                for (tenant, list) in tenants {
                    let kept = read_binding_list(path, name, platform, tenant, list)?;
                    if kept != *list {
                        return Err(StateError::shape(
                            path,
                            &format!(
                                "{name}.{platform}.{tenant} is not in the form the record keeps"
                            ),
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    /// Sets the bindings the fold took out of *platform*'s *tenant*: a bare
    /// id each, or a Sysdig object; sorted by id with no repeats. An empty
    /// list clears the tenant (and then an empty platform).
    ///
    /// # Errors
    ///
    /// *platform* keeps no id (`deployment_state_shape`), is not one the
    /// record takes (`deployment_state_platform`), or *bindings* are out of
    /// shape; the record is left as it was.
    pub fn set_displaced(
        &mut self,
        platform: &str,
        tenant: &str,
        bindings: Vec<Value>,
    ) -> Result<(), StateError> {
        Self::set_bindings(
            &self.path,
            &mut self.displaced,
            "displaced",
            platform,
            tenant,
            bindings,
        )
    }

    /// Sets the bindings found in conflict on *platform*'s *tenant*, as
    /// [`Self::set_displaced`] does.
    ///
    /// # Errors
    ///
    /// As [`Self::set_displaced`].
    pub fn set_duplicates(
        &mut self,
        platform: &str,
        tenant: &str,
        bindings: Vec<Value>,
    ) -> Result<(), StateError> {
        Self::set_bindings(
            &self.path,
            &mut self.duplicates,
            "duplicates",
            platform,
            tenant,
            bindings,
        )
    }

    /// Sets the policies the Sysdig rules of *tenant* were put in beside the
    /// shard ([`Self::joined`]), as [`Self::set_displaced`] does.
    ///
    /// # Errors
    ///
    /// *tenant* is empty, or *bindings* are out of shape
    /// (`deployment_state_shape`); the record is left as it was.
    pub fn set_joined(&mut self, tenant: &str, bindings: Vec<Value>) -> Result<(), StateError> {
        Self::set_bindings(
            &self.path,
            &mut self.joined,
            JOINED,
            sysdig::PLATFORM,
            tenant,
            bindings,
        )
    }

    /// Everything the record says of the Sysdig rules of *tenant*, each by id
    /// with what is recorded of it: the binding, then `displaced`,
    /// `duplicates` and `joined`.
    #[must_use]
    pub fn sysdig_known(&self, tenant: &str) -> Vec<(String, sysdig::Recorded)> {
        let bound = self
            .sysdig_binding(tenant)
            .map(|binding| (binding.id, binding.recorded));
        let listed = [&self.displaced, &self.duplicates, &self.joined]
            .into_iter()
            .filter_map(|section| section.get(sysdig::PLATFORM)?.get(tenant_key(tenant)))
            .flatten()
            .filter_map(|entry| sysdig::read(entry).ok());
        bound.into_iter().chain(listed).collect()
    }

    /// Keeps under `joined` the policies *recorded* names for the Sysdig rule
    /// *id* that no binding of *shard* for that rule does, when an entry of
    /// *tenant* that named them goes while the rule stays on the tenant
    /// (#4780): the next run that persists state counts them, and takes the
    /// rule out of those it no longer wants. A tuning is in no policy.
    ///
    /// # Errors
    ///
    /// As [`Self::set_joined`].
    pub fn keep_joined(
        &mut self,
        tenant: &str,
        (id, recorded): (&str, &sysdig::Recorded),
        shard: &Map<String, Value>,
    ) -> Result<(), StateError> {
        let named: Vec<i64> = shard
            .values()
            .filter_map(|bound| sysdig::read(bound).ok())
            .filter(|(bound, _)| bound == id)
            .flat_map(|(_, bound)| bound.policies)
            .collect();
        let mut entries: Vec<(String, sysdig::Recorded)> = self
            .joined
            .get(sysdig::PLATFORM)
            .and_then(|tenants| tenants.get(tenant_key(tenant)))
            .into_iter()
            .flatten()
            .filter_map(|entry| sysdig::read(entry).ok())
            .collect();
        let at = entries.binary_search_by(|(held, _)| held.as_str().cmp(id));
        let held = at.map_or(&[][..], |at| entries[at].1.policies.as_slice());
        let beside: Vec<i64> = (recorded.policies.iter().copied())
            .filter(|policy| !named.contains(policy) && !held.contains(policy))
            .collect();
        if recorded.tuning || beside.is_empty() {
            return Ok(());
        }
        let policies = held.iter().copied().chain(beside).collect::<Vec<i64>>();
        let entry = (
            id.to_owned(),
            sysdig::Recorded::new(recorded.name.clone(), policies),
        );
        match at {
            Ok(at) => entries[at] = entry,
            Err(at) => entries.insert(at, entry),
        }
        let entries = (entries.iter())
            .map(|(id, recorded)| sysdig::object(id, recorded))
            .collect();
        self.set_joined(tenant, entries)
    }

    /// Whether the record binds or lists the Sysdig rule *id*, on any tenant,
    /// or as the rule a binding still replaces.
    #[must_use]
    pub fn names_sysdig(&self, id: &str) -> bool {
        let lists = [&self.displaced, &self.duplicates];
        (self.sysdig.values()).any(|bound| sysdig::names(bound, id))
            || lists
                .into_iter()
                .filter_map(|section| section.get(sysdig::PLATFORM))
                .flat_map(IndexMap::values)
                .flatten()
                .any(|entry| sysdig::names(entry, id))
    }

    /// Settles what the record says on *tenant* of the policies of the Sysdig
    /// rule *id*, once production deployed it whole and left it in *policies*
    /// alone: its `joined` entry goes, and the binding and the lists name none
    /// of the others any more. Whether that changed anything.
    ///
    /// # Errors
    ///
    /// As [`Self::set_joined`].
    pub fn settle_sysdig(
        &mut self,
        tenant: &str,
        id: &str,
        policies: &[i64],
    ) -> Result<bool, StateError> {
        let tenant = tenant_key(tenant);
        let mut changed = false;
        let mut cut = |entry: &mut Value| {
            if entry.get("id").and_then(Value::as_str) != Some(id) {
                return;
            }
            if let Some(held) = entry.get_mut("policies").and_then(Value::as_array_mut) {
                let before = held.len();
                held.retain(|held| held.as_i64().is_some_and(|held| policies.contains(&held)));
                changed |= held.len() != before;
            }
        };
        self.sysdig.get_mut(tenant).into_iter().for_each(&mut cut);
        for section in [&mut self.displaced, &mut self.duplicates] {
            let list = (section.get_mut(sysdig::PLATFORM)).and_then(|held| held.get_mut(tenant));
            list.into_iter().flatten().for_each(&mut cut);
        }
        let joined = (self.joined.get(sysdig::PLATFORM))
            .and_then(|held| held.get(tenant))
            .cloned()
            .unwrap_or_default();
        let left: Vec<Value> = (joined.iter())
            .filter(|entry| entry.get("id").and_then(Value::as_str) != Some(id))
            .cloned()
            .collect();
        if left.len() != joined.len() {
            self.set_joined(tenant, left)?;
            changed = true;
        }
        Ok(changed)
    }

    fn set_bindings(
        path: &Path,
        held: &mut IndexMap<String, IndexMap<String, Vec<Value>>>,
        name: &str,
        platform: &str,
        tenant: &str,
        bindings: Vec<Value>,
    ) -> Result<(), StateError> {
        check_keeps_ids(path, name, platform)?;
        let tenant = tenant_key(tenant);
        if bindings.is_empty() {
            if let Some(tenants) = held.get_mut(platform) {
                tenants.shift_remove(tenant);
                if tenants.is_empty() {
                    held.shift_remove(platform);
                }
            }
            return Ok(());
        }
        let kept = read_binding_list(path, name, platform, tenant, &bindings)?;
        if kept != bindings {
            return Err(StateError::shape(
                path,
                &format!("{name}.{platform}.{tenant} is not in the form the record keeps"),
            ));
        }
        held.entry(platform.to_owned())
            .or_default()
            .insert(tenant.to_owned(), kept);
        Ok(())
    }

    /// The tenant's binding as the file writes it (as `Shard::binding_json`).
    pub(super) fn binding_json(
        &self,
        platform: &str,
        tenant: &str,
        id: &str,
    ) -> std::io::Result<Value> {
        if platform != sysdig::PLATFORM {
            return Ok(Value::String(id.to_owned()));
        }
        match self.sysdig.get(tenant) {
            Some(value) if matches!(sysdig::read(value), Ok((held, _)) if held == id) => {
                Ok(value.clone())
            }
            _ => Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!(
                    "the {} binding for tenant {tenant:?} (rule {id}) has no name or policies \
                     to write: a Sysdig binding is an object",
                    sysdig::PLATFORM
                ),
            )),
        }
    }

    /// The id (or derived address) recorded for *platform* and *tenant*.
    #[must_use]
    pub fn get(&self, platform: &str, tenant: &str) -> Option<&str> {
        self.platforms
            .get(platform)?
            .get(tenant_key(tenant))
            .map(String::as_str)
    }

    /// The changes that hold the binding of *platform* and *tenant*.
    #[must_use]
    pub fn changes_of(&self, platform: &str, tenant: &str) -> &[Change] {
        self.changes
            .get(platform)
            .and_then(|tenants| tenants.get(tenant_key(tenant)))
            .map_or(&[], Vec::as_slice)
    }

    /// The binding of *tenant* on *platform*, when it is an id the platform
    /// gave or the address of a platform that keeps none. `None` for a
    /// HarfangLab binding that is the rule's own UUID: a Sigma rule's address,
    /// never a YARA file's id ([`Self::sigma_address`]).
    #[must_use]
    pub fn stored_id(&self, platform: &str, tenant: &str) -> Option<&str> {
        self.get(platform, tenant)
            .filter(|id| platform != HARFANGLAB || *id != self.object_uuid)
    }

    /// The binding of *tenant* on *platform*, when it is the address of a
    /// HarfangLab Sigma rule: the rule's own UUID, which the tenant's list of
    /// YARA files never holds (harfanglab-1.0, "Pull-request staging").
    #[must_use]
    pub fn sigma_address(&self, platform: &str, tenant: &str) -> Option<&str> {
        self.get(platform, tenant)
            .filter(|id| platform == HARFANGLAB && *id == self.object_uuid)
    }

    /// Binds *tenant* of *platform* to *id* (replacing what was there) and
    /// adds *change* to the binding's changes; the id as stored. For a
    /// platform that keeps no id, *id* is the derived address, as text.
    /// Sysdig's object binding goes through [`Self::bind_sysdig`].
    ///
    /// # Errors
    ///
    /// *platform* is not one the record takes, is Sysdig, *tenant* is empty,
    /// or *id* is not in the platform's shape (`deployment_state_platform`
    /// or `deployment_state_shape`); the record is left as it was.
    pub fn bind(
        &mut self,
        platform: &str,
        tenant: &str,
        id: &ExternalId,
        change: Change,
    ) -> Result<String, StateError> {
        let tenant = tenant_key(tenant);
        check_change(
            &self.path,
            &format!("changes.{platform}.{tenant}[0]"),
            &change,
            true,
        )?;
        let stored = match kind_of(&self.path, platform)? {
            Kind::Stored if platform == sysdig::PLATFORM => {
                return Err(StateError::shape(
                    &self.path,
                    "a sysdig binding is an object: bind it with bind_sysdig",
                ));
            }
            Kind::Stored => self.scratch().set(platform, tenant, id)?,
            Kind::Derived => {
                if tenant.is_empty() {
                    return Err(StateError::shape(
                        &self.path,
                        &format!("{platform} has an empty tenant name"),
                    ));
                }
                match id {
                    ExternalId::Text(text) if !text.trim().is_empty() => text.clone(),
                    _ => {
                        return Err(StateError::shape(
                            &self.path,
                            &format!(
                                "the {platform} address for {tenant:?} is not a non-blank string"
                            ),
                        ));
                    }
                }
            }
        };
        self.insert(platform, tenant, stored.clone(), change);
        Ok(stored)
    }

    /// Binds *tenant*'s Sysdig rule as *binding* says (checked as
    /// [`Shard::set_sysdig`] checks it) and adds *change*; the id as stored.
    ///
    /// # Errors
    ///
    /// *tenant* is empty or *binding* is out of shape
    /// (`deployment_state_shape`); the record is left as it was.
    pub fn bind_sysdig(
        &mut self,
        tenant: &str,
        binding: &SysdigBinding,
        change: Change,
    ) -> Result<String, StateError> {
        check_change(
            &self.path,
            &format!("changes.{}.{}[0]", sysdig::PLATFORM, tenant_key(tenant)),
            &change,
            true,
        )?;
        let mut scratch = self.scratch();
        let stored = scratch.set_sysdig(tenant, binding)?;
        let key = tenant_key(tenant);
        if let Some(object) = scratch.sysdig.get(key) {
            self.sysdig.insert(key.to_owned(), object.clone());
        }
        self.insert(sysdig::PLATFORM, key, stored.clone(), change);
        Ok(stored)
    }

    /// An empty shard, for the checks a shard makes of a binding.
    fn scratch(&self) -> Shard {
        Shard {
            path: self.path.clone(),
            object_uuid: self.object_uuid.clone(),
            platforms: IndexMap::new(),
            sysdig: Map::new(),
            extra: Map::new(),
            exists: false,
        }
    }

    /// Records the binding and the change; *tenant* is already trimmed.
    fn insert(&mut self, platform: &str, tenant: &str, id: String, change: Change) {
        self.platforms
            .entry(platform.to_owned())
            .or_default()
            .insert(tenant.to_owned(), id);
        let list = self
            .changes
            .entry(platform.to_owned())
            .or_default()
            .entry(tenant.to_owned())
            .or_default();
        add(list, change);
    }

    /// The tenant's Sysdig binding, whole, as [`Shard::sysdig_binding`]
    /// reads it: `None` when the record holds none.
    ///
    /// [`Shard::sysdig_binding`]: super::shard::Shard::sysdig_binding
    #[must_use]
    pub fn sysdig_binding(&self, tenant: &str) -> Option<sysdig::SysdigBinding> {
        let id = self.get(sysdig::PLATFORM, tenant)?;
        let (held, recorded) = sysdig::read(self.sysdig.get(tenant_key(tenant))?).ok()?;
        (held == id).then(|| sysdig::SysdigBinding::new(held, recorded))
    }

    /// Whether the record's binding of *platform* and *tenant* replaces the
    /// one *shard* holds: a Sysdig binding whose `replaces` is the shard's
    /// id, the rule a run that keeps it created under a new name. A run that
    /// records then sees the record's binding, not the shard's, so its rerun
    /// takes that rule instead of renaming the shard's again. A shard that
    /// binds anything else wins.
    #[must_use]
    pub fn replaces_shards(&self, shard: &Shard, platform: &str, tenant: &str) -> bool {
        platform == sysdig::PLATFORM
            && shard.get(platform, tenant).is_some_and(|bound| {
                self.sysdig_binding(tenant)
                    .and_then(|binding| binding.recorded.replaces)
                    .is_some_and(|replaced| replaced.id == bound)
            })
    }

    /// Removes the binding of *platform* and *tenant* and its changes (and a
    /// Sysdig one's object), then an empty platform map; the id removed.
    pub fn unbind(&mut self, platform: &str, tenant: &str) -> Option<String> {
        let tenant = tenant_key(tenant);
        let tenants = self.platforms.get_mut(platform)?;
        let removed = tenants.shift_remove(tenant)?;
        if tenants.is_empty() {
            self.platforms.shift_remove(platform);
        }
        if let Some(tenants) = self.changes.get_mut(platform) {
            tenants.shift_remove(tenant);
            if tenants.is_empty() {
                self.changes.shift_remove(platform);
            }
        }
        if platform == sysdig::PLATFORM {
            self.sysdig.remove(tenant);
        }
        Some(removed)
    }

    /// Takes *change* off the list of the binding of *platform* and
    /// *tenant*, and the binding with it once no change is left (as
    /// [`Self::unbind`]): a pull or merge request run that leaves its rule
    /// to the shard, or to the other changes the binding lists (sysdig-1.1
    /// 1.28). The id the binding held, `None` when the list held no such
    /// change (the record is left as it was).
    pub fn release(&mut self, platform: &str, tenant: &str, change: &Change) -> Option<String> {
        let key = tenant_key(tenant);
        let id = self.get(platform, key)?.to_owned();
        let list = self.changes.get_mut(platform)?.get_mut(key)?;
        let at = list.binary_search_by_key(&change.key(), Change::key).ok()?;
        list.remove(at);
        if list.is_empty() {
            self.unbind(platform, key);
        }
        Some(id)
    }

    /// Whether the record holds no binding, no displaced id, no duplicate and
    /// no joined policy: such a record is deleted, not written.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.platforms.is_empty()
            && self.displaced.is_empty()
            && self.duplicates.is_empty()
            && self.joined.is_empty()
    }

    /// Writes the record durably through *fs*, or removes the file when it
    /// [`is_empty`](Self::is_empty).
    ///
    /// # Errors
    ///
    /// The record is one [`load`](Self::load) would refuse
    /// ([`Self::validate`]; nothing is written then), or the file cannot be
    /// written or removed.
    pub fn save(&mut self, fs: &dyn WriteFs) -> std::io::Result<()> {
        if self.is_empty() {
            fs.remove_durable(&self.path)?;
            self.exists = false;
            return Ok(());
        }
        fs.write_durable(&self.path, self.render()?.as_bytes())?;
        self.exists = true;
        Ok(())
    }
}

/// The platforms of the record, a stored platform read as a shard reads it.
fn read_platforms(
    path: &Path,
    text: &str,
    raw: &Map<String, Value>,
    objects: &mut Map<String, Value>,
) -> Result<IndexMap<String, IndexMap<String, String>>, StateError> {
    let ordered = ordered_platforms(text).unwrap_or_default();
    let mut platforms: IndexMap<String, IndexMap<String, String>> = IndexMap::new();
    for platform in ordered_keys(&ordered, raw) {
        let Some(tenants) = raw.get(&platform) else {
            continue;
        };
        let kind = kind_of(path, &platform)?;
        let Value::Object(tenants) = tenants else {
            return Err(StateError::shape(
                path,
                &format!("platforms.{platform} is not an object"),
            ));
        };
        let entries = match kind {
            Kind::Stored => {
                read_tenants(path, &platform, tenants, ordered.get(&platform), objects)?
            }
            Kind::Derived => read_derived(path, &platform, tenants, ordered.get(&platform))?,
        };
        if !entries.is_empty() {
            platforms.insert(platform, entries);
        }
    }
    Ok(platforms)
}

/// The id a run sees for the rule *uuid* on *platform* and *tenant*
/// (deployment-state "Who writes it and who reads it"): the shard's binding,
/// else, when the run *records* (a pull or merge request run that does not
/// persist state), the inflight id record's. A run that records sees the
/// record's also where it replaces the shard's
/// ([`DeploymentRecord::replaces_shards`]). Every reader of a binding goes
/// through here (or [`seen_sysdig`]), so none plans from the shard alone what
/// the record binds. A HarfangLab Sigma rule's address is no id
/// ([`DeploymentRecord::stored_id`]).
///
/// # Errors
///
/// The shard does not read, or the run records and the record does not
/// read: a run that records loads it first, so an unreadable record refuses
/// the rule even where the shard binds it.
pub fn seen_id(
    fs: &dyn FileSystem,
    workspace: &Path,
    uuid: &str,
    platform: &str,
    tenant: &str,
    records: bool,
) -> Result<Option<String>, StateError> {
    let record = records
        .then(|| DeploymentRecord::load(fs, workspace, uuid))
        .transpose()?;
    let shard = Shard::load(fs, workspace, uuid)?;
    let replacing = record
        .as_ref()
        .filter(|record| record.replaces_shards(&shard, platform, tenant));
    Ok(replacing
        .and_then(|record| record.get(platform, tenant))
        .or_else(|| shard.get(platform, tenant))
        .or_else(|| record.as_ref()?.stored_id(platform, tenant))
        .map(str::to_owned))
}

/// [`seen_id`] for Sysdig: the whole binding the run sees on *tenant*, the
/// id with what it records (name, policies, a pending replacement).
///
/// # Errors
///
/// As [`seen_id`].
pub fn seen_sysdig(
    fs: &dyn FileSystem,
    workspace: &Path,
    uuid: &str,
    tenant: &str,
    records: bool,
) -> Result<Option<SysdigBinding>, StateError> {
    let record = records
        .then(|| DeploymentRecord::load(fs, workspace, uuid))
        .transpose()?;
    let shard = Shard::load(fs, workspace, uuid)?;
    let replacing = record
        .as_ref()
        .is_some_and(|record| record.replaces_shards(&shard, sysdig::PLATFORM, tenant));
    if !replacing && shard.get(sysdig::PLATFORM, tenant).is_some() {
        return Ok(shard.sysdig_binding(tenant));
    }
    Ok(record.and_then(|record| record.sysdig_binding(tenant)))
}

/// Who binds an id in the inflight id records ([`record_bindings`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RecordOwner {
    /// A record's binding: the rule of that UUID owns it.
    Rule(String),
    /// An id under a record's `displaced` or `duplicates`: `staging_cleanup`
    /// deletes it, so no rule may adopt it, but the one that
    /// [`RecordBinding::listed_by`] names.
    Retiring,
}

/// An id an inflight id record binds ([`record_bindings`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordBinding {
    /// The platform (`sentinel_one`).
    pub platform: String,
    /// The tenant's name, as the record keys it.
    pub tenant: String,
    /// The platform's id.
    pub id: String,
    /// Who binds it.
    pub owner: RecordOwner,
    /// Whether it is a Sysdig binding that names a tuning (its object's
    /// `tuning`, sysdig-1.1, line 591). `false` for a `displaced` or
    /// `duplicates` entry, which is no binding, and on any other platform.
    pub tuning: bool,
    /// The rule whose record lists a Sysdig id under `duplicates` or
    /// `displaced`: a run of that rule may take the id back (deployment-state
    /// 1.39; one that persists state only, when it is [`Self::displaced`]),
    /// or a HarfangLab YARA file's under `duplicates` (#4852).
    /// `None` for any other id, for a Sysdig one whose name the record's
    /// binding there has, and for a file while the record binds another: that
    /// one is the rule's own.
    pub listed_by: Option<String>,
    /// With [`Self::listed_by`], the name of an id listed as a tuning,
    /// which carries no marker: it is taken back by this name.
    pub listed_tuning: Option<String>,
    /// With [`Self::listed_by`], what the list records of a `displaced` id
    /// that is no tuning: the shard it came from proved it the rule's, so it
    /// is taken back by its name with or without the marker (#4702).
    pub displaced_rule: Option<sysdig::Recorded>,
    /// Whether the id is under `displaced`.
    pub displaced: bool,
}

/// Every id the inflight id records of *workspace* bind, in file then
/// binding order, and the file
/// names of the records that could not be used, in name order: when there
/// are any, the ids are not known to be whole. A lookup by marker never
/// adopts an id another rule's record binds (deployment-state, "Adoption":
/// whichever file binds it).
// unproved(pending #5279): every record listed is read, named as unusable, or gone by then
#[must_use]
pub fn record_bindings(fs: &dyn FileSystem, workspace: &Path) -> (Vec<RecordBinding>, Vec<String>) {
    let dir = record_dir(workspace);
    let mut ids = Vec::new();
    let mut unusable = Vec::new();
    let mut names = match fs.read_dir_if_present(&dir) {
        Ok(entries) => shard_names(entries.unwrap_or_default()),
        // One that cannot be listed holds unknown records.
        Err(_) => {
            unusable.push(dir.to_string_lossy().into_owned());
            Vec::new()
        }
    };
    names.sort_unstable();
    for name in names {
        let path = dir.join(&name);
        if !fs.is_file(&path) {
            // A link to nothing is a record nobody can read, not an absent one.
            if fs.kind_if_present(&path).is_err() {
                unusable.push(name);
            }
            continue;
        }
        let Ok(record) = DeploymentRecord::from_file(fs, &path, None) else {
            // One another tenant's delete removed since the listing binds nothing.
            if !gone(fs, &path) {
                unusable.push(name);
            }
            continue;
        };
        for (platform, tenants) in &record.platforms {
            for (tenant, id) in tenants {
                let tuning = platform == sysdig::PLATFORM
                    && record
                        .sysdig
                        .get(tenant)
                        .and_then(|binding| sysdig::read(binding).ok())
                        .is_some_and(|(_, recorded)| recorded.tuning);
                ids.push(RecordBinding {
                    platform: platform.clone(),
                    tenant: tenant.clone(),
                    id: id.clone(),
                    owner: RecordOwner::Rule(record.object_uuid.clone()),
                    tuning,
                    listed_by: None,
                    listed_tuning: None,
                    displaced_rule: None,
                    displaced: false,
                });
            }
        }
        for (held, displaced) in [(&record.displaced, true), (&record.duplicates, false)] {
            for (platform, tenants) in held {
                for (tenant, list) in tenants {
                    for binding in list {
                        let id = binding
                            .as_str()
                            .or_else(|| binding.get("id").and_then(Value::as_str))
                            .unwrap_or_default();
                        if !id.is_empty() {
                            let own = record.sysdig.get(tenant);
                            let name = |of: &Value| of.get("name").cloned();
                            let back = if platform == HARFANGLAB {
                                !displaced
                                    && id != record.object_uuid
                                    && record.stored_id(platform, tenant).is_none()
                            } else {
                                platform == sysdig::PLATFORM
                                    && own.is_none_or(|own| name(own) != name(binding))
                            };
                            let listed = sysdig::read(binding).ok().filter(|_| back);
                            let of_kind = |tuning: bool| {
                                (listed.as_ref())
                                    .map(|(_, listed)| listed)
                                    .filter(|listed| listed.tuning == tuning)
                                    .cloned()
                            };
                            ids.push(RecordBinding {
                                platform: platform.clone(),
                                tenant: tenant.clone(),
                                id: id.to_owned(),
                                owner: RecordOwner::Retiring,
                                tuning: false,
                                listed_by: back.then(|| record.object_uuid.clone()),
                                listed_tuning: of_kind(true).map(|listed| listed.name),
                                displaced_rule: of_kind(false).filter(|_| displaced),
                                displaced,
                            });
                        }
                    }
                }
            }
        }
    }
    (ids, unusable)
}

/// A platform that keeps no id: each tenant's derived address.
fn read_derived(
    path: &Path,
    platform: &str,
    tenants: &Map<String, Value>,
    order: Option<&IndexMap<String, Value>>,
) -> Result<IndexMap<String, String>, StateError> {
    let names: Vec<String> = order.map_or_else(
        || tenants.keys().cloned().collect(),
        |order| order.keys().cloned().collect(),
    );
    let mut entries = IndexMap::new();
    for tenant in names {
        let Some(value) = tenants.get(&tenant) else {
            continue;
        };
        if let Some(error) = tenant_name_problem(path, &format!("platforms.{platform}"), &tenant) {
            return Err(error);
        }
        let (address, _) = read_binding(
            path,
            &format!("platforms.{platform}.{tenant}"),
            platform,
            value,
        )?;
        entries.insert(tenant, address);
    }
    Ok(entries)
}

/// The `changes` section: each tenant's list, read with `version`.
fn read_changes(
    path: &Path,
    value: &Value,
) -> Result<IndexMap<String, IndexMap<String, Vec<Change>>>, StateError> {
    let mut out: IndexMap<String, IndexMap<String, Vec<Change>>> = IndexMap::new();
    for (platform, tenants) in section(path, "changes", value)? {
        let mut by_tenant = IndexMap::new();
        for (tenant, list) in tenants {
            let at = format!("changes.{platform}.{tenant}");
            by_tenant.insert(tenant.clone(), parse_changes_at(path, &at, list, true)?);
        }
        if !by_tenant.is_empty() {
            out.insert(platform.clone(), by_tenant);
        }
    }
    Ok(out)
}

/// `platforms` and `changes` name the same platforms and tenants.
fn check_same_keys(
    path: &Path,
    platforms: &IndexMap<String, IndexMap<String, String>>,
    changes: &IndexMap<String, IndexMap<String, Vec<Change>>>,
) -> Result<(), StateError> {
    for (platform, tenants) in platforms {
        for tenant in tenants.keys() {
            if !changes
                .get(platform)
                .is_some_and(|held| held.contains_key(tenant))
            {
                return Err(StateError::shape(
                    path,
                    &format!("platforms.{platform}.{tenant} has no change that holds it"),
                ));
            }
        }
    }
    for (platform, tenants) in changes {
        for tenant in tenants.keys() {
            if !platforms
                .get(platform)
                .is_some_and(|held| held.contains_key(tenant))
            {
                return Err(StateError::shape(
                    path,
                    &format!("changes.{platform}.{tenant} has no binding in platforms"),
                ));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
#[path = "inflight_tests.rs"]
mod tests;
