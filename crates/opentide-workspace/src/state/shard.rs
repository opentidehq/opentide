//! One rule's deployment state shard (UC-4.6, #979): the model a writer
//! changes and a reader checks, read through the [`FileSystem`].
//!
//! A shard is `.opentide/states/deployment/<uuid>.json`, each `(platform,
//! tenant)` bound to the id the platform gave the rule. The text is UTF-8
//! JSON with sorted keys, a two-space indent and one trailing newline
//! ([`Shard::render`]); root keys this version does not know are kept as
//! written.

use std::fmt;
use std::path::{Path, PathBuf};

use indexmap::IndexMap;
use opentide_schema::platforms::IdShape;

use super::{SCHEMA_ID, id_kind, stores_ids};
use crate::fs::FileSystem;

/// The root keys a shard's model reads; any other is kept as written.
const ROOT_KEYS: [&str; 3] = ["object_uuid", "platforms", "schema"];

/// A shard, or the rule it belongs to, that cannot be used:
/// `code` names the failure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StateError {
    /// `deployment_state_shape`, `deployment_state_uuid_mismatch`, ...
    pub code: &'static str,
    /// What is wrong.
    pub message: String,
}

impl StateError {
    /// An error of *code* with *message*.
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }

    fn shape(path: &Path, detail: &str) -> Self {
        Self::new(
            "deployment_state_shape",
            format!("{} {detail}", path.display()),
        )
    }
}

impl fmt::Display for StateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

/// `.opentide/states/deployment/` of *workspace*.
pub fn state_dir(workspace: &Path) -> PathBuf {
    workspace
        .join(".opentide")
        .join("states")
        .join("deployment")
}

/// *value* with surrounding white space ignored, in lowercase canonical
/// form; `None` when it is not a UUID ([`opentide_core::ids::canonical`]).
pub fn canonical(value: &str) -> Option<String> {
    opentide_core::ids::canonical(value)
}

/// *value*'s canonical form, or `deployment_state_shape` (`canonical_uuid`).
///
/// # Errors
///
/// *value* is not a UUID.
pub fn canonical_uuid(value: &str) -> Result<String, StateError> {
    canonical(value).ok_or_else(|| {
        StateError::new(
            "deployment_state_shape",
            format!("{value:?} is not a UUID, so it cannot name a deployment state shard"),
        )
    })
}

/// The tenant `name`, without surrounding whitespace (`tenant_key`).
pub fn tenant_key(name: &str) -> &str {
    name.trim()
}

/// An id a platform gave a rule: Graph, SentinelOne and Sysdig answer
/// numbers, CrowdStrike strings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExternalId {
    /// A number.
    Int(i64),
    /// A string.
    Text(String),
}

impl ExternalId {
    /// The id as a message shows it: a number as is, a string quoted.
    pub fn shown(&self) -> String {
        match self {
            Self::Int(number) => number.to_string(),
            Self::Text(text) => format!("{text:?}"),
        }
    }
}

/// *value* as the shard stores it, or `external_id_shape`
/// (`normalise_external_id`).
///
/// # Errors
///
/// *value* is not in *platform*'s shape.
pub fn normalise_external_id(platform: &str, value: &ExternalId) -> Result<String, StateError> {
    let kind = id_kind(platform);
    match value {
        ExternalId::Int(number) => {
            if let Some(pattern) = kind.refuses_number() {
                return Err(StateError::new(
                    "external_id_shape",
                    format!(
                        "{platform} external id {number} is a number, not {}",
                        pattern.shape
                    ),
                ));
            }
            if *number < 0 {
                return Err(StateError::new(
                    "external_id_shape",
                    format!("{platform} external id {number} is negative"),
                ));
            }
            Ok(number.to_string())
        }
        ExternalId::Text(text) if text.trim().is_empty() => Err(StateError::new(
            "external_id_shape",
            format!("{platform} external id is empty"),
        )),
        ExternalId::Text(text) => match kind.shape_problem(text) {
            Some(IdShape::CanonicalDecimal) => Err(StateError::new(
                "external_id_shape",
                format!(
                    "{platform} external id {text:?} is not a canonical decimal integer (no sign, \
                     no leading zeroes)"
                ),
            )),
            Some(IdShape::Pattern(pattern)) => Err(StateError::new(
                "external_id_shape",
                format!("{platform} external id {text:?} is not {}", pattern.shape),
            )),
            None => Ok(text.clone()),
        },
    }
}

/// The UUID a shard file is named after, which must be a lowercase canonical
/// one, and `expected` when that is given.
fn shard_stem(path: &Path, expected: Option<&str>) -> Result<String, StateError> {
    let name = path
        .file_name()
        .map(|name| name.to_string_lossy().into_owned())
        .unwrap_or_default();
    let stem = name.strip_suffix(".json");
    let Some(stem) = stem.filter(|stem| canonical(stem).as_deref() == Some(*stem)) else {
        return Err(StateError::new(
            "deployment_state_uuid_mismatch",
            format!(
                "{} is not named <uuid>.json with a lowercase canonical uuid",
                path.display()
            ),
        ));
    };
    if let Some(expected) = expected
        && stem != expected
    {
        return Err(StateError::new(
            "deployment_state_uuid_mismatch",
            format!("{} is not the shard of rule {expected}", path.display()),
        ));
    }
    Ok(stem.to_owned())
}

/// The platforms of a shard's `platforms` object (`raw`, read from `text`),
/// in the order the file writes them.
fn read_platforms(
    path: &Path,
    text: &str,
    raw: &serde_json::Map<String, serde_json::Value>,
) -> Result<IndexMap<String, IndexMap<String, String>>, StateError> {
    // The file's order is kept.
    let ordered: IndexMap<String, IndexMap<String, serde_json::Value>> =
        ordered_platforms(text).unwrap_or_default();
    let mut platforms: IndexMap<String, IndexMap<String, String>> = IndexMap::new();
    for platform in ordered_keys(&ordered, raw) {
        let Some(tenants) = raw.get(&platform) else {
            continue;
        };
        if !stores_ids(&platform) {
            return Err(StateError::new(
                "deployment_state_platform",
                format!(
                    "{} names platform {platform:?}; only {} store external ids",
                    path.display(),
                    super::state_platforms().join(", ")
                ),
            ));
        }
        let serde_json::Value::Object(tenants) = tenants else {
            return Err(StateError::shape(
                path,
                &format!("platforms.{platform} is not an object"),
            ));
        };
        let entries = read_tenants(path, &platform, tenants, ordered.get(&platform))?;
        if !entries.is_empty() {
            platforms.insert(platform, entries);
        }
    }
    Ok(platforms)
}

/// One platform's tenants and their external ids, in the order the file
/// writes them (`order`, when the file's own order could be read).
fn read_tenants(
    path: &Path,
    platform: &str,
    tenants: &serde_json::Map<String, serde_json::Value>,
    order: Option<&IndexMap<String, serde_json::Value>>,
) -> Result<IndexMap<String, String>, StateError> {
    let order = order.map(|tenants| tenants.keys().cloned().collect::<Vec<String>>());
    let names: Vec<String> = order.unwrap_or_else(|| tenants.keys().cloned().collect());
    let mut entries: IndexMap<String, String> = IndexMap::new();
    for tenant in names {
        let Some(value) = tenants.get(&tenant) else {
            continue;
        };
        let serde_json::Value::String(external_id) = value else {
            return Err(StateError::shape(
                path,
                &format!(
                    "platforms.{platform}.{tenant} is {}, not a string",
                    json_kind(value)
                ),
            ));
        };
        if tenant.trim().is_empty() {
            return Err(StateError::shape(
                path,
                &format!("platforms.{platform} has an empty tenant name"),
            ));
        }
        if tenant != tenant.trim() {
            return Err(StateError::shape(
                path,
                &format!(
                    "platforms.{platform} tenant {tenant:?} has surrounding whitespace; \
                     the key must be the tenant name exactly ({:?})",
                    tenant.trim()
                ),
            ));
        }
        if let Err(error) = normalise_external_id(platform, &ExternalId::Text(external_id.clone()))
        {
            return Err(StateError::shape(
                path,
                &format!("platforms.{platform}.{tenant}: {}", error.message),
            ));
        }
        entries.insert(tenant, external_id.clone());
    }
    Ok(entries)
}

/// What a JSON value is, as a message names it: `null`, `a boolean`,
/// `a number`, `a string`, `an array`, `an object`.
fn json_kind(value: &serde_json::Value) -> &'static str {
    match value {
        serde_json::Value::Null => "null",
        serde_json::Value::Bool(_) => "a boolean",
        serde_json::Value::Number(_) => "a number",
        serde_json::Value::String(_) => "a string",
        serde_json::Value::Array(_) => "an array",
        serde_json::Value::Object(_) => "an object",
    }
}

/// One rule's shard. A rule with no stored id has no
/// platforms.
#[derive(Clone, Debug, PartialEq)]
pub struct Shard {
    /// The file.
    pub path: PathBuf,
    /// The rule's canonical UUID.
    pub object_uuid: String,
    /// Each platform's tenants and their ids.
    pub platforms: IndexMap<String, IndexMap<String, String>>,
    /// Root keys this version does not read, kept as written.
    pub extra: serde_json::Map<String, serde_json::Value>,
    /// Whether the file exists.
    pub exists: bool,
}

/// The file names directly in *dir* that look like shards (`*.json`, any
/// case).
fn shard_entries(fs: &dyn FileSystem, dir: &Path) -> Vec<String> {
    let Ok(entries) = fs.read_dir(dir) else {
        return Vec::new();
    };
    entries
        .into_iter()
        .filter_map(|entry| entry.file_name.into_string().ok())
        .filter(|name| name.to_lowercase().ends_with(".json"))
        .collect()
}

/// The objects whose shard records an id for *platform* and *tenant*, by
/// their canonical uuid. A shard that does not read is left out: the rules a
/// run deploys report it when they are planned.
pub fn recorded(
    fs: &dyn FileSystem,
    workspace: &Path,
    platform: &str,
    tenant: &str,
) -> Vec<String> {
    let dir = state_dir(workspace);
    shard_entries(fs, &dir)
        .into_iter()
        .filter_map(|name| {
            let uuid = canonical(json_stem(&name))?;
            let shard = Shard::from_file(fs, &dir.join(&name), None).ok()?;
            shard.get(platform, tenant).is_some().then_some(uuid)
        })
        .collect()
}

/// The canonical uuid of every shard in the workspace's deployment state,
/// sorted: the rules deploy has recorded an id for (#1713). A file whose
/// name is no UUID is left out.
pub fn recorded_uuids(fs: &dyn FileSystem, workspace: &Path) -> Vec<String> {
    let mut uuids: Vec<String> = shard_entries(fs, &state_dir(workspace))
        .iter()
        .filter_map(|name| canonical(json_stem(name)))
        .collect();
    uuids.sort();
    uuids.dedup();
    uuids
}

/// The stem of a `*.json` name, whatever the extension's case.
fn json_stem(name: &str) -> &str {
    let cut = name.len().saturating_sub(".json".len());
    name.get(..cut).unwrap_or(name)
}

impl Shard {
    /// Reads and checks the shard of *object_uuid*.
    /// A missing file is an empty state. Another file in the folder that
    /// names the same rule is `deployment_state_uuid_mismatch`.
    ///
    /// # Errors
    ///
    /// The shard cannot be used ([`StateError::code`] says why).
    pub fn load(
        fs: &dyn FileSystem,
        workspace: &Path,
        object_uuid: &str,
    ) -> Result<Self, StateError> {
        let canonical = canonical_uuid(object_uuid)?;
        let dir = state_dir(workspace);
        let name = format!("{canonical}.json");
        let path = dir.join(&name);
        let entries = shard_entries(fs, &dir);
        let mut variants: Vec<&String> = entries
            .iter()
            .filter(|entry| {
                *entry != &name && self::canonical(json_stem(entry)).as_deref() == Some(&canonical)
            })
            .collect();
        if !variants.is_empty() {
            variants.sort();
            let listed: Vec<&str> = variants.iter().map(|name| name.as_str()).collect();
            return Err(StateError::new(
                "deployment_state_uuid_mismatch",
                format!(
                    "{} holds {} for rule {canonical}; the only valid name is {name}. Merge the \
                     bindings into that file and delete the others",
                    dir.display(),
                    listed.join(", ")
                ),
            ));
        }
        if !(entries.contains(&name) && fs.is_file(&path)) {
            return Ok(Self {
                path,
                object_uuid: canonical,
                platforms: IndexMap::new(),
                extra: serde_json::Map::new(),
                exists: false,
            });
        }
        Self::from_file(fs, &path, Some(&canonical))
    }

    /// Parses one shard file.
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
        let payload: serde_json::Value = serde_json::from_str(&text).map_err(|error| {
            StateError::shape(path, &format!("cannot be read as JSON: {error}"))
        })?;
        let serde_json::Value::Object(payload) = payload else {
            return Err(StateError::shape(path, "is not a JSON object"));
        };
        let schema = payload.get("schema");
        if schema.and_then(serde_json::Value::as_str) != Some(SCHEMA_ID) {
            let shown = match schema {
                Some(value) => value.to_string(),
                None => "null".to_owned(),
            };
            return Err(StateError::shape(
                path,
                &format!("has schema {shown}, expected {SCHEMA_ID:?}"),
            ));
        }
        let Some(object_uuid) = payload.get("object_uuid").and_then(|value| value.as_str()) else {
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
        let Some(serde_json::Value::Object(raw)) = payload.get("platforms") else {
            return Err(StateError::shape(path, "has no platforms object"));
        };
        let platforms = read_platforms(path, &text, raw)?;
        let extra = payload
            .iter()
            .filter(|(key, _)| !ROOT_KEYS.contains(&key.as_str()))
            .map(|(key, value)| (key.clone(), value.clone()))
            .collect();
        Ok(Self {
            path: path.to_path_buf(),
            object_uuid: object_uuid.to_owned(),
            platforms,
            extra,
            exists: true,
        })
    }

    /// The id stored for *platform* and *tenant*.
    pub fn get(&self, platform: &str, tenant: &str) -> Option<&str> {
        self.platforms
            .get(platform)
            .and_then(|tenants| tenants.get(tenant_key(tenant)))
            .map(String::as_str)
    }

    /// Binds one tenant; the id as stored (`set`).
    ///
    /// # Errors
    ///
    /// *platform* keeps no ids, *tenant* is empty, or *external_id* is not
    /// in the platform's shape.
    pub fn set(
        &mut self,
        platform: &str,
        tenant: &str,
        external_id: &ExternalId,
    ) -> Result<String, StateError> {
        if !stores_ids(platform) {
            return Err(StateError::new(
                "deployment_state_platform",
                format!("{platform} does not store external ids in deployment state"),
            ));
        }
        let tenant = tenant_key(tenant);
        if tenant.is_empty() {
            return Err(StateError::new(
                "external_id_shape",
                format!("{platform} tenant name is empty"),
            ));
        }
        let stored = normalise_external_id(platform, external_id)?;
        self.platforms
            .entry(platform.to_owned())
            .or_default()
            .insert(tenant.to_owned(), stored.clone());
        Ok(stored)
    }

    /// Drops one tenant, then the platform when it has none left; the old id.
    pub fn remove(&mut self, platform: &str, tenant: &str) -> Option<String> {
        let tenants = self.platforms.get_mut(platform)?;
        let removed = tenants.shift_remove(tenant_key(tenant));
        if tenants.is_empty() {
            self.platforms.shift_remove(platform);
        }
        removed
    }

    /// The file's text: sorted keys, a two-space indent, one trailing new
    /// line (`render`).
    ///
    /// # Errors
    ///
    /// When the payload does not serialise: never an empty file in its place.
    pub fn render(&self) -> std::io::Result<String> {
        let mut payload = self.extra.clone();
        payload.insert("schema".into(), SCHEMA_ID.into());
        payload.insert("object_uuid".into(), self.object_uuid.clone().into());
        let platforms: serde_json::Map<String, serde_json::Value> = self
            .platforms
            .iter()
            .map(|(platform, tenants)| {
                (
                    platform.clone(),
                    serde_json::Value::Object(
                        tenants
                            .iter()
                            .map(|(tenant, id)| (tenant.clone(), id.clone().into()))
                            .collect(),
                    ),
                )
            })
            .collect();
        payload.insert("platforms".into(), serde_json::Value::Object(platforms));
        let mut text = pretty_state(&serde_json::Value::Object(payload))?;
        text.push('\n');
        Ok(text)
    }
}

/// The shard's platforms and tenants in the file's order (serde_json's map
/// sorts its keys; a shard keeps them as written).
fn ordered_platforms(text: &str) -> Option<IndexMap<String, IndexMap<String, serde_json::Value>>> {
    #[derive(serde::Deserialize)]
    struct Ordered {
        platforms: IndexMap<String, IndexMap<String, serde_json::Value>>,
    }
    let ordered: Ordered = serde_json::from_str(text).ok()?;
    Some(ordered.platforms)
}

/// The platforms in the file's order, any the ordered read missed after.
fn ordered_keys(
    ordered: &IndexMap<String, IndexMap<String, serde_json::Value>>,
    raw: &serde_json::Map<String, serde_json::Value>,
) -> Vec<String> {
    let mut keys: Vec<String> = ordered.keys().cloned().collect();
    for key in raw.keys() {
        if !keys.contains(key) {
            keys.push(key.clone());
        }
    }
    keys
}

/// *value* pretty-printed: serde_json's map sorts its keys, and its pretty
/// printer indents by two spaces with `": "` and `","` between items. A failure is
/// an error, never an empty text that would replace the state.
fn pretty_state(value: &serde_json::Value) -> std::io::Result<String> {
    serde_json::to_string_pretty(value).map_err(std::io::Error::other)
}

#[cfg(test)]
mod tests {
    use super::super::test_platform::PATTERNED;
    use super::*;
    use crate::fs::{MemoryFs, OsFs};

    const UUID: &str = "0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";

    fn shard_text(platforms: &str) -> String {
        format!(
            r#"{{"schema": "deployment.state::1.0", "object_uuid": "{UUID}", "platforms": {platforms}}}"#
        )
    }

    #[test]
    fn a_patterned_platforms_id_is_text_of_its_shape() {
        // A number is refused outright, before its sign is looked at.
        for number in [12, -1] {
            let error = normalise_external_id(PATTERNED, &ExternalId::Int(number)).unwrap_err();
            assert_eq!(error.code, "external_id_shape");
            assert_eq!(
                error.message,
                format!(
                    "patterned_test external id {number} is a number, not 24 lower-case hex digits"
                )
            );
        }
        let error = normalise_external_id(PATTERNED, &ExternalId::Text("12".into())).unwrap_err();
        assert_eq!(
            error.message,
            "patterned_test external id \"12\" is not 24 lower-case hex digits"
        );
        let id = "0123456789abcdef01234567";
        assert_eq!(
            normalise_external_id(PATTERNED, &ExternalId::Text(id.into())).unwrap(),
            id
        );
        // Binding a number refuses it and leaves the shard as it was.
        let dir = tempfile::tempdir().unwrap();
        let mut shard = Shard::load(&OsFs, dir.path(), UUID).unwrap();
        let refused = shard
            .set(PATTERNED, "lab", &ExternalId::Int(12))
            .unwrap_err();
        assert!(
            refused.message.contains("is a number, not"),
            "{}",
            refused.message
        );
        assert!(shard.platforms.is_empty());
        // A shard holding the wrong shape is refused when it is read.
        std::fs::create_dir_all(state_dir(dir.path())).unwrap();
        std::fs::write(
            state_dir(dir.path()).join(format!("{UUID}.json")),
            shard_text(r#"{"patterned_test": {"lab": "12"}}"#),
        )
        .unwrap();
        let read = Shard::load(&OsFs, dir.path(), UUID).unwrap_err();
        assert!(
            read.message.ends_with(
                "platforms.patterned_test.lab: patterned_test external id \"12\" is not 24 \
                 lower-case hex digits"
            ),
            "{}",
            read.message
        );
        // Free text (CrowdStrike) still stores a number as its decimal text.
        assert_eq!(
            normalise_external_id("crowdstrike", &ExternalId::Int(12)).unwrap(),
            "12"
        );
    }

    #[test]
    fn a_uuid_reads_in_any_common_spelling() {
        assert_eq!(canonical(&UUID.to_uppercase()).as_deref(), Some(UUID));
        assert_eq!(
            canonical(&format!("{{urn:uuid:{}}}", UUID.replace('-', ""))).as_deref(),
            Some(UUID)
        );
        assert!(canonical("not-a-uuid").is_none());
        assert_eq!(
            canonical_uuid("nope").unwrap_err().message,
            "\"nope\" is not a UUID, so it cannot name a deployment state shard"
        );
    }

    #[test]
    fn ids_are_stored_in_their_canonical_form() {
        assert_eq!(
            normalise_external_id("sentinel_one", &ExternalId::Int(17)).unwrap(),
            "17"
        );
        assert_eq!(
            normalise_external_id("sentinel_one", &ExternalId::Text("017".into()))
                .unwrap_err()
                .message,
            "sentinel_one external id \"017\" is not a canonical decimal integer (no sign, no \
             leading zeroes)"
        );
        assert_eq!(
            normalise_external_id("crowdstrike", &ExternalId::Text("cs-1".into())).unwrap(),
            "cs-1"
        );
        assert!(normalise_external_id("crowdstrike", &ExternalId::Text(" ".into())).is_err());
        assert!(normalise_external_id("sysdig", &ExternalId::Int(-1)).is_err());
        // Google SecOps' row pins its ids to `ru_<uuid>` (#1064).
        let rule_id = "ru_cfc80c6b-f918-42ed-8d5c-9518c13586c1";
        assert_eq!(
            normalise_external_id("google_secops", &ExternalId::Text(rule_id.into())).unwrap(),
            rule_id
        );
        let refused =
            normalise_external_id("google_secops", &ExternalId::Text("rule-1".into())).unwrap_err();
        assert_eq!(refused.code, "external_id_shape");
        assert_eq!(
            refused.message,
            "google_secops external id \"rule-1\" is not ru_ and a lower-case UUID \
             (ru_cfc80c6b-f918-42ed-8d5c-9518c13586c1)"
        );
    }

    #[test]
    fn a_graylog_id_is_24_lower_case_hex_digits() {
        assert_eq!(
            normalise_external_id(
                "graylog",
                &ExternalId::Text("65f1c0ffee0123456789abcd".into())
            )
            .unwrap(),
            "65f1c0ffee0123456789abcd"
        );
        assert_eq!(
            normalise_external_id("graylog", &ExternalId::Text("65F1".into()))
                .unwrap_err()
                .message,
            "graylog external id \"65F1\" is not 24 lower-case hex digits"
        );
    }

    #[test]
    fn an_exabeam_id_is_a_lower_case_rule_uuid() {
        let id = "0f8fad5b-d9cb-469f-a165-70867728950e";
        assert_eq!(
            normalise_external_id("exabeam", &ExternalId::Text(id.into())).unwrap(),
            id
        );
        let shape = "a canonical lower-case UUID (8-4-4-4-12 hex digits)";
        for bad in [id.to_uppercase(), format!("{id}x"), "rule-1".to_owned()] {
            assert_eq!(
                normalise_external_id("exabeam", &ExternalId::Text(bad.clone()))
                    .unwrap_err()
                    .message,
                format!("exabeam external id {bad:?} is not {shape}"),
            );
        }
    }

    #[test]
    fn a_shard_that_cannot_be_used_is_refused_with_its_code() {
        let dir = tempfile::tempdir().unwrap();
        let folder = state_dir(dir.path());
        std::fs::create_dir_all(&folder).unwrap();
        let path = folder.join(format!("{UUID}.json"));
        let refused = |text: &str| {
            std::fs::write(&path, text).unwrap();
            Shard::load(&OsFs, dir.path(), UUID).unwrap_err()
        };
        assert_eq!(refused("[]").code, "deployment_state_shape");
        assert!(refused("{").message.contains("cannot be read as JSON"));
        assert_eq!(
            refused(&shard_text(r#"{"elastic": {"t": "x"}}"#)).code,
            "deployment_state_platform"
        );
        assert!(
            refused(&shard_text(r#"{"crowdstrike": {"t": 5}}"#))
                .message
                .ends_with("platforms.crowdstrike.t is a number, not a string")
        );
        assert!(
            refused(&shard_text(r#"{"crowdstrike": {" t": "x"}}"#))
                .message
                .contains("has surrounding whitespace")
        );
        assert!(
            refused(&shard_text(r#"{"sysdig": {"t": "01"}}"#))
                .message
                .contains("platforms.sysdig.t: sysdig external id \"01\"")
        );
        assert!(
            refused(r#"{"schema": "other"}"#)
                .message
                .ends_with("has schema \"other\", expected \"deployment.state::1.0\"")
        );
        // The rule's shard under another spelling of its name. Alone in the
        // folder, so a filesystem that folds case (macOS, Windows), where the
        // two spellings are one file, holds the same folder as one that does
        // not.
        std::fs::remove_file(&path).unwrap();
        std::fs::write(folder.join(format!("{}.json", UUID.to_uppercase())), "{}").unwrap();
        let mismatch = Shard::load(&OsFs, dir.path(), UUID).unwrap_err();
        assert_eq!(mismatch.code, "deployment_state_uuid_mismatch");
        assert!(mismatch.message.contains("the only valid name is"));
    }

    #[test]
    fn a_missing_shard_is_an_empty_state() {
        let fs = MemoryFs::new();
        let shard = Shard::load(&fs, Path::new("/ws"), &UUID.to_uppercase()).unwrap();
        assert!(!shard.exists);
        assert!(shard.platforms.is_empty());
        assert_eq!(
            shard.path,
            state_dir(Path::new("/ws")).join(format!("{UUID}.json"))
        );
    }

    #[test]
    fn a_shard_keeps_the_files_order_and_unknown_keys_and_renders_them_sorted() {
        let fs = MemoryFs::new();
        let folder = state_dir(Path::new("/ws"));
        fs.write(
            folder.join(format!("{UUID}.json")),
            format!(
                r#"{{"zeta": [1, {{"b": 2, "a": "é"}}], "schema": "deployment.state::1.0", "object_uuid": "{UUID}", "platforms": {{"crowdstrike": {{"b": "x", "a": "y"}}}}}}"#
            ),
        );
        let mut shard = Shard::load(&fs, Path::new("/ws"), UUID).unwrap();
        assert!(shard.exists);
        let tenants: Vec<&String> = shard.platforms["crowdstrike"].keys().collect();
        assert_eq!(tenants, ["b", "a"]);
        assert_eq!(shard.get("crowdstrike", " a "), Some("y"));
        shard
            .set("sentinel_one", " lab ", &ExternalId::Text("7".into()))
            .unwrap();
        let text = shard.render().unwrap();
        assert!(text.ends_with("}\n"));
        assert!(
            text.contains("\"crowdstrike\": {\n      \"a\": \"y\",\n      \"b\": \"x\"\n    }")
        );
        assert!(text.contains("\"sentinel_one\": {\n      \"lab\": \"7\"\n    }"));
        assert!(text.contains("\"zeta\": [\n    1,\n    {\n      \"a\": \"é\",\n      \"b\": 2\n"));
        assert_eq!(shard.remove("sentinel_one", "lab").as_deref(), Some("7"));
        assert!(!shard.platforms.contains_key("sentinel_one"));
    }

    #[test]
    fn the_recorded_rules_are_listed_by_uuid() {
        let fs = MemoryFs::new();
        let folder = state_dir(Path::new("/ws"));
        let other = "1b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9b";
        fs.write(
            folder.join(format!("{UUID}.json")),
            shard_text(r#"{"sysdig": {"lab": "42"}}"#),
        );
        fs.write(folder.join(format!("{other}.JSON")), "{ not json");
        fs.write(folder.join("notes.json"), "{}");
        let mut uuids = vec![UUID.to_owned(), other.to_owned()];
        uuids.sort();
        assert_eq!(recorded_uuids(&fs, Path::new("/ws")), uuids);
        assert_eq!(
            recorded(&fs, Path::new("/ws"), "sysdig", " lab "),
            [UUID.to_owned()]
        );
        assert!(recorded(&fs, Path::new("/ws"), "sysdig", "other").is_empty());
        assert!(recorded_uuids(&fs, Path::new("/nowhere")).is_empty());
    }
}
