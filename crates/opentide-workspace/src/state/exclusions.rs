//! The applied-exclusions record (exclusions 1.0, "The record"):
//! `.opentide/states/exclusions/<uuid>.json` (`exclusions.state::1.0`), what
//! the last recorded deploy of a rule applied, per platform and tenant.
//!
//! It is a file of its own, beside the deployment state shards and written in
//! their canonical form: keys sorted, a two-space indent, one trailing
//! newline. A file that does not read never refuses a deploy: the next write
//! for its rule replaces it.
//!
//! Verus: out of scope (rule 3): finite shape checks and a map's update, each tested

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use crate::fs::{FileSystem, WriteFs};

/// The record's `schema`.
pub const SCHEMA_ID: &str = "exclusions.state::1.0";

/// The records' folder, relative to the workspace.
pub const STATE_DIR: &str = ".opentide/states/exclusions";

/// The platforms a record may name (`schemas/exclusions.state.1.0.schema.json`):
/// those with a mode other than `unsupported`.
const PLATFORMS: [&str; 13] = [
    "carbon_black_cloud",
    "crowdstrike",
    "datadog",
    "elastic",
    "exabeam",
    "google_secops",
    "graylog",
    "harfanglab",
    "microsoft_defender",
    "sentinel",
    "sentinel_one",
    "splunk",
    "sysdig",
];

/// Where an applied entry is written.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Source {
    /// In the rule's platform block.
    Rule,
    /// In `exclusions.toml`.
    Workspace,
}

/// One applied exclusion.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Applied {
    /// `sha256:` and the hexadecimal digest of what the entry compiles from.
    pub digest: String,
    /// Its last day, `null` for a rule exclusion without one.
    #[serde(deserialize_with = "Option::deserialize")]
    pub expires: Option<String>,
    /// Its name.
    pub name: String,
    /// Where it is written.
    pub source: Source,
}

/// Platform to tenant to the applied entries, by name.
pub type Platforms = BTreeMap<String, BTreeMap<String, Vec<Applied>>>;

/// One rule's record.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Record {
    /// The rule's UUID, the file's stem.
    pub object_uuid: String,
    /// What was applied where.
    pub platforms: Platforms,
    /// [`SCHEMA_ID`].
    pub schema: String,
}

impl Record {
    /// An empty record of the rule `uuid`.
    pub fn new(uuid: &str) -> Self {
        Self {
            object_uuid: uuid.to_owned(),
            platforms: Platforms::new(),
            schema: SCHEMA_ID.to_owned(),
        }
    }

    /// The record of `bytes`, the file of the rule `uuid`.
    ///
    /// # Errors
    ///
    /// Why it does not read: not JSON, not the schema's shape, or a name
    /// other than its `object_uuid`.
    pub fn parse(bytes: &[u8], uuid: &str) -> Result<Self, String> {
        let record: Self = serde_json::from_slice(bytes).map_err(|error| error.to_string())?;
        match record.fault(uuid) {
            None => Ok(record),
            Some(fault) => Err(fault),
        }
    }

    fn fault(&self, uuid: &str) -> Option<String> {
        if self.schema != SCHEMA_ID {
            return Some(format!("`schema` is not {SCHEMA_ID}"));
        }
        if self.object_uuid != uuid || super::shard::canonical(uuid).as_deref() != Some(uuid) {
            return Some("`object_uuid` is not the file's name".to_owned());
        }
        if self.platforms.is_empty() {
            return Some("`platforms` is empty".to_owned());
        }
        for (platform, tenants) in &self.platforms {
            if !PLATFORMS.contains(&platform.as_str()) {
                return Some(format!("`{platform}` records no exclusion"));
            }
            if tenants.is_empty() {
                return Some(format!("`{platform}` has no tenant"));
            }
            for (tenant, applied) in tenants {
                if tenant.is_empty() || tenant.trim() != tenant {
                    return Some(format!("`{platform}` has a blank or padded tenant name"));
                }
                if let Some(fault) = list_fault(applied) {
                    return Some(format!("`{platform}`, tenant {tenant:?}: {fault}"));
                }
            }
        }
        None
    }

    /// The file's text: keys sorted at every level, a two-space indent, one
    /// trailing newline.
    ///
    /// # Errors
    ///
    /// The record does not serialise.
    pub fn render(&self) -> std::io::Result<String> {
        let value = serde_json::to_value(self).map_err(std::io::Error::other)?;
        let mut text = super::shard::pretty_state(&value)?;
        text.push('\n');
        Ok(text)
    }

    /// Sets what `tenant` of `platform` holds, `applied` in name order: no
    /// entry removes the tenant, and an empty platform goes with it.
    pub fn set(&mut self, platform: &str, tenant: &str, mut applied: Vec<Applied>) {
        let tenant = super::shard::tenant_key(tenant);
        applied.sort_by(|a, b| a.name.cmp(&b.name));
        if applied.is_empty() {
            if let Some(tenants) = self.platforms.get_mut(platform) {
                tenants.remove(tenant);
                if tenants.is_empty() {
                    self.platforms.remove(platform);
                }
            }
        } else {
            self.platforms
                .entry(platform.to_owned())
                .or_default()
                .insert(tenant.to_owned(), applied);
        }
    }

    /// What `tenant` of `platform` holds.
    pub fn get(&self, platform: &str, tenant: &str) -> &[Applied] {
        self.platforms
            .get(platform)
            .and_then(|tenants| tenants.get(super::shard::tenant_key(tenant)))
            .map_or(&[], Vec::as_slice)
    }
}

/// What is wrong with one tenant's list.
fn list_fault(applied: &[Applied]) -> Option<&'static str> {
    if applied.is_empty() {
        return Some("an empty list");
    }
    if applied
        .windows(2)
        .any(|pair| matches!(pair, [a, b] if a.name >= b.name))
    {
        return Some("names are not sorted, or one is written twice");
    }
    for entry in applied {
        if !is_name(&entry.name) {
            return Some("a `name` is not an exclusion's name");
        }
        if !is_digest(&entry.digest) {
            return Some("a `digest` is not `sha256:` and 64 lower-case hex digits");
        }
        match &entry.expires {
            Some(expires)
                if expires.parse::<jiff::civil::Date>().is_err() || expires.len() != 10 =>
            {
                return Some("an `expires` is not a date");
            }
            None if entry.source == Source::Workspace => {
                return Some("a workspace exclusion has no `expires`");
            }
            _ => {}
        }
    }
    None
}

/// `^[a-z0-9][a-z0-9-]{0,62}$`.
fn is_name(name: &str) -> bool {
    let plain = |c: char| c.is_ascii_lowercase() || c.is_ascii_digit();
    name.len() <= 63 && name.starts_with(plain) && name.chars().all(|c| plain(c) || c == '-')
}

fn is_digest(digest: &str) -> bool {
    digest.strip_prefix("sha256:").is_some_and(|hex| {
        hex.len() == 64 && hex.chars().all(|c| matches!(c, '0'..='9' | 'a'..='f'))
    })
}

/// The record's path for the rule `uuid`.
pub fn path(workspace: &Path, uuid: &str) -> PathBuf {
    workspace.join(STATE_DIR).join(format!("{uuid}.json"))
}

/// Why a record could not be written.
#[derive(Debug, thiserror::Error)]
#[error("{}: {error}", path.display())]
pub struct WriteError {
    /// The file.
    pub path: PathBuf,
    /// What the system said.
    pub error: std::io::Error,
}

/// Held while a record is read, changed and written back: a rule's one file
/// holds every tenant's list, and a deploy sends to several tenants at once.
static WRITING: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Records that `tenant` of `platform` now holds the rule `uuid` with
/// `applied`, which may be none: the file is written only when it changes, and
/// removed when nothing is left. The answer is why the file there did not
/// read, when it did not: it is replaced. A `uuid` that is no UUID has no
/// record.
///
/// # Errors
///
/// The file cannot be written or removed.
pub fn write(
    fs: &dyn WriteFs,
    workspace: &Path,
    uuid: &str,
    platform: &str,
    tenant: &str,
    applied: Vec<Applied>,
) -> Result<Option<String>, WriteError> {
    let Some(uuid) = super::shard::canonical(uuid) else {
        return Ok(None);
    };
    let path = path(workspace, &uuid);
    let _writing = WRITING
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let failed = |error| WriteError {
        path: path.clone(),
        error,
    };
    let held = read(fs, &path).map_err(failed)?;
    let (mut record, unreadable) = match held.as_deref() {
        None => (Record::new(&uuid), None),
        Some(bytes) => match Record::parse(bytes, &uuid) {
            Ok(record) => (record, None),
            Err(why) => (Record::new(&uuid), Some(why)),
        },
    };
    record.set(platform, tenant, applied);
    if record.platforms.is_empty() {
        if held.is_some() {
            fs.remove_durable(&path).map_err(failed)?;
        }
    } else {
        let text = record.render().map_err(failed)?;
        if held.as_deref() != Some(text.as_bytes()) {
            fs.write_durable(&path, text.as_bytes()).map_err(failed)?;
        }
    }
    Ok(unreadable)
}

/// The bytes at `path`, `None` when there is no file.
fn read(fs: &dyn FileSystem, path: &Path) -> std::io::Result<Option<Vec<u8>>> {
    match fs.read(path) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(error),
    }
}

#[cfg(test)]
mod tests;
