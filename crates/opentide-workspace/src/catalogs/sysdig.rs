//! A Sysdig Secure tenant's snapshot (#3452, sysdig-1.1 "Tenant snapshot"):
//! what `opentide sync sysdig` reads from the tenant and writes into the
//! workspace, at `.opentide/catalogs/sysdig/<tenant>/`, for validation, the
//! editor and the SDKs to read as data.
//!
//! Five files, each UTF-8 JSON as [`Snapshot::files`] writes it: sorted keys
//! (each type's fields are declared in that order), two spaces of
//! indentation, one newline at the end, so that the same tenant gives the
//! same bytes and a sync after Sysdig changed shows that change as a git
//! diff:
//!
//! - `meta.json`: the tenant, its URL and when the snapshot was taken
//!   ([`Meta`]);
//! - `policies.json`: the runtime policies ([`Policy`]), by id;
//! - `rules.json`: one entry per rule name ([`Rule`]): its source, the ids of
//!   every rule of that name and those among them that are tunings, by
//!   name; never a rule's condition;
//! - `macros.json` and `lists.json`: one entry per macro ([`Macro`]) and
//!   list ([`List`]), by name: the joined condition or items, and the ids
//!   of the name's entries, those that append and those Sysdig manages
//!   (falco 1.0, RFC 0029).
//!
//! The snapshot holds what the tenant serves to the user's own workspace:
//! it is never bundled with opentide.

use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use crate::fs::{EntryKind, FileSystem};
use crate::root::OPENTIDE_DIR;

/// The folder under `.opentide/` that holds every tenant's snapshot.
pub const FOLDER: &str = "catalogs/sysdig";

/// The data files, in the order a sync writes and a check compares them.
pub const DATA_FILES: [&str; 4] = ["policies.json", "rules.json", "macros.json", "lists.json"];

/// The file that names the tenant and says when the snapshot was taken.
pub const META_FILE: &str = "meta.json";

/// The source a rule has when Sysdig names none: Falco's system calls.
pub const DEFAULT_SOURCE: &str = "syscall";

/// A runtime policy. Its fields are declared in the order of their keys.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[non_exhaustive]
pub struct Policy {
    /// Whether it is enabled.
    pub enabled: bool,
    /// The policy's id: what a rule's block names.
    pub id: i64,
    /// Whether Sysdig manages it (its `isDefault` is true or its
    /// `templateId` is not 0): it cannot take custom rules.
    pub managed: bool,
    /// Its name, unique only within its type.
    pub name: String,
    /// Its type: the event source family it holds rules of (`falco`,
    /// `awscloudtrail`, `k8s_audit`, ...).
    #[serde(rename = "type")]
    pub kind: String,
}

/// The rules of one name.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[non_exhaustive]
pub struct Rule {
    /// The ids of every rule of the name, sorted.
    pub ids: Vec<i64>,
    /// The name.
    pub name: String,
    /// Its event source ([`DEFAULT_SOURCE`] when Sysdig names none).
    pub source: String,
    /// The ids among [`ids`](Self::ids) that are tunings (`append: true`):
    /// they share their base rule's name, which is no clash. Sorted.
    pub tunings: Vec<i64>,
}

/// One entry of a macro: its own condition.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[non_exhaustive]
pub struct MacroEntry {
    /// The entry's own condition, not joined with the others.
    pub condition: String,
    /// The entry's id.
    pub id: i64,
}

/// One entry of a list: its own items.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[non_exhaustive]
pub struct ListEntry {
    /// The entry's id.
    pub id: i64,
    /// The entry's own items, not joined with the others.
    pub items: Vec<String>,
}

/// A Falco macro.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[non_exhaustive]
pub struct Macro {
    /// The ids among [`ids`](Self::ids) that append (`append: true`).
    /// Sorted. Empty in a snapshot taken before falco 1.0.
    #[serde(default)]
    pub appends: Vec<i64>,
    /// Its condition: a definition's, with those that append to it after
    /// it, as Falco joins them.
    pub condition: String,
    /// Each entry's own condition, by ascending id: the base first, then
    /// each append. Empty in a snapshot taken before spec 1.13.
    #[serde(default)]
    pub entries: Vec<MacroEntry>,
    /// The ids of every entry of the name: its base and its appends.
    /// Sorted. Empty in a snapshot taken before falco 1.0.
    #[serde(default)]
    pub ids: Vec<i64>,
    /// The ids among [`ids`](Self::ids) that Sysdig manages (`origin`
    /// `Sysdig`): deploy never writes them. Sorted.
    #[serde(default)]
    pub managed: Vec<i64>,
    /// The name.
    pub name: String,
}

/// A Falco list.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[non_exhaustive]
pub struct List {
    /// The ids among [`ids`](Self::ids) that append (`append: true`).
    /// Sorted. Empty in a snapshot taken before falco 1.0.
    #[serde(default)]
    pub appends: Vec<i64>,
    /// Each entry's own items, by ascending id: the base first, then each
    /// append. Empty in a snapshot taken before spec 1.13.
    #[serde(default)]
    pub entries: Vec<ListEntry>,
    /// The ids of every entry of the name: its base and its appends.
    /// Sorted. Empty in a snapshot taken before falco 1.0.
    #[serde(default)]
    pub ids: Vec<i64>,
    /// Its items, in the tenant's order, those of an appending definition
    /// after them.
    pub items: Vec<String>,
    /// The ids among [`ids`](Self::ids) that Sysdig manages (`origin`
    /// `Sysdig`): deploy never writes them. Sorted.
    #[serde(default)]
    pub managed: Vec<i64>,
    /// The name.
    pub name: String,
}

/// `meta.json`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[non_exhaustive]
pub struct Meta {
    /// When the snapshot was taken (RFC 3339, UTC): the sync that last
    /// changed it.
    pub taken: String,
    /// The tenant's name in the workspace.
    pub tenant: String,
    /// The tenant's URL.
    pub url: String,
}

impl Meta {
    #[doc(hidden)] // The sync writes with it; not the facade's API (#3474).
    /// The `meta.json` of `tenant`'s snapshot, at `url`, taken at `taken`.
    #[must_use]
    pub fn new(taken: String, tenant: String, url: String) -> Self {
        Self { taken, tenant, url }
    }
}

/// How many of each a snapshot holds.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[non_exhaustive]
pub struct Counts {
    /// Policies.
    pub policies: usize,
    /// Rule names.
    pub rules: usize,
    /// Macros.
    pub macros: usize,
    /// Lists.
    pub lists: usize,
}

/// A tenant's snapshot.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[non_exhaustive]
pub struct Snapshot {
    /// The runtime policies.
    pub policies: Vec<Policy>,
    /// The rules, one per name.
    pub rules: Vec<Rule>,
    /// The macros.
    pub macros: Vec<Macro>,
    /// The lists.
    pub lists: Vec<List>,
}

impl Snapshot {
    #[doc(hidden)] // The sync writes with it; not the facade's API (#3474).
    /// The snapshot in its order: policies by id; rules, macros and lists
    /// by name (each rule's ids and tunings sorted).
    #[must_use]
    pub fn sorted(mut self) -> Self {
        self.policies.sort_by_key(|policy| policy.id);
        for rule in &mut self.rules {
            rule.ids.sort_unstable();
            rule.tunings.sort_unstable();
        }
        self.rules.sort_by(|a, b| a.name.cmp(&b.name));
        for read in &mut self.macros {
            read.entries.sort_by_key(|entry| entry.id);
        }
        for list in &mut self.lists {
            list.entries.sort_by_key(|entry| entry.id);
        }
        self.macros.sort_by(|a, b| a.name.cmp(&b.name));
        self.lists.sort_by(|a, b| a.name.cmp(&b.name));
        self
    }

    #[doc(hidden)] // The sync writes with it; not the facade's API (#3474).
    /// The counts.
    #[must_use]
    pub fn counts(&self) -> Counts {
        Counts {
            policies: self.policies.len(),
            rules: self.rules.len(),
            macros: self.macros.len(),
            lists: self.lists.len(),
        }
    }

    #[doc(hidden)] // The sync writes with it; not the facade's API (#3474).
    /// The data files' names and texts, in [`DATA_FILES`]' order, of the
    /// snapshot as [`sorted`](Self::sorted) orders it.
    #[must_use]
    pub fn files(&self) -> Vec<(&'static str, String)> {
        let sorted = self.clone().sorted();
        vec![
            (DATA_FILES[0], text(&sorted.policies)),
            (DATA_FILES[1], text(&sorted.rules)),
            (DATA_FILES[2], text(&sorted.macros)),
            (DATA_FILES[3], text(&sorted.lists)),
        ]
    }

    /// The policies whose type is `kind`.
    pub fn policies_of<'a>(&'a self, kind: &'a str) -> impl Iterator<Item = &'a Policy> + 'a {
        self.policies
            .iter()
            .filter(move |policy| policy.kind == kind)
    }

    /// The policy with this id.
    #[must_use]
    pub fn policy(&self, id: i64) -> Option<&Policy> {
        self.policies.iter().find(|policy| policy.id == id)
    }

    /// The rules of this name.
    #[must_use]
    pub fn rule(&self, name: &str) -> Option<&Rule> {
        self.rules.iter().find(|rule| rule.name == name)
    }
}

/// `value` as a snapshot file writes it.
#[must_use]
pub fn text<T: Serialize + ?Sized>(value: &T) -> String {
    // Serialising these types cannot fail: their maps have string keys.
    let mut out = serde_json::to_string_pretty(value).unwrap_or_default();
    out.push('\n');
    out
}

/// The names Windows reserves for devices, whatever their case or
/// extension (`con`, `NUL.json`): a folder of one cannot be made there.
const RESERVED: [&str; 22] = [
    "CON", "PRN", "AUX", "NUL", "COM1", "COM2", "COM3", "COM4", "COM5", "COM6", "COM7", "COM8",
    "COM9", "LPT1", "LPT2", "LPT3", "LPT4", "LPT5", "LPT6", "LPT7", "LPT8", "LPT9",
];

/// Whether `tenant` can name a snapshot's folder on every system: not
/// empty; no leading dot (`.`, `..`, a hidden folder); no path separator,
/// `:`, control character or other character Windows refuses in a name
/// (`<>"|?*`); no trailing dot or space, which Windows drops; not a device
/// name Windows reserves (`CON`, `PRN`, `AUX`, `NUL`, `COM1` to `COM9`,
/// `LPT1` to `LPT9`, in any case, with or without an extension).
#[must_use]
pub fn is_folder_name(tenant: &str) -> bool {
    let stem = tenant.split('.').next().unwrap_or_default();
    !tenant.is_empty()
        && !tenant.starts_with('.')
        && !tenant.ends_with(['.', ' '])
        && !tenant.chars().any(|c| {
            matches!(c, '/' | '\\' | ':' | '<' | '>' | '"' | '|' | '?' | '*') || c.is_control()
        })
        && !RESERVED
            .iter()
            .any(|reserved| reserved.eq_ignore_ascii_case(stem.trim_end()))
}

/// The folder of `tenant`'s snapshot in the workspace at `root`.
#[must_use]
pub fn folder(root: &Path, tenant: &str) -> PathBuf {
    root.join(OPENTIDE_DIR).join(FOLDER).join(tenant)
}

/// Why a snapshot could not be read.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum SnapshotError {
    /// The tenant's name cannot name a folder.
    #[error("the tenant name {0:?} cannot name a snapshot folder")]
    Name(String),
    /// A file is missing or unreadable.
    #[error("{path}: {message}")]
    Read {
        /// The file, relative to the workspace.
        path: String,
        /// What went wrong.
        message: String,
    },
    /// A file is not the JSON a sync writes.
    #[error("{path} is not a Sysdig snapshot file: {message}")]
    Parse {
        /// The file, relative to the workspace.
        path: String,
        /// What went wrong.
        message: String,
    },
}

/// The tenants that have a snapshot in the workspace at `root`, sorted: the
/// folders that hold a `meta.json`, so [`read`] finds a snapshot (or a
/// broken one) for each, never `None`.
pub fn tenants(fs: &dyn FileSystem, root: &Path) -> Vec<String> {
    let Ok(entries) = fs.read_dir(&root.join(OPENTIDE_DIR).join(FOLDER)) else {
        return Vec::new();
    };
    let mut out: Vec<String> = entries
        .into_iter()
        .filter(|entry| entry.kind == EntryKind::Dir && is_folder_name(&entry.name))
        .filter(|entry| {
            fs.kind(&folder(root, &entry.name).join(META_FILE))
                .is_ok_and(|kind| kind == EntryKind::File)
        })
        .map(|entry| entry.name)
        .collect();
    out.sort();
    out
}

fn shown(tenant: &str, file: &str) -> String {
    format!("{OPENTIDE_DIR}/{FOLDER}/{tenant}/{file}")
}

fn read_file<T: for<'de> Deserialize<'de>>(
    fs: &dyn FileSystem,
    root: &Path,
    tenant: &str,
    file: &str,
) -> Result<Option<T>, SnapshotError> {
    let path = folder(root, tenant).join(file);
    let bytes = match fs.read(&path) {
        Ok(bytes) => bytes,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(error) => {
            return Err(SnapshotError::Read {
                path: shown(tenant, file),
                message: error.to_string(),
            });
        }
    };
    serde_json::from_slice(&bytes)
        .map(Some)
        .map_err(|error| SnapshotError::Parse {
            path: shown(tenant, file),
            message: error.to_string(),
        })
}

impl Snapshot {
    /// What the tenant defines, by name: what a rule deployed to it can name
    /// (sysdig-1.1 1.7, #3493).
    pub fn names(&self) -> opentide_core::sysdig::TenantNames {
        opentide_core::sysdig::TenantNames {
            macros: self
                .macros
                .iter()
                .map(|m| (m.name.clone(), m.condition.clone()))
                .collect(),
            lists: self
                .lists
                .iter()
                .map(|l| (l.name.clone(), l.items.clone()))
                .collect(),
            rules: self.rules.iter().map(|r| r.name.clone()).collect(),
            macro_entries: self
                .macros
                .iter()
                .filter(|m| !m.entries.is_empty())
                .map(|m| {
                    let entries = m
                        .entries
                        .iter()
                        .map(|e| opentide_core::sysdig::SnapshotEntry {
                            id: e.id,
                            append: m.appends.contains(&e.id),
                            condition: e.condition.clone(),
                            items: Vec::new(),
                        })
                        .collect();
                    (m.name.clone(), entries)
                })
                .collect(),
            list_entries: self
                .lists
                .iter()
                .filter(|l| !l.entries.is_empty())
                .map(|l| {
                    let entries = l
                        .entries
                        .iter()
                        .map(|e| opentide_core::sysdig::SnapshotEntry {
                            id: e.id,
                            append: l.appends.contains(&e.id),
                            condition: String::new(),
                            items: e.items.clone(),
                        })
                        .collect();
                    (l.name.clone(), entries)
                })
                .collect(),
            recorded: Vec::new(),
        }
    }
}

/// The policy types of every tenant with a committed snapshot in the
/// workspace at `root` (`policies.json`): each policy id to its type, by
/// tenant. A snapshot that cannot be read is left out, as a tenant without
/// one: a check that needs the types stays silent for it.
pub fn policy_types(fs: &dyn FileSystem, root: &Path) -> opentide_core::sysdig::PolicyTypes {
    tenants(fs, root)
        .into_iter()
        .filter_map(|tenant| {
            let policies = policies(fs, root, &tenant).ok().flatten()?;
            let types = policies
                .into_iter()
                .map(|policy| (policy.id, policy.kind))
                .collect();
            Some((tenant, types))
        })
        .collect()
}

/// The event source of every rule in each tenant's committed snapshot in the
/// workspace at `root` (`rules.json`), by tenant. A snapshot that cannot be
/// read is left out, as a tenant without one: a tuning's exclusions are then
/// compiled as those of a rule whose source is not known.
pub fn rule_sources(fs: &dyn FileSystem, root: &Path) -> opentide_core::sysdig::RuleSources {
    tenants(fs, root)
        .into_iter()
        .filter_map(|tenant| {
            let rules: Vec<Rule> = read_file(fs, root, &tenant, "rules.json").ok().flatten()?;
            let sources = rules
                .into_iter()
                .map(|rule| (rule.name, rule.source))
                .collect();
            Some((tenant, sources))
        })
        .collect()
}

/// Every tenant with a committed snapshot in the workspace at `root`, with
/// what its snapshot defines ([`Snapshot::names`]). A snapshot that cannot be
/// read is left out, and given to `unread` with why, for the caller to log:
/// its tenant's names then resolve as without one, and
/// `opentide sync sysdig --check` and the SDK report the file.
pub fn tenant_names(
    fs: &dyn FileSystem,
    root: &Path,
    mut unread: impl FnMut(&str, &SnapshotError),
) -> opentide_core::sysdig::Tenants {
    tenants(fs, root)
        .into_iter()
        .filter_map(|tenant| match read(fs, root, &tenant) {
            Ok(Some((snapshot, _))) => {
                let mut names = snapshot.names();
                names.recorded = recorded_entries(fs, root, &tenant);
                let elsewhere = recorded_elsewhere(fs, root, &tenant, &names);
                names.recorded.extend(elsewhere);
                Some((tenant, std::sync::Arc::new(names)))
            }
            Ok(None) => None,
            Err(error) => {
                unread(&tenant, &error);
                None
            }
        })
        .collect()
}

/// The entries of `.opentide/states/sysdig-falco/<tenant>.json` (sysdig-falco
/// 1.0, Deployment state), then those of the tenant's inflight record
/// `.opentide/inflight/sysdig-falco/<tenant>.json` (sysdig-falco 1.3,
/// "Pull-request staging"), as the snapshot's resolution reads them: kind,
/// name, append flag and id. An entry a pull request created is the
/// workspace's, as deploy binds it, whatever its changes: validate is
/// offline, and asks no forge. A file that is missing or does not read
/// records nothing.
fn recorded_entries(
    fs: &dyn FileSystem,
    root: &Path,
    tenant: &str,
) -> Vec<opentide_core::sysdig::RecordedEntry> {
    use opentide_core::sysdig::{DefinitionKind, RecordedEntry};
    let entry_of = |kind: crate::sysdig_falco::Kind, name: &str, append: bool, id: &str| {
        let kind = match kind {
            crate::sysdig_falco::Kind::Macro => DefinitionKind::Macro,
            crate::sysdig_falco::Kind::List => DefinitionKind::List,
        };
        Some(RecordedEntry {
            kind,
            name: name.to_owned(),
            append,
            id: id.parse().ok()?,
        })
    };
    let mut recorded: Vec<RecordedEntry> = crate::sysdig_falco::load_state(fs, root, tenant)
        .map(|state| {
            state
                .entries
                .iter()
                .filter_map(|entry| {
                    let kind = crate::sysdig_falco::Kind::parse(&entry.kind)?;
                    entry_of(kind, &entry.name, entry.append, &entry.id)
                })
                .collect()
        })
        .unwrap_or_default();
    if let Ok(record) = crate::state::inflight::FalcoRecord::load(fs, root, tenant) {
        recorded.extend(record.entries.iter().filter_map(|entry| {
            entry_of(entry.key.kind, &entry.key.name, entry.key.append, &entry.id)
        }));
    }
    recorded
}

/// The bases of *names*, *tenant*'s snapshot, that the state file or the
/// inflight record of another Sysdig tenant names: two tenants of one backend
/// hold the same definitions, and deploy binds each through the other
/// (deployment-state 1.46, "Tenants of one backend"), so the name is not
/// taken by someone else's. The snapshot holds the id, which tells the
/// backends apart where this offline read has no setup to compare. An append
/// is left out: the snapshot's text of a name holds it whether or not the
/// file gives it to *tenant*.
fn recorded_elsewhere(
    fs: &dyn FileSystem,
    root: &Path,
    tenant: &str,
    names: &opentide_core::sysdig::TenantNames,
) -> Vec<opentide_core::sysdig::RecordedEntry> {
    use opentide_core::sysdig::DefinitionKind;
    let mut others: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    for dir in [
        crate::sysdig_falco::state_path(root, tenant)
            .parent()
            .map(Path::to_path_buf),
        Some(crate::state::inflight::falco_record_dir(root)),
    ]
    .into_iter()
    .flatten()
    {
        for entry in fs.read_dir(&dir).unwrap_or_default() {
            if let Some(stem) = entry.name.strip_suffix(".json")
                && stem != tenant
            {
                others.insert(stem.to_owned());
            }
        }
    }
    others
        .iter()
        .flat_map(|other| recorded_entries(fs, root, other))
        .filter(|entry| {
            let held = match entry.kind {
                DefinitionKind::Macro => names.macro_entries.get(&entry.name),
                DefinitionKind::List => names.list_entries.get(&entry.name),
            };
            !entry.append
                && !names.recorded.contains(entry)
                && held.is_some_and(|held| held.iter().any(|e| e.id == entry.id && !e.append))
        })
        .collect()
}

/// `tenant`'s snapshot in the workspace at `root`, `None` when it has none
/// (no `meta.json`).
///
/// # Errors
///
/// A tenant name that cannot name a folder, or a file that cannot be read
/// or is not what a sync writes.
pub fn read(
    fs: &dyn FileSystem,
    root: &Path,
    tenant: &str,
) -> Result<Option<(Snapshot, Meta)>, SnapshotError> {
    if !is_folder_name(tenant) {
        return Err(SnapshotError::Name(tenant.to_owned()));
    }
    let Some(meta) = read_file::<Meta>(fs, root, tenant, META_FILE)? else {
        return Ok(None);
    };
    let required = |file: &str| SnapshotError::Read {
        path: shown(tenant, file),
        message: "missing: run opentide sync sysdig again".to_owned(),
    };
    let snapshot = Snapshot {
        policies: read_file(fs, root, tenant, "policies.json")?
            .ok_or_else(|| required("policies.json"))?,
        rules: read_file(fs, root, tenant, "rules.json")?.ok_or_else(|| required("rules.json"))?,
        macros: read_file(fs, root, tenant, "macros.json")?
            .ok_or_else(|| required("macros.json"))?,
        lists: read_file(fs, root, tenant, "lists.json")?.ok_or_else(|| required("lists.json"))?,
    };
    let url = shown_url(&meta.url);
    Ok(Some((snapshot, Meta { url, ..meta })))
}

/// *url* as a snapshot records and shows it: no user, password, query or
/// fragment, and no trailing `/`; empty when it is not an `http` or `https`
/// URL (`u:p@host` parses as the scheme `u`). A sync writes
/// `meta.json`'s `url` this way, and [`read`] applies it again, so a
/// `meta.json` written by hand or by an earlier build never hands a
/// credential to a reader.
#[must_use]
pub fn shown_url(url: &str) -> String {
    let parsed = url::Url::parse(url.trim())
        .ok()
        .filter(|url| matches!(url.scheme(), "http" | "https"));
    parsed.map_or_else(String::new, |mut url| {
        url.set_query(None);
        url.set_fragment(None);
        let _ = url.set_username("");
        let _ = url.set_password(None);
        url.as_str().trim_end_matches('/').to_owned()
    })
}

/// `tenant`'s policies (`policies.json`) in the workspace at `root`, `None`
/// when it has no snapshot (no `meta.json`): what an editor offers and
/// checks a rule's `policies` against, without reading the snapshot's
/// rules, macros and lists.
///
/// # Errors
///
/// As [`read`]: [`SnapshotError::Name`], [`SnapshotError::Read`] (a missing
/// `policies.json` beside `meta.json` too) and [`SnapshotError::Parse`].
pub fn policies(
    fs: &dyn FileSystem,
    root: &Path,
    tenant: &str,
) -> Result<Option<Vec<Policy>>, SnapshotError> {
    if !is_folder_name(tenant) {
        return Err(SnapshotError::Name(tenant.to_owned()));
    }
    if read_file::<serde::de::IgnoredAny>(fs, root, tenant, META_FILE)?.is_none() {
        return Ok(None);
    }
    read_file(fs, root, tenant, "policies.json")?
        .ok_or_else(|| SnapshotError::Read {
            path: shown(tenant, "policies.json"),
            message: "missing: run opentide sync sysdig again".to_owned(),
        })
        .map(Some)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::MemoryFs;

    fn policy(id: i64, name: &str, kind: &str, managed: bool) -> Policy {
        Policy {
            enabled: true,
            id,
            managed,
            name: name.to_owned(),
            kind: kind.to_owned(),
        }
    }

    fn rule(name: &str, ids: &[i64], tunings: &[i64]) -> Rule {
        Rule {
            ids: ids.to_vec(),
            name: name.to_owned(),
            source: DEFAULT_SOURCE.to_owned(),
            tunings: tunings.to_vec(),
        }
    }

    fn snapshot() -> Snapshot {
        Snapshot {
            policies: vec![
                policy(3, "Zeta", "falco", false),
                policy(2, "Alpha", "okta", true),
                policy(10, "Beta", "falco", false),
            ],
            rules: vec![rule("b", &[9, 4], &[9]), rule("a", &[7], &[])],
            macros: vec![
                Macro {
                    appends: vec![],
                    condition: "y".into(),
                    entries: vec![],
                    ids: vec![],
                    managed: vec![],
                    name: "z".into(),
                },
                Macro {
                    appends: vec![12],
                    condition: "x".into(),
                    entries: vec![],
                    ids: vec![4, 12],
                    managed: vec![4],
                    name: "m".into(),
                },
            ],
            lists: vec![List {
                appends: vec![],
                entries: vec![],
                ids: vec![7],
                items: vec!["z".into(), "a".into()],
                managed: vec![],
                name: "l".into(),
            }],
        }
    }

    #[test]
    fn entries_sort_by_id_and_an_older_snapshot_reads_them_empty() {
        let mut snapshot = snapshot();
        snapshot.macros[1].entries = vec![
            MacroEntry {
                id: 12,
                condition: "b".into(),
            },
            MacroEntry {
                id: 4,
                condition: "a".into(),
            },
        ];
        snapshot.lists[0].entries = vec![
            ListEntry {
                id: 9,
                items: vec!["y".into()],
            },
            ListEntry {
                id: 7,
                items: vec!["x".into()],
            },
        ];
        let sorted = snapshot.sorted();
        let ids: Vec<i64> = sorted.macros[0].entries.iter().map(|e| e.id).collect();
        assert_eq!(ids, [4, 12]);
        let ids: Vec<i64> = sorted.lists[0].entries.iter().map(|e| e.id).collect();
        assert_eq!(ids, [7, 9]);
        let old: Macro = serde_json::from_str(r#"{"condition": "x", "name": "m"}"#).unwrap();
        assert!(old.entries.is_empty());
        let old: List = serde_json::from_str(r#"{"items": [], "name": "l"}"#).unwrap();
        assert!(old.entries.is_empty());
    }

    #[test]
    fn policies_sort_by_id_and_the_rest_by_name() {
        let sorted = snapshot().sorted();
        let ids: Vec<i64> = sorted.policies.iter().map(|policy| policy.id).collect();
        assert_eq!(ids, [2, 3, 10]);
        let names: Vec<&str> = sorted.rules.iter().map(|rule| rule.name.as_str()).collect();
        assert_eq!(names, ["a", "b"]);
        assert_eq!(sorted.rules[1].ids, [4, 9]);
        let macros: Vec<&str> = sorted.macros.iter().map(|m| m.name.as_str()).collect();
        assert_eq!(macros, ["m", "z"]);
        // A list keeps the tenant's order of its items.
        assert_eq!(sorted.lists[0].items, ["z", "a"]);
    }

    #[test]
    fn the_files_have_sorted_keys_and_the_same_bytes_whatever_the_order_given() {
        let mut shuffled = snapshot();
        shuffled.policies.reverse();
        shuffled.rules.reverse();
        shuffled.macros.reverse();
        assert_eq!(snapshot().files(), shuffled.files());
        let files = snapshot().files();
        let names: Vec<&str> = files.iter().map(|(name, _)| *name).collect();
        assert_eq!(names, DATA_FILES);
        let (_, policies) = &files[0];
        assert!(policies.ends_with("}\n]\n"), "{policies}");
        assert!(
            policies.starts_with(
                "[\n  {\n    \"enabled\": true,\n    \"id\": 2,\n    \"managed\": true,\n    \
                 \"name\": \"Alpha\",\n    \"type\": \"okta\"\n  },"
            ),
            "{policies}"
        );
        let (_, rules) = &files[1];
        assert!(
            rules.contains(
                "\"ids\": [\n      4,\n      9\n    ],\n    \"name\": \"b\",\n    \
                 \"source\": \"syscall\",\n    \"tunings\": [\n      9\n    ]"
            ),
            "{rules}"
        );
        // Every object's keys are sorted, the meta's too.
        let meta = text(&Meta::new("t".into(), "eu3".into(), "u".into()));
        assert_eq!(
            meta,
            "{\n  \"taken\": \"t\",\n  \"tenant\": \"eu3\",\n  \"url\": \"u\"\n}\n"
        );
        for (_, text) in &files {
            let value: serde_json::Value = serde_json::from_str(text).unwrap();
            for item in value.as_array().unwrap() {
                let keys: Vec<&String> = item.as_object().unwrap().keys().collect();
                let mut sorted = keys.clone();
                sorted.sort();
                assert_eq!(keys, sorted);
            }
        }
    }

    #[test]
    fn a_snapshot_taken_before_falco_1_0_reads_with_no_ids() {
        let read: Vec<Macro> =
            serde_json::from_str(r#"[{"condition": "x", "name": "m"}]"#).unwrap();
        assert_eq!(read[0].condition, "x");
        assert!(read[0].ids.is_empty() && read[0].appends.is_empty() && read[0].managed.is_empty());
        let read: Vec<List> = serde_json::from_str(r#"[{"items": ["a"], "name": "l"}]"#).unwrap();
        assert_eq!(read[0].items, ["a"]);
        assert!(read[0].ids.is_empty());
    }

    #[test]
    fn a_macro_records_its_entries_ids_under_sorted_keys() {
        let mut snapshot = snapshot();
        snapshot.macros[1].entries = vec![
            MacroEntry {
                id: 12,
                condition: "b".into(),
            },
            MacroEntry {
                id: 4,
                condition: "a".into(),
            },
        ];
        let files = snapshot.files();
        let (_, macros) = &files[2];
        assert!(
            macros.contains(
                "\"appends\": [\n      12\n    ],\n    \"condition\": \"x\",\n    \
                 \"entries\": [\n      {\n        \"condition\": \"a\",\n        \"id\": 4\n      },\n      \
                 {\n        \"condition\": \"b\",\n        \"id\": 12\n      }\n    ],\n    \
                 \"ids\": [\n      4,\n      12\n    ],\n    \"managed\": [\n      4\n    ],\n    \
                 \"name\": \"m\""
            ),
            "{macros}"
        );
    }

    #[test]
    fn counts_and_lookups() {
        let snapshot = snapshot();
        assert_eq!(
            snapshot.counts(),
            Counts {
                policies: 3,
                rules: 2,
                macros: 2,
                lists: 1,
            }
        );
        assert_eq!(snapshot.policies_of("falco").count(), 2);
        assert_eq!(snapshot.policies_of("okta").count(), 1);
        assert_eq!(snapshot.policy(2).map(|p| p.name.as_str()), Some("Alpha"));
        assert!(snapshot.policy(99).is_none());
        assert_eq!(
            snapshot.rule("b").map(|rule| rule.tunings.clone()),
            Some(vec![9])
        );
        assert!(snapshot.rule("c").is_none());
    }

    #[test]
    fn only_a_plain_name_names_a_folder() {
        for good in [
            "eu3", "prod-eu", "Prod EU", "é", "console", "com10", "nul-eu", "a.b",
        ] {
            assert!(is_folder_name(good), "{good}");
        }
        for bad in [
            "", ".", "..", ".hidden", "a/b", "a\\b", "c:", "a\nb", "a<b", "a>b", "a\"b", "a|b",
            "a?b", "a*b", "prod.", "prod ", "CON", "con", "Nul.json", "com1", "LPT9", "aux .x",
        ] {
            assert!(!is_folder_name(bad), "{bad:?}");
        }
    }

    fn written(snapshot: &Snapshot, tenant: &str) -> MemoryFs {
        let root = Path::new("/ws");
        let fs = MemoryFs::new();
        for (name, text) in snapshot.files() {
            fs.write(folder(root, tenant).join(name), text);
        }
        let meta = Meta::new(
            "2026-12-10T00:00:00Z".into(),
            tenant.into(),
            "https://sysdig.invalid".into(),
        );
        fs.write(folder(root, tenant).join(META_FILE), text(&meta));
        fs
    }

    #[test]
    fn a_snapshot_reads_back_as_written() {
        let fs = written(&snapshot(), "eu3");
        let root = Path::new("/ws");
        let (read_back, meta) = read(&fs, root, "eu3").unwrap().unwrap();
        assert_eq!(read_back, snapshot().sorted());
        assert_eq!(meta.tenant, "eu3");
        assert_eq!(meta.url, "https://sysdig.invalid");
        assert_eq!(tenants(&fs, root), ["eu3"]);
        assert_eq!(read(&fs, root, "other").unwrap(), None);
        assert!(matches!(
            read(&fs, root, "../x"),
            Err(SnapshotError::Name(_))
        ));
    }

    /// #3493: what each snapshotted tenant defines, by name; a snapshot
    /// that does not read is left out.
    #[test]
    fn tenant_names_hold_each_snapshots_macros_lists_and_rules() {
        let root = Path::new("/ws");
        let fs = written(&snapshot(), "eu3");
        fs.write(folder(root, "broken").join(META_FILE), "{");
        let mut unread = Vec::new();
        let names = tenant_names(&fs, root, |tenant, _| unread.push(tenant.to_owned()));
        assert_eq!(names.keys().collect::<Vec<_>>(), ["eu3"]);
        // The snapshot that does not read is reported, not dropped quietly.
        assert_eq!(unread, ["broken"]);
        let eu3 = &names["eu3"];
        let macros: Vec<(&str, &str)> = eu3
            .macros
            .iter()
            .map(|(name, condition)| (name.as_str(), condition.as_str()))
            .collect();
        assert_eq!(macros, [("m", "x"), ("z", "y")]);
        assert_eq!(eu3.lists["l"], ["z", "a"]);
        assert_eq!(eu3.rules.iter().collect::<Vec<_>>(), ["a", "b"]);
        assert!(tenant_names(&MemoryFs::new(), root, |_, _| {}).is_empty());
    }

    /// The snapshot's entries reach the names with their append flag (the
    /// ids among `appends`); a name with none has none.
    #[test]
    fn names_carry_each_entry_of_a_name_with_its_append_flag() {
        let mut snapshot = snapshot();
        snapshot.macros[1].entries = vec![
            MacroEntry {
                condition: "x".into(),
                id: 4,
            },
            MacroEntry {
                condition: "or y".into(),
                id: 12,
            },
        ];
        snapshot.lists[0].entries = vec![ListEntry {
            id: 7,
            items: vec!["z".into()],
        }];
        let names = snapshot.names();
        let entries = &names.macro_entries["m"];
        assert_eq!(
            entries
                .iter()
                .map(|e| (e.id, e.append, e.condition.as_str()))
                .collect::<Vec<_>>(),
            [(4, false, "x"), (12, true, "or y")]
        );
        let list = &names.list_entries["l"];
        assert_eq!(list[0].items, ["z"]);
        assert_eq!(list[0].condition, "");
        assert!(!list[0].append);
        // A name without entries (an older snapshot) has none.
        assert!(!names.macro_entries.contains_key("z"));
        assert_eq!(names.macro_entries.len(), 1);
        assert_eq!(names.list_entries.len(), 1);
    }

    /// sysdig-falco 1.0, Deployment state: the tenant's state file says which
    /// entries deploy wrote, by kind, name, append flag and id.
    #[test]
    fn the_state_file_records_the_entries_deploy_wrote() {
        let root = Path::new("/ws");
        let fs = written(&snapshot(), "eu3");
        fs.write(
            "/ws/.opentide/states/sysdig-falco/eu3.json",
            r#"{"entries":[{"append":false,"id":"9","kind":"list","name":"l"},{"append":true,"id":"12","kind":"macro","name":"m","version":1}],"schema":"sysdig.falco.state::1.0","tenant":"eu3"}"#,
        );
        let names = tenant_names(&fs, root, |_, _| {});
        let recorded: Vec<(&str, bool, i64)> = names["eu3"]
            .recorded
            .iter()
            .map(|r| (r.name.as_str(), r.append, r.id))
            .collect();
        assert_eq!(recorded, [("l", false, 9), ("m", true, 12)]);
        // Not JSON: nothing is recorded.
        fs.write("/ws/.opentide/states/sysdig-falco/eu3.json", "{");
        assert!(
            tenant_names(&fs, root, |_, _| {})["eu3"]
                .recorded
                .is_empty()
        );
    }

    /// sysdig-falco 1.3, "Pull-request staging": what the tenant's inflight
    /// record binds is the workspace's too, after the state file's; a record
    /// that does not read adds nothing, and the state file still counts.
    #[test]
    fn the_inflight_record_records_what_a_pull_request_created() {
        let root = Path::new("/ws");
        let fs = written(&snapshot(), "eu3");
        fs.write(
            "/ws/.opentide/states/sysdig-falco/eu3.json",
            r#"{"entries":[{"append":false,"id":"9","kind":"list","name":"l"}],"schema":"sysdig.falco.state::1.0","tenant":"eu3"}"#,
        );
        let record = "/ws/.opentide/inflight/sysdig-falco/eu3.json";
        fs.write(
            record,
            r#"{"entries":[{"append":false,"changes":[{"number":4,"platform":"github","recorded_at":"2026-12-21T10:15:00+00:00","url":"https://github.com/o/r/pull/4"}],"id":"12","kind":"macro","name":"m","version":1}],"schema":"sysdig.falco.inflight::1.0","tenant":"eu3"}"#,
        );
        let recorded = |fs: &crate::fs::MemoryFs| -> Vec<(String, bool, i64)> {
            tenant_names(fs, root, |_, _| {})["eu3"]
                .recorded
                .iter()
                .map(|r| (r.name.clone(), r.append, r.id))
                .collect()
        };
        assert_eq!(
            recorded(&fs),
            [("l".to_owned(), false, 9), ("m".to_owned(), false, 12)]
        );
        fs.write(record, "{");
        assert_eq!(recorded(&fs), [("l".to_owned(), false, 9)]);
    }

    /// deployment-state 1.46, "Tenants of one backend" (#4633): a base of the
    /// snapshot that another tenant's state file or record names by the same
    /// id is the workspace's. An append, another id and a name the snapshot
    /// does not hold add nothing.
    #[test]
    fn a_base_another_tenants_files_name_by_its_id_is_recorded() {
        let root = Path::new("/ws");
        let mut snapshot = snapshot();
        snapshot.macros[0].name = "m".into();
        snapshot.macros[0].entries = vec![
            MacroEntry {
                condition: "x".into(),
                id: 4,
            },
            MacroEntry {
                condition: "or y".into(),
                id: 12,
            },
        ];
        snapshot.lists[0].name = "l".into();
        snapshot.lists[0].entries = vec![ListEntry {
            id: 7,
            items: vec!["z".into()],
        }];
        let fs = written(&snapshot, "eu3");
        let recorded = |fs: &crate::fs::MemoryFs| -> Vec<(String, bool, i64)> {
            tenant_names(fs, root, |_, _| {})["eu3"]
                .recorded
                .iter()
                .map(|r| (r.name.clone(), r.append, r.id))
                .collect()
        };
        let state = |list: &str, base: &str| {
            format!(
                r#"{{"entries":[{{"append":false,"id":"{list}","kind":"list","name":"l"}},{{"append":false,"id":"{base}","kind":"macro","name":"m"}},{{"append":true,"id":"12","kind":"macro","name":"m"}},{{"append":false,"id":"4","kind":"macro","name":"n"}}],"schema":"sysdig.falco.state::1.0","tenant":"stage"}}"#
            )
        };
        let path = "/ws/.opentide/states/sysdig-falco/stage.json";
        fs.write(path, state("7", "4"));
        assert_eq!(
            recorded(&fs),
            [("l".to_owned(), false, 7), ("m".to_owned(), false, 4)]
        );
        // Another backend's: its ids are its own.
        fs.write(path, state("70", "40"));
        assert_eq!(recorded(&fs), []);
        fs.write(
            "/ws/.opentide/inflight/sysdig-falco/lab.json",
            r#"{"entries":[{"append":false,"changes":[{"number":4,"platform":"github","recorded_at":"2026-12-21T10:15:00+00:00","url":"https://github.com/o/r/pull/4"}],"id":"4","kind":"macro","name":"m","version":1}],"schema":"sysdig.falco.inflight::1.0","tenant":"lab"}"#,
        );
        assert_eq!(recorded(&fs), [("m".to_owned(), false, 4)]);
    }

    #[test]
    fn the_policies_read_alone() {
        let root = Path::new("/ws");
        let fs = written(&snapshot(), "eu3");
        let policies = policies(&fs, root, "eu3").unwrap().unwrap();
        assert_eq!(policies, snapshot().sorted().policies);
        assert_eq!(super::policies(&fs, root, "lab").unwrap(), None);
        assert!(matches!(
            super::policies(&fs, root, "../x"),
            Err(SnapshotError::Name(_))
        ));
        fs.remove(folder(root, "eu3").join("rules.json"));
        assert!(super::policies(&fs, root, "eu3").is_ok());
        fs.remove(folder(root, "eu3").join("policies.json"));
        assert!(matches!(
            super::policies(&fs, root, "eu3"),
            Err(SnapshotError::Read { .. })
        ));
        fs.write(folder(root, "eu3").join("policies.json"), "{");
        assert!(matches!(
            super::policies(&fs, root, "eu3"),
            Err(SnapshotError::Parse { .. })
        ));
    }

    #[test]
    fn a_url_with_credentials_reads_back_without_them() {
        let root = Path::new("/ws");
        let fs = written(&snapshot(), "eu3");
        let meta = Meta::new(
            "2026-12-10T00:00:00Z".into(),
            "eu3".into(),
            "https://user:secret@sysdig.invalid/api/?token=t#f".into(),
        );
        fs.write(folder(root, "eu3").join(META_FILE), text(&meta));
        let (_, meta) = read(&fs, root, "eu3").unwrap().unwrap();
        assert_eq!(meta.url, "https://sysdig.invalid/api");
    }

    #[test]
    fn a_shown_url_drops_credentials_and_a_trailing_slash() {
        assert_eq!(
            shown_url(" https://u:p@app.eu3.sysdig.com/?q=1#x "),
            "https://app.eu3.sysdig.com"
        );
        assert_eq!(
            shown_url("https://app.eu3.sysdig.com"),
            "https://app.eu3.sysdig.com"
        );
        assert_eq!(shown_url("https://u@host:8443/a/"), "https://host:8443/a");
        assert_eq!(shown_url("u:p@not a url"), "");
        assert_eq!(shown_url("user:secret@sysdig.invalid"), "");
        assert_eq!(shown_url("ftp://u:p@host/"), "");
        assert_eq!(shown_url("http://127.0.0.1:8080/"), "http://127.0.0.1:8080");
    }

    #[test]
    fn only_a_folder_a_tenant_can_name_is_a_tenant() {
        let root = Path::new("/ws");
        let fs = written(&snapshot(), "eu3");
        let base = root.join(OPENTIDE_DIR).join(FOLDER);
        fs.write(base.join("README.md"), "not a tenant");
        fs.create_dir(base.join(".hidden"));
        fs.write(base.join(".hidden").join(META_FILE), "{}");
        fs.write(base.join("lab").join(META_FILE), "{}");
        // A folder without meta.json has no snapshot: read answers None.
        fs.create_dir(base.join("stale"));
        fs.write(base.join("half").join("policies.json"), "[]");
        // A meta.json that is a folder is not a snapshot either.
        fs.create_dir(base.join("odd").join(META_FILE));
        assert_eq!(tenants(&fs, root), ["eu3", "lab"]);
        assert_eq!(read(&fs, root, "stale").unwrap(), None);
    }

    #[test]
    fn a_meta_that_cannot_be_read_is_an_error_not_no_snapshot() {
        let root = Path::new("/ws");
        let fs = MemoryFs::new();
        // A folder where meta.json should be: read fails, and not as
        // NotFound.
        fs.create_dir(folder(root, "eu3").join(META_FILE));
        assert!(matches!(
            read(&fs, root, "eu3"),
            Err(SnapshotError::Read { .. })
        ));
    }

    #[test]
    fn a_missing_or_broken_data_file_is_an_error_naming_it() {
        let root = Path::new("/ws");
        let meta = text(&Meta::default());
        let fs = MemoryFs::new();
        fs.write(folder(root, "eu3").join(META_FILE), meta.clone());
        let error = read(&fs, root, "eu3").unwrap_err();
        assert_eq!(
            error.to_string(),
            ".opentide/catalogs/sysdig/eu3/policies.json: missing: run opentide sync sysdig again"
        );
        let fs = MemoryFs::new();
        fs.write(folder(root, "eu3").join(META_FILE), meta);
        fs.write(folder(root, "eu3").join("policies.json"), "{");
        let error = read(&fs, root, "eu3").unwrap_err();
        assert!(
            error.to_string().starts_with(
                ".opentide/catalogs/sysdig/eu3/policies.json is not a Sysdig snapshot file"
            ),
            "{error}"
        );
    }
}
