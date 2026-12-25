//! `opentide deploy replay-state <state_commit>` (RFC 0010, #548): replays
//! one commit's deployment-state changes onto the current checkout.
//!
//! The production write-back the generated CI pipelines run falls back to
//! pushing the deployment state alone when its rule files conflict with a
//! concurrent merge. Copying this run's `.opentide/states/deployment/` over
//! the tip would revert shards other runs updated and resurrect shards that
//! were deleted, so only what *state_commit* changed relative to its parent is
//! applied, per platform and tenant:
//!
//! - a binding this run added or changed is set on the tip's shard;
//! - a binding this run removed is removed from it, and a shard left with no
//!   binding is deleted;
//! - every binding this run did not touch keeps the tip's value.
//!
//! When a concurrent run changed the same binding to a different id, this
//! run's id is kept (the newest record of what this run created) and both ids
//! are printed as `deployment_state_conflict`, so the duplicate can be
//! cleaned up.
//!
//! The inflight records under `.opentide/inflight/` (deployment, Sysdig
//! Falco, Splunk macros) are replayed the same way, per binding and change
//! (`opentide_workspace::state::replay`); `written` and `removed` list the
//! shards and records alike.
//!
//! The applied exclusions (`.opentide/states/exclusions/`) are replayed per
//! platform and tenant: this run's list replaces the tip's, with no conflict.

use std::collections::BTreeSet;
use std::path::Path;

use indexmap::IndexMap;
use opentide_compile::git::GitError;
use opentide_workspace::OsFs;

use super::deploy_state::{Shard, StateError};
use super::result::{ExitCode, Status};
use super::{Report, counted};
use crate::env::Env;
use crate::envelope::Failure;
use crate::json::{Json, Object};

/// The deployment-state folder, relative to the repository root.
pub const DEPLOYMENT_STATES: &str = ".opentide/states/deployment";

/// The inflight id records' folder, relative to the repository root.
pub const RECORDS: &str = ".opentide/inflight/deployment";

/// The Sysdig Falco definitions' inflight records' folder.
pub const FALCO_RECORDS: &str = ".opentide/inflight/sysdig-falco";

/// The Splunk search macros' inflight records' folder.
pub const MACROS_RECORDS: &str = ".opentide/inflight/splunk-macros";

/// What the replay changed.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Replayed {
    /// Shards written, by path relative to the root.
    pub written: Vec<String>,
    /// Shards removed (no binding left).
    pub removed: Vec<String>,
    /// One `deployment_state_conflict` line per binding a concurrent run changed too.
    pub conflicts: Vec<String>,
}

impl Replayed {
    /// Notes *path* as written, or removed when *empty*.
    fn note(&mut self, path: &str, empty: bool) {
        if empty {
            self.removed.push(path.to_owned());
        } else {
            self.written.push(path.to_owned());
        }
    }
}

/// Why the replay could not run.
#[derive(Debug)]
pub enum ReplayError {
    /// Git failed: its words.
    Git(String),
    /// A shard does not read.
    State(StateError),
    /// A file could not be written.
    Io(std::io::Error),
}

impl std::fmt::Display for ReplayError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Git(message) => f.write_str(message),
            Self::State(error) => write!(f, "{error}"),
            Self::Io(error) => write!(f, "{error}"),
        }
    }
}

/// A shard as one side of the commit held it, written into *scratch* to be
/// read with the shard's own checks; an empty state where it held nothing.
fn state_at(bytes: Option<&[u8]>, path: &str, scratch: &Path) -> Result<Shard, ReplayError> {
    let name = Path::new(path)
        .file_name()
        .map(|name| name.to_string_lossy().into_owned())
        .unwrap_or_default();
    let stem = name.strip_suffix(".json").unwrap_or(&name).to_owned();
    let target = scratch.join(&name);
    match bytes {
        Some(bytes) => {
            std::fs::create_dir_all(scratch).map_err(ReplayError::Io)?;
            std::fs::write(&target, bytes).map_err(ReplayError::Io)?;
            Shard::from_file(&OsFs, &target, None).map_err(ReplayError::State)
        }
        None => Ok(empty(target, stem)),
    }
}

fn empty(path: std::path::PathBuf, object_uuid: String) -> Shard {
    Shard {
        path,
        object_uuid,
        platforms: IndexMap::new(),
        sysdig: serde_json::Map::new(),
        extra: serde_json::Map::new(),
        exists: false,
    }
}

/// One binding as a replay compares it: the id, and the Sysdig object form
/// beside it (its name and policies, #3448), so a run that only changed a
/// rule's policies is replayed too.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Bound {
    id: String,
    sysdig: Option<opentide_workspace::state::sysdig::SysdigBinding>,
}

/// Every `(platform, tenant)` binding of *shard*, with its id.
fn bindings(shard: &Shard) -> IndexMap<(String, String), Bound> {
    shard
        .platforms
        .iter()
        .flat_map(|(platform, tenants)| {
            tenants.iter().map(move |(tenant, id)| {
                let sysdig = (platform == opentide_workspace::state::sysdig::PLATFORM)
                    .then(|| shard.sysdig_binding(tenant))
                    .flatten();
                (
                    (platform.clone(), tenant.clone()),
                    Bound {
                        id: id.clone(),
                        sysdig,
                    },
                )
            })
        })
        .collect()
}

/// An optional binding as the conflict line prints it: its id quoted, or
/// `null`.
fn shown(value: Option<&Bound>) -> String {
    value.map_or_else(|| "null".to_owned(), |value| format!("{:?}", value.id))
}

/// A private folder under the system's temporary directory, removed when dropped.
struct Scratch(std::path::PathBuf);

impl Scratch {
    fn new() -> std::io::Result<Self> {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |elapsed| elapsed.as_nanos());
        let dir = std::env::temp_dir().join(format!(
            "opentide-replay-state-{}-{nanos}",
            std::process::id()
        ));
        std::fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Applies *state_commit*'s deployment-state delta to the working tree at *root*.
#[expect(
    clippy::case_sensitive_file_extension_comparisons,
    reason = "a shard is named <uuid>.json in lower case; git lists the paths as committed"
)]
pub fn replay(root: &Path, env: &Env, state_commit: &str) -> Result<Replayed, ReplayError> {
    // The checkout is the one git would find with the run's environment
    // (`GIT_DIR`, `GIT_WORK_TREE`, `GIT_CEILING_DIRECTORIES`).
    let lookup = |name: &str| env.get(name).map(std::ffi::OsString::from);
    let changes =
        opentide_compile::git::commit_changes(root, &lookup, state_commit, DEPLOYMENT_STATES)
            .map_err(|error| {
                ReplayError::Git(match error {
                    GitError::MissingCheckout(searched) => format!(
                        "no git checkout was found from {}",
                        dunce::simplified(&searched).display()
                    ),
                    other => other.message(),
                })
            })?;
    let scratch = Scratch::new().map_err(ReplayError::Io)?;
    let mut result = Replayed::default();
    for change in changes
        .iter()
        .filter(|change| change.path.ends_with(".json"))
    {
        let path = change.path.as_str();
        let base = bindings(&state_at(
            change.before.as_deref(),
            path,
            &scratch.path().join("base"),
        )?);
        let ours_state = state_at(change.after.as_deref(), path, &scratch.path().join("ours"))?;
        let ours = bindings(&ours_state);
        let tip_path = root.join(path);
        let stem = Path::new(path)
            .file_stem()
            .map(|stem| stem.to_string_lossy().into_owned())
            .unwrap_or_default();
        let mut tip = if tip_path.is_file() {
            Shard::from_file(&OsFs, &tip_path, None).map_err(ReplayError::State)?
        } else {
            empty(tip_path.clone(), stem)
        };
        let tip_bindings = bindings(&tip);
        let keys: BTreeSet<&(String, String)> = base.keys().chain(ours.keys()).collect();
        for key in keys {
            if base.get(key) == ours.get(key) {
                continue;
            }
            let (platform, tenant) = key;
            let theirs = tip_bindings.get(key);
            // A conflict is a different id; a concurrent change of a Sysdig
            // binding's policies alone is replaced by this run's.
            let id = |bound: Option<&Bound>| bound.map(|bound| bound.id.clone());
            if id(theirs) != id(base.get(key)) && id(theirs) != id(ours.get(key)) {
                result.conflicts.push(format!(
                    "deployment_state_conflict {path} {platform}/{tenant}: kept {}, the default \
                     branch had {}",
                    shown(ours.get(key)),
                    shown(theirs)
                ));
            }
            match ours.get(key) {
                Some(Bound {
                    sysdig: Some(binding),
                    ..
                }) => {
                    tip.set_sysdig(tenant, binding)
                        .map_err(ReplayError::State)?;
                }
                Some(Bound { id, sysdig: None }) => {
                    tip.platforms
                        .entry(platform.clone())
                        .or_default()
                        .insert(tenant.clone(), id.clone());
                }
                None => {
                    tip.unbind(platform, tenant);
                }
            }
        }
        for (key, value) in &ours_state.extra {
            tip.extra
                .entry(key.clone())
                .or_insert_with(|| value.clone());
        }
        if let Some(parent) = tip.path.parent() {
            std::fs::create_dir_all(parent).map_err(ReplayError::Io)?;
        }
        tip.save(&opentide_workspace::OsFs)
            .map_err(ReplayError::Io)?;
        if tip.platforms.is_empty() {
            result.removed.push(path.to_owned());
        } else {
            result.written.push(path.to_owned());
        }
    }
    replay_falco(root, &lookup, state_commit, &mut result)?;
    replay_splunk_macros(root, &lookup, state_commit, &mut result)?;
    replay_exclusions(root, &lookup, state_commit, &mut result)?;
    replay_records(root, &lookup, state_commit, &mut result)?;
    Ok(result)
}

/// The inflight records (`.opentide/inflight/deployment/`,
/// `.opentide/inflight/sysdig-falco/`, `.opentide/inflight/splunk-macros/`,
/// deployment-state "Concurrency"): each file *state_commit* changed is
/// replayed per binding and per change onto the tip's
/// ([`opentide_workspace::state::replay`]). A side that does not read fails
/// the replay: nothing is guessed.
fn replay_records(
    root: &Path,
    lookup: &dyn Fn(&str) -> Option<std::ffi::OsString>,
    state_commit: &str,
    result: &mut Replayed,
) -> Result<(), ReplayError> {
    use opentide_workspace::MemoryFs;
    use opentide_workspace::state::inflight::{DeploymentRecord, FalcoRecord, MacrosRecord};
    use opentide_workspace::state::replay;
    let changed = |folder: &str| json_changes(root, lookup, state_commit, folder);
    let stem = |path: &str| {
        Path::new(path)
            .file_stem()
            .map(|stem| stem.to_string_lossy().into_owned())
            .unwrap_or_default()
    };
    let text = |bytes: &[u8], path: &str| {
        String::from_utf8(bytes.to_vec()).map_err(|_| {
            ReplayError::State(StateError::new(
                "deployment_state_shape",
                format!("{path} is not UTF-8"),
            ))
        })
    };
    let mut conflicts = Vec::new();
    for change in changed(RECORDS)? {
        let path = change.path.as_str();
        let uuid = stem(path);
        // Each side is read at its repository path, so a side that does not
        // read is reported there.
        let side = |bytes: Option<&[u8]>| -> Result<DeploymentRecord, ReplayError> {
            let fs = MemoryFs::new();
            let Some(bytes) = bytes else {
                return DeploymentRecord::load(&fs, root, &uuid).map_err(ReplayError::State);
            };
            let target = root.join(path);
            fs.write(&target, text(bytes, path)?);
            DeploymentRecord::from_file(&fs, &target, None).map_err(ReplayError::State)
        };
        let base = side(change.before.as_deref())?;
        let ours = side(change.after.as_deref())?;
        let mut tip = DeploymentRecord::load(&OsFs, root, &uuid).map_err(ReplayError::State)?;
        conflicts.extend(
            replay::replay_deployment(&base, &ours, &mut tip, path).map_err(ReplayError::State)?,
        );
        save(&tip.path.clone(), || tip.save(&OsFs))?;
        result.note(path, tip.is_empty());
    }
    for change in changed(FALCO_RECORDS)? {
        let path = change.path.as_str();
        let tenant = stem(path);
        let side = |bytes: Option<&[u8]>| -> Result<FalcoRecord, ReplayError> {
            match bytes {
                Some(bytes) => FalcoRecord::from_file(&root.join(path), &text(bytes, path)?)
                    .map_err(ReplayError::State),
                None => {
                    FalcoRecord::load(&MemoryFs::new(), root, &tenant).map_err(ReplayError::State)
                }
            }
        };
        let (base, ours) = (
            side(change.before.as_deref())?,
            side(change.after.as_deref())?,
        );
        let mut tip = FalcoRecord::load(&OsFs, root, &tenant).map_err(ReplayError::State)?;
        conflicts.extend(
            replay::replay_falco(&base, &ours, &mut tip, path).map_err(ReplayError::State)?,
        );
        save(&tip.path.clone(), || tip.save(&OsFs))?;
        result.note(path, tip.is_empty());
    }
    for change in changed(MACROS_RECORDS)? {
        let path = change.path.as_str();
        let tenant = stem(path);
        let side = |bytes: Option<&[u8]>| -> Result<MacrosRecord, ReplayError> {
            match bytes {
                Some(bytes) => MacrosRecord::from_file(&root.join(path), &text(bytes, path)?)
                    .map_err(ReplayError::State),
                None => {
                    MacrosRecord::load(&MemoryFs::new(), root, &tenant).map_err(ReplayError::State)
                }
            }
        };
        let (base, ours) = (
            side(change.before.as_deref())?,
            side(change.after.as_deref())?,
        );
        let mut tip = MacrosRecord::load(&OsFs, root, &tenant).map_err(ReplayError::State)?;
        conflicts.extend(
            replay::replay_macros(&base, &ours, &mut tip, path).map_err(ReplayError::State)?,
        );
        save(&tip.path.clone(), || tip.save(&OsFs))?;
        result.note(path, tip.is_empty());
    }
    result.conflicts.extend(conflicts);
    Ok(())
}

/// The JSON files *state_commit* changed under *folder*.
#[expect(
    clippy::case_sensitive_file_extension_comparisons,
    reason = "a record is named <uuid>.json or <tenant>.json in lower case; git lists the paths as committed"
)]
fn json_changes(
    root: &Path,
    lookup: &dyn Fn(&str) -> Option<std::ffi::OsString>,
    state_commit: &str,
    folder: &str,
) -> Result<Vec<opentide_compile::git::CommitChange>, ReplayError> {
    opentide_compile::git::commit_changes(root, lookup, state_commit, folder)
        .map(|changes| {
            changes
                .into_iter()
                .filter(|change| change.path.ends_with(".json"))
                .collect()
        })
        .map_err(|error| ReplayError::Git(error.message()))
}

/// Writes a record with *write*, its folder created first.
fn save(path: &Path, write: impl FnOnce() -> std::io::Result<()>) -> Result<(), ReplayError> {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).map_err(ReplayError::Io)?;
    }
    write().map_err(ReplayError::Io)
}

/// The Sysdig Falco definitions' state files (`.opentide/states/sysdig-falco/`,
/// deployment-state 1.16): the same replay, per entry, by (kind, name,
/// append): an entry this run added or changed is set on the tip's file, one
/// it removed is removed (a file left with no entry is deleted), and every
/// entry it did not touch keeps the tip's value.
#[expect(
    clippy::case_sensitive_file_extension_comparisons,
    reason = "a state file is named <tenant>.json in lower case; git lists the paths as committed"
)]
fn replay_falco(
    root: &Path,
    lookup: &dyn Fn(&str) -> Option<std::ffi::OsString>,
    state_commit: &str,
    result: &mut Replayed,
) -> Result<(), ReplayError> {
    use opentide_workspace::sysdig_falco::{self, Key, State, StateEntry};
    let changes =
        opentide_compile::git::commit_changes(root, lookup, state_commit, sysdig_falco::STATE_DIR)
            .map_err(|error| ReplayError::Git(error.message()))?;
    let entries = |bytes: Option<&[u8]>| -> IndexMap<Key, StateEntry> {
        bytes
            .and_then(|bytes| serde_json::from_slice::<State>(bytes).ok())
            .map(|state| {
                state
                    .entries
                    .into_iter()
                    .filter_map(|entry| Some((entry.key()?, entry)))
                    .collect()
            })
            .unwrap_or_default()
    };
    for change in changes
        .iter()
        .filter(|change| change.path.ends_with(".json"))
    {
        let path = change.path.as_str();
        let tenant = Path::new(path)
            .file_stem()
            .map(|stem| stem.to_string_lossy().into_owned())
            .unwrap_or_default();
        let base = entries(change.before.as_deref());
        let ours = entries(change.after.as_deref());
        let mut tip = sysdig_falco::load_state(&OsFs, root, &tenant).map_err(ReplayError::State)?;
        let keys: BTreeSet<&Key> = base.keys().chain(ours.keys()).collect();
        for key in keys {
            if base.get(key) == ours.get(key) {
                continue;
            }
            let theirs = tip.get(key).map(|entry| entry.id.clone());
            let id = |entry: Option<&StateEntry>| entry.map(|entry| entry.id.clone());
            if theirs != id(base.get(key)) && theirs != id(ours.get(key)) {
                result.conflicts.push(format!(
                    "deployment_state_conflict {path} {}/{}: kept {:?}, the default branch had {:?}",
                    key.kind.as_str(),
                    key.name,
                    id(ours.get(key)),
                    theirs
                ));
            }
            match ours.get(key) {
                Some(entry) => tip.put(entry.clone()),
                None => {
                    tip.remove(key);
                }
            }
        }
        sysdig_falco::save_state(&OsFs, root, &tip).map_err(ReplayError::Io)?;
        if tip.entries.is_empty() {
            result.removed.push(path.to_owned());
        } else {
            result.written.push(path.to_owned());
        }
    }
    Ok(())
}

/// The applied exclusions (`.opentide/states/exclusions/`, deployment-state
/// 1.37): the same replay, per (platform, tenant). This run's list replaces
/// the tip's, with no conflict: the later deploy is what the tenant holds. A
/// file that does not read on either side or at the tip holds nothing.
#[expect(
    clippy::case_sensitive_file_extension_comparisons,
    reason = "a record is named <uuid>.json in lower case; git lists the paths as committed"
)]
fn replay_exclusions(
    root: &Path,
    lookup: &dyn Fn(&str) -> Option<std::ffi::OsString>,
    state_commit: &str,
    result: &mut Replayed,
) -> Result<(), ReplayError> {
    use opentide_workspace::state::exclusions::{self, Record};
    let changes =
        opentide_compile::git::commit_changes(root, lookup, state_commit, exclusions::STATE_DIR)
            .map_err(|error| ReplayError::Git(error.message()))?;
    for change in changes
        .iter()
        .filter(|change| change.path.ends_with(".json"))
    {
        let path = change.path.as_str();
        let uuid = Path::new(path)
            .file_stem()
            .map(|stem| stem.to_string_lossy().into_owned())
            .unwrap_or_default();
        let side = |bytes: Option<&[u8]>| {
            bytes
                .and_then(|bytes| Record::parse(bytes, &uuid).ok())
                .unwrap_or_else(|| Record::new(&uuid))
        };
        let base = side(change.before.as_deref());
        let ours = side(change.after.as_deref());
        let keys: BTreeSet<(&String, &String)> = base
            .platforms
            .iter()
            .chain(&ours.platforms)
            .flat_map(|(platform, tenants)| tenants.keys().map(move |tenant| (platform, tenant)))
            .collect();
        for (platform, tenant) in keys {
            let held = ours.get(platform, tenant);
            if base.get(platform, tenant) == held {
                continue;
            }
            exclusions::write(&OsFs, root, &uuid, platform, tenant, held.to_vec())
                .map_err(|error| ReplayError::Io(error.error))?;
        }
        result.note(path, !root.join(path).is_file());
    }
    Ok(())
}

/// The Splunk search macros' state files (`.opentide/states/splunk-macros/`,
/// deployment-state 1.19): the same replay, per entry, by (app, name,
/// arity): an entry this run added or changed is set on the tip's file, one
/// it removed is removed (a file left with no entry is deleted), and every
/// entry it did not touch keeps the tip's value. A macro has no vendor id
/// that two runs could each have created, so an entry both sides changed is
/// no conflict: this run's, the last write it read back, is kept, and the
/// next deploy reports a later write as `splunk_macro_changed`.
#[expect(
    clippy::case_sensitive_file_extension_comparisons,
    reason = "a state file is named <tenant>.json in lower case; git lists the paths as committed"
)]
fn replay_splunk_macros(
    root: &Path,
    lookup: &dyn Fn(&str) -> Option<std::ffi::OsString>,
    state_commit: &str,
    result: &mut Replayed,
) -> Result<(), ReplayError> {
    use opentide_connectors::splunk::macros::{self as wire, Identity, MacroState, StateEntry};
    let changes =
        opentide_compile::git::commit_changes(root, lookup, state_commit, wire::STATE_DIR)
            .map_err(|error| ReplayError::Git(error.message()))?;
    let entries = |bytes: Option<&[u8]>| -> IndexMap<Identity, StateEntry> {
        bytes
            .and_then(|bytes| serde_json::from_slice::<MacroState>(bytes).ok())
            .map(|state| {
                state
                    .entries
                    .into_iter()
                    .map(|entry| (entry.identity(), entry))
                    .collect()
            })
            .unwrap_or_default()
    };
    for change in changes
        .iter()
        .filter(|change| change.path.ends_with(".json"))
    {
        let path = change.path.as_str();
        let tenant = Path::new(path)
            .file_stem()
            .map(|stem| stem.to_string_lossy().into_owned())
            .unwrap_or_default();
        let base = entries(change.before.as_deref());
        let ours = entries(change.after.as_deref());
        let mut tip = wire::load_state(&OsFs, root, &tenant).map_err(ReplayError::State)?;
        let identities: BTreeSet<&Identity> = base.keys().chain(ours.keys()).collect();
        for identity in identities {
            if base.get(identity) == ours.get(identity) {
                continue;
            }
            match ours.get(identity) {
                Some(entry) => tip.put(entry.clone()),
                None => {
                    tip.remove(identity);
                }
            }
        }
        wire::save_state(&OsFs, root, &tip).map_err(ReplayError::Io)?;
        if tip.entries.is_empty() {
            result.removed.push(path.to_owned());
        } else {
            result.written.push(path.to_owned());
        }
    }
    Ok(())
}

/// The command's name in its `--json` document.
pub const COMMAND: &str = "deploy replay-state";

/// Runs the command from *cwd*, the repository root. The shards written and
/// removed are the document's `written` and `removed`; each binding a
/// concurrent run changed too is a `deployment_state_conflict` line in
/// `conflicts` and `warnings`, so the CI log shows both ids.
pub fn report(cwd: &Path, env: &Env, state_commit: &str) -> Report {
    let paths = |paths: &[String]| Json::Array(paths.iter().map(Json::str).collect());
    match replay(cwd, env, state_commit) {
        Ok(result) => {
            let mut report = Report::completed(
                COMMAND,
                [
                    ("state_commit".to_owned(), Json::str(state_commit)),
                    ("written".to_owned(), paths(&result.written)),
                    ("removed".to_owned(), paths(&result.removed)),
                    ("conflicts".to_owned(), paths(&result.conflicts)),
                ],
            );
            let count = |count: usize| Json::Int(i64::try_from(count).unwrap_or(i64::MAX));
            report.outcome.summary = Object::from([
                ("written".to_owned(), count(result.written.len())),
                ("removed".to_owned(), count(result.removed.len())),
                ("conflicts".to_owned(), count(result.conflicts.len())),
            ]);
            report.outcome.message = format!(
                "Replayed deployment state · {} written, {} removed, {} conflicting",
                counted(result.written.len(), "shard"),
                result.removed.len(),
                result.conflicts.len()
            );
            report.warnings = result.conflicts;
            report
        }
        Err(error) => {
            let message = format!("Could not replay {state_commit}: {error}");
            let mut report = Report::completed(
                COMMAND,
                [("state_commit".to_owned(), Json::str(state_commit))],
            );
            report.outcome.status = Status::Failed;
            report.outcome.message.clone_from(&message);
            report.outcome.exit_code = ExitCode::Failure;
            report.outcome.failure = Some(Failure::new(super::COMMAND_FAILED, message));
            report
        }
    }
}

#[cfg(test)]
mod tests {
    use std::process::Command;

    use super::*;

    const UUID: &str = "00000000-0000-4000-8003-000000000001";

    fn git_in(dir: &Path, args: &[&str]) {
        let status = Command::new("git")
            .args(["-c", "user.name=t", "-c", "user.email=t@example.com"])
            .args(args)
            .current_dir(dir)
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env_remove("GIT_DIR")
            .env_remove("GIT_WORK_TREE")
            .env_remove("GIT_INDEX_FILE")
            .status()
            .unwrap();
        assert!(status.success(), "git {args:?}");
    }

    /// A run's environment without git's variables (a hook running the
    /// tests exports `GIT_DIR`).
    fn no_env() -> Env {
        Env::from_pairs(Vec::<(String, String)>::new())
    }

    /// The run's `GIT_DIR` and `GIT_WORK_TREE` name the checkout, as they
    /// did for the `git` program: a run from outside it replays its commit.
    #[test]
    fn the_runs_git_dir_names_the_checkout() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path().join("dépôt");
        let elsewhere = dir.path().join("ailleurs");
        std::fs::create_dir_all(&root).unwrap();
        std::fs::create_dir_all(&elsewhere).unwrap();
        git_in(&root, &["init", "-q"]);
        write(&root, &shard("{\"crowdstrike\": {\"lab\": \"1\"}}"));
        git_in(&root, &["add", "-A"]);
        git_in(&root, &["commit", "-qm", "base"]);
        write(&root, &shard("{\"crowdstrike\": {\"lab\": \"2\"}}"));
        git_in(&root, &["commit", "-qam", "ours"]);
        let env = Env::from_pairs([
            ("GIT_DIR", root.join(".git").to_string_lossy().into_owned()),
            ("GIT_WORK_TREE", root.to_string_lossy().into_owned()),
        ]);
        let result = replay(&elsewhere, &env, "HEAD").unwrap();
        assert_eq!(result.written.len(), 1, "{result:?}");
        // Without them, the folder is no checkout.
        let error = replay(&elsewhere, &no_env(), "HEAD").unwrap_err();
        assert!(error.to_string().contains("no git checkout"), "{error}");
    }

    fn shard(platforms: &str) -> String {
        format!(
            "{{\n  \"object_uuid\": \"{UUID}\",\n  \"platforms\": {platforms},\n  \"schema\": \"deployment.state::1.0\"\n}}\n"
        )
    }

    fn write(dir: &Path, text: &str) {
        let path = dir.join(DEPLOYMENT_STATES).join(format!("{UUID}.json"));
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }

    /// This run added `soc` and changed nothing else; a concurrent run had
    /// given `lab` another id: `soc` is set, `lab` keeps the tip's.
    #[test]
    fn only_the_commits_delta_is_applied() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        git_in(root, &["init", "-q"]);
        write(root, &shard("{\"crowdstrike\": {\"lab\": \"1\"}}"));
        git_in(root, &["add", "-A"]);
        git_in(root, &["commit", "-qm", "base"]);
        write(
            root,
            &shard("{\"crowdstrike\": {\"lab\": \"1\", \"soc\": \"2\"}}"),
        );
        git_in(root, &["commit", "-qam", "ours"]);
        // The tip, as a concurrent merge left it.
        write(root, &shard("{\"crowdstrike\": {\"lab\": \"9\"}}"));
        let result = replay(root, &no_env(), "HEAD").unwrap();
        assert_eq!(result.written.len(), 1);
        assert!(result.conflicts.is_empty(), "{:?}", result.conflicts);
        let text =
            std::fs::read_to_string(root.join(DEPLOYMENT_STATES).join(format!("{UUID}.json")))
                .unwrap();
        assert!(text.contains("\"lab\": \"9\""), "{text}");
        assert!(text.contains("\"soc\": \"2\""), "{text}");
    }

    /// Commits the shard of `lab`'s id `ids.0`, then of `ids.1`.
    fn two_commits(root: &Path, ids: (&str, &str)) {
        git_in(root, &["init", "-q"]);
        write(
            root,
            &shard(&format!("{{\"crowdstrike\": {{\"lab\": \"{}\"}}}}", ids.0)),
        );
        git_in(root, &["add", "-A"]);
        git_in(root, &["commit", "-qm", "base"]);
        write(
            root,
            &shard(&format!("{{\"crowdstrike\": {{\"lab\": \"{}\"}}}}", ids.1)),
        );
        git_in(root, &["commit", "-qam", "ours"]);
    }

    /// A shard the replay cannot write fails the run with the system's words.
    #[test]
    fn a_shard_that_cannot_be_written_fails_the_report() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        two_commits(root, ("1", "2"));
        // A folder stands where the tip's shard goes.
        let tip = root.join(DEPLOYMENT_STATES).join(format!("{UUID}.json"));
        std::fs::remove_file(&tip).unwrap();
        std::fs::create_dir(&tip).unwrap();
        let refused = std::fs::write(&tip, "x").unwrap_err();
        let failed = report(root, &no_env(), "HEAD");
        assert_eq!(failed.outcome.exit_code, ExitCode::Failure);
        assert_eq!(
            failed.outcome.message,
            format!("Could not replay HEAD: {refused}")
        );
    }

    /// A root key this version does not read, added by the commit, reaches
    /// the tip's shard; one the tip already has keeps the tip's value.
    #[test]
    fn a_root_key_the_commit_added_reaches_the_tips_shard() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        two_commits(root, ("1", "2"));
        let with = |keys: &str| {
            shard("{\"crowdstrike\": {\"lab\": \"3\"}}")
                .replace("\"schema\"", &format!("{keys}, \"schema\""))
        };
        write(root, &with("\"added\": \"ours\", \"held\": \"ours\""));
        git_in(root, &["commit", "-qam", "keys"]);
        write(root, &with("\"held\": \"tip\""));
        replay(root, &no_env(), "HEAD").unwrap();
        let text =
            std::fs::read_to_string(root.join(DEPLOYMENT_STATES).join(format!("{UUID}.json")))
                .unwrap();
        let found: serde_json::Value = serde_json::from_str(&text).unwrap();
        assert_eq!(found["added"], "ours", "{text}");
        assert_eq!(found["held"], "tip", "{text}");
    }

    /// An inflight record the commit holds that is not UTF-8 fails the
    /// replay, naming it: nothing is guessed.
    #[test]
    fn an_inflight_record_that_is_not_utf8_fails_the_replay() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        git_in(root, &["init", "-q"]);
        git_in(root, &["commit", "-qm", "base", "--allow-empty"]);
        let relative = format!("{RECORDS}/{UUID}.json");
        std::fs::create_dir_all(root.join(RECORDS)).unwrap();
        std::fs::write(root.join(&relative), b"\xff").unwrap();
        git_in(root, &["add", "-A"]);
        git_in(root, &["commit", "-qm", "ours"]);
        let ReplayError::State(error) = replay(root, &no_env(), "HEAD").unwrap_err() else {
            panic!("a record that does not read");
        };
        assert_eq!(error.code, "deployment_state_shape");
        assert_eq!(error.message, format!("{relative} is not UTF-8"));
    }

    /// A macros record the commit created is added beside what the tip's own
    /// record holds: the commit had nothing before, so it removes nothing.
    #[test]
    fn a_macros_record_the_commit_added_keeps_the_tips_own_entry() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let relative = format!("{MACROS_RECORDS}/prod.json");
        let path = root.join(&relative);
        let file = |name: &str, number: u64| {
            let text = format!(
                "{{\"entries\": [{{\"app\": \"search\", \"arity\": 0, \"changes\": [{{\"number\": {number}, \"platform\": \"github\", \"recorded_at\": \"2026-12-21T10:00:00+00:00\", \"url\": \"https://example.test/{number}\"}}], \"name\": \"{name}\", \"owner\": \"nobody\", \"sharing\": \"app\"}}], \"schema\": \"splunk.macros.inflight::1.0\", \"tenant\": \"prod\"}}\n"
            );
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(&path, text).unwrap();
        };
        git_in(root, &["init", "-q"]);
        git_in(root, &["commit", "-qm", "base", "--allow-empty"]);
        file("mine", 1);
        git_in(root, &["add", "-A"]);
        git_in(root, &["commit", "-qm", "ours"]);
        // The tip: another run's record, without this run's.
        file("theirs", 2);
        let result = replay(root, &no_env(), "HEAD").unwrap();
        assert_eq!(result.written, [relative]);
        let text = std::fs::read_to_string(&path).unwrap();
        let held: Vec<String> =
            serde_json::from_str::<serde_json::Value>(&text).unwrap()["entries"]
                .as_array()
                .unwrap()
                .iter()
                .map(|entry| entry["name"].as_str().unwrap().to_owned())
                .collect();
        assert_eq!(held, ["mine", "theirs"]);
    }

    /// A Falco state file whose last entry this run removed is deleted, and
    /// reported as removed.
    #[test]
    fn a_falco_state_file_the_replay_empties_is_removed() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let relative = ".opentide/states/sysdig-falco/eu3.json";
        let path = root.join(relative);
        let file = || {
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(
                &path,
                "{\"entries\": [{\"append\": false, \"id\": \"1\", \"kind\": \"list\", \"name\": \"a\"}], \"schema\": \"sysdig.falco.state::1.0\", \"tenant\": \"eu3\"}\n",
            )
            .unwrap();
        };
        git_in(root, &["init", "-q"]);
        file();
        git_in(root, &["add", "-A"]);
        git_in(root, &["commit", "-qm", "base"]);
        git_in(root, &["rm", "-q", relative]);
        git_in(root, &["commit", "-qm", "ours"]);
        file();
        let result = replay(root, &no_env(), "HEAD").unwrap();
        assert_eq!(result.removed, [relative]);
        assert_eq!(result.written, Vec::<String>::new());
        assert!(!path.exists());
    }

    /// The Sysdig Falco state files replay by entry: this run's new entry is
    /// set, its removed one is removed, the tip's other entries stay.
    #[test]
    fn a_falco_state_file_is_replayed_by_entry() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let file = |entries: &[(&str, &str, bool, &str)]| {
            let listed: Vec<String> = entries
                .iter()
                .map(|(kind, name, append, id)| {
                    format!(
                        "{{\"append\": {append}, \"id\": \"{id}\", \"kind\": \"{kind}\", \"name\": \"{name}\"}}"
                    )
                })
                .collect();
            let text = format!(
                "{{\"entries\": [{}], \"schema\": \"sysdig.falco.state::1.0\", \"tenant\": \"eu3\"}}\n",
                listed.join(",")
            );
            let path = root.join(".opentide/states/sysdig-falco/eu3.json");
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        };
        git_in(root, &["init", "-q"]);
        file(&[("list", "a", false, "1"), ("macro", "m", true, "2")]);
        git_in(root, &["add", "-A"]);
        git_in(root, &["commit", "-qm", "base"]);
        // This run created list `b` and removed append `m`.
        file(&[("list", "a", false, "1"), ("list", "b", false, "3")]);
        git_in(root, &["commit", "-qam", "ours"]);
        // The tip: a concurrent run gave `a` another id and added list `c`.
        file(&[
            ("list", "a", false, "9"),
            ("list", "c", false, "4"),
            ("macro", "m", true, "2"),
        ]);
        let result = replay(root, &no_env(), "HEAD").unwrap();
        assert_eq!(result.written, [".opentide/states/sysdig-falco/eu3.json"]);
        assert!(result.conflicts.is_empty(), "{:?}", result.conflicts);
        let text =
            std::fs::read_to_string(root.join(".opentide/states/sysdig-falco/eu3.json")).unwrap();
        let held: Vec<(String, String)> = serde_json::from_str::<serde_json::Value>(&text).unwrap()
            ["entries"]
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| {
                (
                    entry["name"].as_str().unwrap().to_owned(),
                    entry["id"].as_str().unwrap().to_owned(),
                )
            })
            .collect();
        assert_eq!(
            held,
            [
                ("a".into(), "9".into()),
                ("b".into(), "3".into()),
                ("c".into(), "4".into())
            ]
        );
    }

    /// The applied exclusions replay per (platform, tenant): this run's list
    /// replaces the tip's with no conflict, a tenant it removed is removed, a
    /// tenant it did not touch keeps the tip's, and a record left with no
    /// tenant is deleted.
    #[test]
    fn the_applied_exclusions_are_replayed_by_tenant() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let relative = format!(".opentide/states/exclusions/{UUID}.json");
        let path = root.join(&relative);
        let file = |tenants: &[(&str, &str)]| {
            if tenants.is_empty() {
                std::fs::remove_file(&path).unwrap();
                return;
            }
            let listed: Vec<String> = tenants
                .iter()
                .map(|(tenant, name)| {
                    format!(
                        "\"{tenant}\": [{{\"digest\": \"sha256:{}\", \"expires\": null, \"name\": \"{name}\", \"source\": \"rule\"}}]",
                        "a".repeat(64)
                    )
                })
                .collect();
            let text = format!(
                "{{\"object_uuid\": \"{UUID}\", \"platforms\": {{\"sentinel\": {{{}}}}}, \"schema\": \"exclusions.state::1.0\"}}\n",
                listed.join(",")
            );
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(&path, text).unwrap();
        };
        let held = || {
            let record = opentide_workspace::state::exclusions::Record::parse(
                &std::fs::read(&path).unwrap(),
                UUID,
            )
            .unwrap();
            record.platforms["sentinel"]
                .iter()
                .map(|(tenant, applied)| format!("{tenant}={}", applied[0].name))
                .collect::<Vec<_>>()
        };
        git_in(root, &["init", "-q"]);
        file(&[("gone", "x"), ("kept", "x"), ("soc", "x")]);
        git_in(root, &["add", "-A"]);
        git_in(root, &["commit", "-qm", "base"]);
        // This run changed `soc` and removed `gone`.
        file(&[("kept", "x"), ("soc", "mine")]);
        git_in(root, &["commit", "-qam", "ours"]);
        // The tip: a concurrent run changed `soc` and `kept`.
        file(&[("gone", "x"), ("kept", "theirs"), ("soc", "theirs")]);
        let result = replay(root, &no_env(), "HEAD").unwrap();
        assert_eq!(result.written, std::slice::from_ref(&relative));
        assert!(result.conflicts.is_empty(), "{:?}", result.conflicts);
        assert_eq!(held(), ["kept=theirs", "soc=mine"]);

        // A run that removed the last tenant of the tip's file deletes it.
        file(&[("soc", "x")]);
        git_in(root, &["commit", "-qam", "one"]);
        git_in(root, &["rm", "-q", &relative]);
        git_in(root, &["commit", "-qm", "none"]);
        file(&[("soc", "theirs")]);
        let result = replay(root, &no_env(), "HEAD").unwrap();
        assert_eq!(result.removed, [relative]);
        assert!(!path.exists());
    }

    /// The Splunk macros' state files replay by identity: this run's new
    /// macro is set, its retired one is removed, the tip's other entries
    /// stay, and a macro both sides wrote takes this run's entry with no
    /// conflict; a file the replay leaves empty is deleted.
    #[test]
    fn a_splunk_macros_state_file_is_replayed_by_identity() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let path = root.join(".opentide/states/splunk-macros/prod.json");
        let file = |entries: &[(&str, usize, &str)]| {
            if entries.is_empty() {
                std::fs::remove_file(&path).unwrap();
                return;
            }
            let listed: Vec<String> = entries
                .iter()
                .map(|(name, arity, updated)| {
                    format!(
                        "{{\"app\": \"search\", \"arity\": {arity}, \"name\": \"{name}\", \"owner\": \"nobody\", \"sharing\": \"app\", \"updated\": \"{updated}\"}}"
                    )
                })
                .collect();
            let text = format!(
                "{{\"entries\": [{}], \"schema\": \"splunk.macros.state::1.0\", \"tenant\": \"prod\"}}\n",
                listed.join(",")
            );
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(&path, text).unwrap();
        };
        let held = || -> Vec<(String, u64, String)> {
            let text = std::fs::read_to_string(&path).unwrap();
            serde_json::from_str::<serde_json::Value>(&text).unwrap()["entries"]
                .as_array()
                .unwrap()
                .iter()
                .map(|entry| {
                    (
                        entry["name"].as_str().unwrap().to_owned(),
                        entry["arity"].as_u64().unwrap(),
                        entry["updated"].as_str().unwrap().to_owned(),
                    )
                })
                .collect()
        };
        git_in(root, &["init", "-q"]);
        file(&[("a", 0, "t0"), ("m", 1, "t0"), ("s", 0, "t0")]);
        git_in(root, &["add", "-A"]);
        git_in(root, &["commit", "-qm", "base"]);
        // This run created `b`, retired `m` and wrote `s` again.
        file(&[("a", 0, "t0"), ("b", 0, "t1"), ("s", 0, "t1")]);
        git_in(root, &["commit", "-qam", "ours"]);
        // The tip: a concurrent run wrote `a` and `s`, and created `c`.
        file(&[
            ("a", 0, "t2"),
            ("c", 2, "t2"),
            ("m", 1, "t0"),
            ("s", 0, "t2"),
        ]);
        let result = replay(root, &no_env(), "HEAD").unwrap();
        assert_eq!(result.written, [".opentide/states/splunk-macros/prod.json"]);
        assert!(result.removed.is_empty(), "{:?}", result.removed);
        assert!(result.conflicts.is_empty(), "{:?}", result.conflicts);
        assert_eq!(
            held(),
            [
                ("a".into(), 0, "t2".into()),
                ("b".into(), 0, "t1".into()),
                ("c".into(), 2, "t2".into()),
                ("s".into(), 0, "t1".into()),
            ]
        );
        // A run that retired the last macro deletes the tip's file.
        file(&[("a", 0, "t0")]);
        git_in(root, &["add", "-A"]);
        git_in(root, &["commit", "-qm", "one"]);
        file(&[]);
        git_in(root, &["commit", "-qam", "retired"]);
        file(&[("a", 0, "t0")]);
        let result = replay(root, &no_env(), "HEAD").unwrap();
        assert_eq!(result.removed, [".opentide/states/splunk-macros/prod.json"]);
        assert!(!path.exists());
    }

    /// An entry both sides changed to different ids is a conflict; one the tip
    /// still has as the base had it, or already as this run has it, is not.
    #[test]
    fn a_falco_entry_both_sides_changed_is_a_conflict() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let file = |ids: [&str; 3]| {
            let text = format!(
                "{{\"entries\": [{{\"append\": false, \"id\": \"{}\", \"kind\": \"list\", \"name\": \"a\"}}, {{\"append\": false, \"id\": \"{}\", \"kind\": \"list\", \"name\": \"d\"}}, {{\"append\": false, \"id\": \"{}\", \"kind\": \"list\", \"name\": \"e\"}}], \"schema\": \"sysdig.falco.state::1.0\", \"tenant\": \"eu3\"}}\n",
                ids[0], ids[1], ids[2]
            );
            let path = root.join(".opentide/states/sysdig-falco/eu3.json");
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        };
        git_in(root, &["init", "-q"]);
        file(["1", "1", "1"]);
        git_in(root, &["add", "-A"]);
        git_in(root, &["commit", "-qm", "base"]);
        file(["5", "6", "7"]);
        git_in(root, &["commit", "-qam", "ours"]);
        // The tip: `a` another id, `d` as the base had it, `e` as we have it.
        file(["9", "1", "7"]);
        let result = replay(root, &no_env(), "HEAD").unwrap();
        assert_eq!(result.conflicts.len(), 1, "{:?}", result.conflicts);
        assert!(
            result.conflicts[0].contains("list/a"),
            "{:?}",
            result.conflicts
        );
    }

    /// A Sysdig binding whose policies alone this run changed is replayed
    /// whole (#3448); one a concurrent run moved to other policies under the
    /// same id takes this run's, with no conflict; a binding this run did
    /// not touch stays as it was.
    #[test]
    fn a_sysdig_binding_s_policies_are_replayed() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let bound = |policies: &str| {
            format!("{{\"id\": \"5\", \"name\": \"Shell\", \"policies\": [{policies}]}}")
        };
        git_in(root, &["init", "-q"]);
        write(
            root,
            &shard(&format!(
                "{{\"sysdig\": {{\"lab\": {}, \"old\": {{\"id\": \"8\", \"name\": \"Old\", \"policies\": []}}}}}}",
                bound("101")
            )),
        );
        git_in(root, &["add", "-A"]);
        git_in(root, &["commit", "-qm", "base"]);
        write(
            root,
            &shard(&format!(
                "{{\"sysdig\": {{\"lab\": {}, \"old\": {{\"id\": \"8\", \"name\": \"Old\", \"policies\": []}}}}}}",
                bound("102")
            )),
        );
        git_in(root, &["commit", "-qam", "ours"]);
        write(
            root,
            &shard(&format!(
                "{{\"sysdig\": {{\"lab\": {}, \"old\": {{\"id\": \"8\", \"name\": \"Old\", \"policies\": []}}}}}}",
                bound("103")
            )),
        );
        let result = replay(root, &no_env(), "HEAD").unwrap();
        assert!(result.conflicts.is_empty(), "{:?}", result.conflicts);
        assert_eq!(result.written.len(), 1);
        let tip = Shard::load(&OsFs, root, UUID).unwrap();
        assert_eq!(
            tip.sysdig_recorded("lab").map(|recorded| recorded.policies),
            Some(vec![102])
        );
        assert_eq!(tip.get("sysdig", "old"), Some("8"));
        assert_eq!(
            tip.sysdig_recorded("old").map(|recorded| recorded.name),
            Some("Old".to_owned())
        );
    }

    /// Each inflight record a commit changed replays per binding and per
    /// change (deployment-state "Concurrency"): two ids for one binding keep
    /// this run's and list the tip's under `duplicates`; a change another run
    /// added stays; an entry this run retired goes, the tip's others stay.
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "one commit's replay across the three record kinds, side by side"
    )]
    fn the_inflight_records_replay_per_binding_and_change() {
        use opentide_workspace::MemoryFs;
        use opentide_workspace::state::inflight::{
            Change, DeploymentRecord, FalcoRecord, Forge, MacroKey, MacrosRecord,
        };
        use opentide_workspace::state::shard::ExternalId;
        use opentide_workspace::sysdig_falco::{Key, Kind};
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let pr = |number: u64, version: Option<u64>| Change {
            forge: Forge::GitHub,
            number,
            url: format!("https://example.test/{number}"),
            version,
            recorded_at: "2026-12-21T10:00:00+00:00".to_owned(),
            merged: false,
        };
        let record = |bindings: &[(&str, &[u64])]| {
            let mut record = DeploymentRecord::load(&MemoryFs::new(), root, UUID).unwrap();
            for (id, numbers) in bindings {
                for number in *numbers {
                    record
                        .bind(
                            "sentinel_one",
                            "lab",
                            &ExternalId::Text((*id).to_owned()),
                            pr(*number, Some(1)),
                        )
                        .unwrap();
                }
            }
            record
        };
        let key = |name: &str| Key {
            kind: Kind::Macro,
            name: name.to_owned(),
            append: false,
        };
        let falco = |entries: &[(&str, &str, u64)]| {
            let mut record = FalcoRecord::load(&MemoryFs::new(), root, "eu3").unwrap();
            for (name, id, number) in entries {
                record
                    .bind(&key(name), id, None, pr(*number, None))
                    .unwrap();
            }
            record
        };
        let macro_key = MacroKey {
            app: "search".to_owned(),
            name: "corp".to_owned(),
            arity: 0,
        };
        let macros = |numbers: &[u64]| {
            let mut record = MacrosRecord::load(&MemoryFs::new(), root, "lab").unwrap();
            for number in numbers {
                record
                    .bind(
                        &macro_key,
                        opentide_core::splunk_macros::Sharing::App,
                        None,
                        pr(*number, None),
                    )
                    .unwrap();
            }
            record
        };
        let put = |path: &Path, text: Option<String>| match text {
            Some(text) => {
                std::fs::create_dir_all(path.parent().unwrap()).unwrap();
                std::fs::write(path, text).unwrap();
            }
            None => {
                let _ = std::fs::remove_file(path);
            }
        };
        let record_path = root.join(RECORDS).join(format!("{UUID}.json"));
        let falco_path = root.join(FALCO_RECORDS).join("eu3.json");
        let macros_path = root.join(MACROS_RECORDS).join("lab.json");
        git_in(root, &["init", "-q"]);
        put(&falco_path, Some(falco(&[("m", "7", 1)]).render().unwrap()));
        put(&macros_path, Some(macros(&[1]).render().unwrap()));
        git_in(root, &["add", "-A"]);
        git_in(root, &["commit", "-qm", "base"]);
        // This run bound 100 for change 1, retired the Falco macro and added
        // change 3 to the Splunk macro.
        put(
            &record_path,
            Some(record(&[("100", &[1])]).render().unwrap()),
        );
        put(&falco_path, None);
        put(&macros_path, Some(macros(&[1, 3]).render().unwrap()));
        git_in(root, &["add", "-A"]);
        git_in(root, &["commit", "-qm", "ours"]);
        // The tip: another run bound 200 for change 2, kept the Falco macro
        // and added a list, and added change 2 to the Splunk macro.
        put(
            &record_path,
            Some(record(&[("200", &[2])]).render().unwrap()),
        );
        put(
            &falco_path,
            Some(falco(&[("m", "7", 1), ("n", "8", 2)]).render().unwrap()),
        );
        put(&macros_path, Some(macros(&[1, 2]).render().unwrap()));
        let result = replay(root, &no_env(), "HEAD").unwrap();
        assert_eq!(
            result.conflicts,
            [format!(
                "deployment_state_conflict {RECORDS}/{UUID}.json sentinel_one/lab: kept \"100\", \
                 the default branch had \"200\" (moved to duplicates)"
            )]
        );
        let tip = DeploymentRecord::load(&OsFs, root, UUID).unwrap();
        assert_eq!(tip.get("sentinel_one", "lab"), Some("100"));
        let numbers = |list: &[Change]| list.iter().map(|change| change.number).collect::<Vec<_>>();
        assert_eq!(numbers(tip.changes_of("sentinel_one", "lab")), [1, 2]);
        assert_eq!(
            tip.duplicates["sentinel_one"]["lab"],
            [serde_json::json!("200")]
        );
        let tip = FalcoRecord::load(&OsFs, root, "eu3").unwrap();
        assert!(tip.get(&key("m")).is_none());
        assert_eq!(tip.get(&key("n")).unwrap().id, "8");
        let tip = MacrosRecord::load(&OsFs, root, "lab").unwrap();
        assert_eq!(numbers(&tip.get(&macro_key).unwrap().changes), [1, 2, 3]);
        assert_eq!(result.written.len(), 3, "{result:?}");
        // A side that does not read fails the replay; nothing is guessed.
        put(&record_path, Some("{}".to_owned()));
        let error = replay(root, &no_env(), "HEAD").unwrap_err();
        assert!(error.to_string().contains("deployment_state"), "{error}");
        // The commit's own side that does not read is named by its path in
        // the repository, not a scratch copy's.
        git_in(root, &["add", "-A"]);
        git_in(root, &["commit", "-qm", "bad"]);
        put(
            &record_path,
            Some(record(&[("200", &[2])]).render().unwrap()),
        );
        let error = replay(root, &no_env(), "HEAD").unwrap_err().to_string();
        // The path is the one the replay builds, from what git prints: `/` on Windows too.
        let named = root.join(format!("{RECORDS}/{UUID}.json"));
        assert!(error.contains(&named.display().to_string()), "{error}");
    }

    /// The same binding changed both ways: this run's id is kept, and the
    /// conflict names both; a binding removed leaves no shard.
    #[test]
    fn a_conflict_keeps_this_runs_id_and_an_emptied_shard_is_removed() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        git_in(root, &["init", "-q"]);
        write(root, &shard("{\"crowdstrike\": {\"lab\": \"1\"}}"));
        git_in(root, &["add", "-A"]);
        git_in(root, &["commit", "-qm", "base"]);
        write(root, &shard("{\"crowdstrike\": {\"lab\": \"2\"}}"));
        git_in(root, &["commit", "-qam", "ours"]);
        write(root, &shard("{\"crowdstrike\": {\"lab\": \"3\"}}"));
        let result = replay(root, &no_env(), "HEAD").unwrap();
        assert_eq!(
            result.conflicts,
            [format!(
                "deployment_state_conflict {DEPLOYMENT_STATES}/{UUID}.json crowdstrike/lab: kept \
                 \"2\", the default branch had \"3\""
            )]
        );
        // Now a run that removed the binding, from a tip that holds this run's id.
        git_in(root, &["checkout", "--", "."]);
        let path = root.join(DEPLOYMENT_STATES).join(format!("{UUID}.json"));
        std::fs::remove_file(&path).unwrap();
        git_in(root, &["commit", "-qam", "removed"]);
        write(root, &shard("{\"crowdstrike\": {\"lab\": \"2\"}}"));
        let result = replay(root, &no_env(), "HEAD").unwrap();
        assert_eq!(result.removed.len(), 1);
        assert!(!path.exists());
        let report = report(root, &no_env(), "HEAD~1");
        assert_eq!(report.outcome.exit_code, ExitCode::Success);
        assert!(
            report
                .outcome
                .message
                .starts_with("Replayed deployment state · "),
            "{}",
            report.outcome.message
        );
        let failed = super::report(root, &no_env(), "no-such-commit");
        assert_eq!(failed.outcome.exit_code, ExitCode::Failure);
        assert_eq!(failed.outcome.status, Status::Failed);
    }
}
