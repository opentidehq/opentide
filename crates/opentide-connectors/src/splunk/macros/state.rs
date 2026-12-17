//! The Splunk search macros deploy keeps per tenant (splunk-macros-1.0,
//! "Deployment state"; deployment-state 1.19): `.opentide/states/splunk-macros/<tenant>.json`,
//! `splunk.macros.state::1.0`, one entry per macro deploy wrote or a person
//! adopted, keyed by (app, name, arity) and sorted by them.
//!
//! [`parse_state`] reads the file's text with every rule of the schema and the
//! ones JSON Schema cannot say (the stem, the order, a key once);
//! [`state_text`] writes it as deployment-state shards are written (sorted
//! keys, two-space indent, one trailing newline). [`load_state`] and
//! [`save_state`] put them on a workspace's filesystem; a file with no entry
//! is deleted, not written.

use std::cmp::Ordering;
use std::io;
use std::path::{Path, PathBuf};

use opentide_workspace::fs::{FileSystem, WriteFs};
use opentide_workspace::state::shard::StateError;
use serde::{Deserialize, Serialize};

use super::{Identity, OWNER, Sharing, is_name};

/// The folder of the state files, relative to the workspace.
pub const STATE_DIR: &str = ".opentide/states/splunk-macros";

/// The contract of a state file.
pub const STATE_SCHEMA: &str = "splunk.macros.state::1.0";

/// The code of a state file that breaks its contract.
const SHAPE: &str = "deployment_state_shape";

/// One entry of a tenant's state file: a macro deploy wrote or a person
/// adopted.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StateEntry {
    /// The app the stanza is in.
    pub app: String,
    /// The number of arguments.
    pub arity: usize,
    /// The name, without the argument count.
    pub name: String,
    /// Always `nobody`.
    pub owner: String,
    /// `app` or `global`, as deploy last left it.
    pub sharing: String,
    /// The stanza's `updated` as deploy last left it, from a read-back;
    /// absent on an adopted macro until deploy first writes it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub updated: Option<String>,
}

impl StateEntry {
    /// The entry of *identity*, shared as *sharing*, at *updated*, owned by
    /// `nobody`.
    #[must_use]
    pub fn new(identity: &Identity, sharing: Sharing, updated: Option<String>) -> Self {
        Self {
            app: identity.app.clone(),
            arity: identity.arity,
            name: identity.name.clone(),
            owner: OWNER.to_owned(),
            sharing: sharing.as_str().to_owned(),
            updated,
        }
    }

    /// The identity it records.
    #[must_use]
    pub fn identity(&self) -> Identity {
        Identity::new(&self.app, &self.name, self.arity)
    }

    fn key(&self) -> (&str, &str, usize) {
        (&self.app, &self.name, self.arity)
    }
}

/// A tenant's state file.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MacroState {
    /// The entries, sorted by app, name, then arity; a key once.
    pub entries: Vec<StateEntry>,
    /// `splunk.macros.state::1.0`.
    pub schema: String,
    /// The tenant, equal to the file's stem.
    pub tenant: String,
}

impl MacroState {
    /// A state with no entry, for *tenant*.
    #[must_use]
    pub fn empty(tenant: &str) -> Self {
        Self {
            entries: Vec::new(),
            schema: STATE_SCHEMA.to_owned(),
            tenant: tenant.to_owned(),
        }
    }

    /// The entry of *identity*.
    #[must_use]
    pub fn get(&self, identity: &Identity) -> Option<&StateEntry> {
        self.entries
            .iter()
            .find(|entry| entry.identity() == *identity)
    }

    /// Records *entry*, replacing the one of its identity, and keeps the
    /// order.
    pub fn put(&mut self, entry: StateEntry) {
        self.entries.retain(|held| held.key() != entry.key());
        self.entries.push(entry);
        self.entries.sort_by(|a, b| a.key().cmp(&b.key()));
    }

    /// Removes the entry of *identity*, when it held one.
    pub fn remove(&mut self, identity: &Identity) -> Option<StateEntry> {
        let at = self
            .entries
            .iter()
            .position(|entry| entry.identity() == *identity)?;
        Some(self.entries.remove(at))
    }
}

/// The state file of *tenant* at *root*.
#[must_use]
pub fn state_path(root: &Path, tenant: &str) -> PathBuf {
    root.join(STATE_DIR).join(format!("{tenant}.json"))
}

fn shape(path: &Path, detail: &str) -> StateError {
    StateError::new(SHAPE, format!("{} {detail}", path.display()))
}

/// The state file *bytes* of *tenant*, read from *path* (named in errors).
///
/// # Errors
///
/// `deployment_state_shape`: the text is not JSON or breaks
/// `splunk.macros.state::1.0` (an unknown key, a name with its argument
/// count, an owner other than `nobody`, a sharing other than `app` or
/// `global`, an empty `updated`), names another tenant than its stem, has no
/// entry, holds a key twice, or is not sorted.
pub fn parse_state(bytes: &[u8], tenant: &str, path: &Path) -> Result<MacroState, StateError> {
    let state: MacroState = serde_json::from_slice(bytes)
        .map_err(|error| shape(path, &format!("cannot be read: {error}")))?;
    if state.schema != STATE_SCHEMA {
        return Err(shape(
            path,
            &format!("has schema {:?}, expected {STATE_SCHEMA:?}", state.schema),
        ));
    }
    if state.tenant != tenant {
        return Err(shape(
            path,
            &format!(
                "records tenant {:?}, but its file name is {tenant:?}",
                state.tenant
            ),
        ));
    }
    if state.entries.is_empty() {
        return Err(shape(path, "has no entries; a file with none is deleted"));
    }
    let mut previous: Option<(&str, &str, usize)> = None;
    for entry in &state.entries {
        if entry.app.is_empty() || entry.app.chars().any(char::is_whitespace) {
            return Err(shape(
                path,
                &format!("has app {:?}, which is no app name", entry.app),
            ));
        }
        if !is_name(&entry.name) {
            return Err(shape(
                path,
                &format!(
                    "has name {:?}, which is no macro name (^[A-Za-z0-9_-]+$, without the \
                     argument count)",
                    entry.name
                ),
            ));
        }
        if entry.owner != OWNER {
            return Err(shape(
                path,
                &format!(
                    "has owner {:?}; opentide's macros are nobody's",
                    entry.owner
                ),
            ));
        }
        if Sharing::parse(&entry.sharing).is_none() {
            return Err(shape(
                path,
                &format!(
                    "has sharing {:?}, which is neither \"app\" nor \"global\"",
                    entry.sharing
                ),
            ));
        }
        if entry.updated.as_deref() == Some("") {
            return Err(shape(path, "has an empty updated"));
        }
        let here = entry.key();
        if let Some(before) = previous {
            match before.cmp(&here) {
                Ordering::Equal => {
                    return Err(shape(
                        path,
                        &format!(
                            "holds {} '{}' of arity {} twice",
                            entry.app, entry.name, entry.arity
                        ),
                    ));
                }
                Ordering::Greater => {
                    return Err(shape(path, "is not sorted by app, name, then arity"));
                }
                Ordering::Less => {}
            }
        }
        previous = Some(here);
    }
    Ok(state)
}

/// *tenant*'s state file in the workspace at *root*; none recorded (no file)
/// is an empty state.
///
/// # Errors
///
/// [`parse_state`]'s, and `deployment_state_shape` for a file that exists
/// but cannot be read: taking it for an empty state would recreate what it
/// records, retire nothing and overwrite it on the next record.
pub fn load_state(
    fs: &dyn FileSystem,
    root: &Path,
    tenant: &str,
) -> Result<MacroState, StateError> {
    let path = state_path(root, tenant);
    let bytes = match fs.read(&path) {
        Ok(bytes) => bytes,
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            return Ok(MacroState::empty(tenant));
        }
        Err(error) => return Err(shape(&path, &format!("cannot be read: {error}"))),
    };
    parse_state(&bytes, tenant, &path)
}

/// *state* as its file holds it: sorted keys, two-space indent, one trailing
/// newline, the entries in their order.
///
/// # Errors
///
/// The state cannot be serialised (it always can: every value is text or a
/// number).
pub fn state_text(state: &MacroState) -> io::Result<String> {
    let mut sorted = state.clone();
    sorted.entries.sort_by(|a, b| a.key().cmp(&b.key()));
    // The structs' fields are declared in key order.
    let mut text = serde_json::to_string_pretty(&sorted).map_err(io::Error::other)?;
    text.push('\n');
    Ok(text)
}

/// Writes *state* durably through *fs*, or removes the file when it holds no
/// entry.
///
/// # Errors
///
/// The file cannot be written or removed.
pub fn save_state(fs: &dyn WriteFs, root: &Path, state: &MacroState) -> io::Result<()> {
    let path = state_path(root, &state.tenant);
    if state.entries.is_empty() {
        // Both filesystems accept a file that is already gone.
        return fs.remove_durable(&path);
    }
    fs.write_durable(&path, state_text(state)?.as_bytes())
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_workspace::MemoryFs;

    fn entry(app: &str, name: &str, arity: usize) -> StateEntry {
        StateEntry::new(&Identity::new(app, name, arity), Sharing::App, None)
    }

    #[test]
    fn a_missing_file_is_an_empty_state_and_an_unreadable_one_an_error() {
        let fs = MemoryFs::new();
        let root = Path::new("/ws");
        assert_eq!(
            load_state(&fs, root, "prod").unwrap(),
            MacroState::empty("prod")
        );
        // A directory where the file should be cannot be read: refused, not
        // taken for no state.
        fs.create_dir(state_path(root, "prod"));
        let error = load_state(&fs, root, "prod").unwrap_err();
        assert_eq!(error.code, "deployment_state_shape");
        assert!(
            error.message.contains("cannot be read"),
            "{}",
            error.message
        );
    }

    #[test]
    fn put_keeps_the_entries_sorted_and_one_per_identity() {
        let mut state = MacroState::empty("prod");
        state.put(entry("search", "b", 0));
        state.put(entry("search", "a", 2));
        state.put(entry("search", "a", 0));
        state.put(entry("alpha", "z", 0));
        let mut again = entry("search", "a", 2);
        again.updated = Some("t".into());
        state.put(again);
        let keys: Vec<_> = state
            .entries
            .iter()
            .map(|e| (e.app.as_str(), e.name.as_str(), e.arity, e.updated.clone()))
            .collect();
        assert_eq!(
            keys,
            [
                ("alpha", "z", 0, None),
                ("search", "a", 0, None),
                ("search", "a", 2, Some("t".to_owned())),
                ("search", "b", 0, None),
            ]
        );
        assert!(state.get(&Identity::new("search", "a", 2)).is_some());
        assert!(state.get(&Identity::new("search", "a", 1)).is_none());
        assert_eq!(
            state
                .remove(&Identity::new("search", "b", 0))
                .map(|e| e.name),
            Some("b".to_owned())
        );
        assert!(state.remove(&Identity::new("search", "b", 0)).is_none());
        assert_eq!(state.entries.len(), 3);
    }

    #[test]
    fn an_empty_state_is_removed_and_a_held_one_written() {
        let fs = MemoryFs::new();
        let root = Path::new("/ws");
        let mut state = MacroState::empty("prod");
        state.put(entry("search", "a", 0));
        save_state(&fs, root, &state).unwrap();
        let loaded = load_state(&fs, root, "prod").unwrap();
        assert_eq!(loaded, state);
        save_state(&fs, root, &MacroState::empty("prod")).unwrap();
        assert_eq!(
            load_state(&fs, root, "prod").unwrap(),
            MacroState::empty("prod")
        );
    }

    #[test]
    fn a_missing_file_is_an_empty_state() {
        let fs = MemoryFs::new();
        assert_eq!(
            load_state(&fs, Path::new("/ws"), "prod").unwrap(),
            MacroState::empty("prod")
        );
    }

    #[test]
    fn the_schema_and_an_app_with_space_are_refused() {
        let path = Path::new("x.json");
        let text = |schema: &str, app: &str| {
            format!(
                r#"{{"entries":[{{"app":"{app}","arity":0,"name":"a","owner":"nobody","sharing":"app"}}],"schema":"{schema}","tenant":"t"}}"#
            )
        };
        assert!(parse_state(text(STATE_SCHEMA, "search").as_bytes(), "t", path).is_ok());
        let wrong = parse_state(
            text("sysdig.falco.state::1.0", "search").as_bytes(),
            "t",
            path,
        );
        assert_eq!(wrong.unwrap_err().code, SHAPE);
        let spaced = parse_state(text(STATE_SCHEMA, "my app").as_bytes(), "t", path);
        assert!(spaced.unwrap_err().message.contains("no app name"));
        let blank = parse_state(text(STATE_SCHEMA, "").as_bytes(), "t", path);
        assert!(blank.unwrap_err().message.contains("no app name"));
    }
}
