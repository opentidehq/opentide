//! Verus: out of scope (rule 4): reading and writing the name-keyed records and state files and logging; the decisions are `fold_named`'s, held by tests.
//!
//! The production fold of the name-keyed inflight records (deployment-state
//! "Name-keyed state in pull requests"), beside the inflight id records'
//! ([`super::fold`]): every tenant's `.opentide/inflight/sysdig-falco/<tenant>.json`
//! into `.opentide/states/sysdig-falco/<tenant>.json`, and every
//! `.opentide/inflight/splunk-macros/<tenant>.json` into
//! `.opentide/states/splunk-macros/<tenant>.json`.
//! [`opentide_workspace::state::fold_named`] decides; this file finds the
//! records, answers whether the tenant accepts `RELEASE`, and writes back.
//!
//! The writes are ordered so an id is never in neither file: on a Sysdig
//! displacement the record is first saved with the state file's former id
//! under `displaced` (its own entries still there), then the state file,
//! then the record as folded; a macro is written to the state file before
//! the record lets go of it.

use std::path::{Path, PathBuf};

use opentide_connectors::splunk::macros::Identity;
use opentide_connectors::splunk::macros::state::{
    StateEntry as MacroStateEntry, load_state as load_macros_state, save_state as save_macros_state,
};
use opentide_workspace::fs::WriteFs;
use opentide_workspace::state::fold::Merged;
use opentide_workspace::state::fold_named::{
    FoldedEntry, NamedOutcome, fold_falco, fold_macros, with_displaced,
};
use opentide_workspace::state::inflight::{
    Change, FalcoRecord, MacroKey, MacrosRecord, falco_record_dir, macros_record_dir,
};
use opentide_workspace::state::shard::StateError;
use opentide_workspace::sysdig_falco::{self, Key};

/// The platform whose Falco definitions the Falco records hold.
const SYSDIG: &str = opentide_schema::platforms::PlatformId::Sysdig.as_str();

/// The platform whose search macros the macros records hold.
const SPLUNK: &str = opentide_schema::platforms::PlatformId::Splunk.as_str();

/// Folds every name-keyed record under *root*. *ask* says what the forge
/// reports of a change; *`release_tenant`* whether a `(platform, tenant)`
/// accepts `RELEASE`. A record that cannot be folded is left as it is; it is
/// returned with why, by its path relative to *root*, for the run to fail.
pub(super) fn fold_named_records(
    fs: &dyn WriteFs,
    root: &Path,
    ask: &dyn Fn(&Change) -> Merged,
    release_tenant: &dyn Fn(&str, &str) -> bool,
    events: super::fold::Events,
) -> Vec<(String, StateError)> {
    let mut failed = Vec::new();
    for (tenant, path) in tenants(fs, &falco_record_dir(root), &mut failed, root) {
        match fold_falco_one(fs, root, &tenant, ask, release_tenant(SYSDIG, &tenant)) {
            Ok(folded) => log_falco(&tenant, &folded, events),
            Err(error) => failed.push((relative(root, &path), error)),
        }
    }
    for (tenant, path) in tenants(fs, &macros_record_dir(root), &mut failed, root) {
        match fold_macros_one(fs, root, &tenant, ask, release_tenant(SPLUNK, &tenant)) {
            Ok(folded) => log_macros(&tenant, &folded, events),
            Err(error) => failed.push((relative(root, &path), error)),
        }
    }
    for (path, error) in &failed {
        tracing::error!(
            detail = error.message.as_str(),
            code = super::fold::FOLD_FAILED,
            cause = error.code,
            record = path.as_str(),
            "{}",
            super::fold::FOLD_FAILED
        );
    }
    failed
}

/// The tenants whose records *dir* holds (each `<tenant>.json`), by name,
/// with their paths. A folder that cannot be listed is a failure of its own.
fn tenants(
    fs: &dyn WriteFs,
    dir: &Path,
    failed: &mut Vec<(String, StateError)>,
    root: &Path,
) -> Vec<(String, PathBuf)> {
    let entries = match fs.read_dir(dir) {
        Ok(entries) => entries,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Vec::new(),
        Err(error) => {
            failed.push((
                relative(root, dir),
                StateError::new(
                    "deployment_state_shape",
                    format!("{} cannot be listed ({error})", dir.display()),
                ),
            ));
            return Vec::new();
        }
    };
    let mut tenants: Vec<(String, PathBuf)> = entries
        .into_iter()
        // A link or a name that is not UTF-8 is not a record (as the run
        // has always listed them).
        .filter(|entry| entry.kind == opentide_workspace::fs::EntryKind::File && !entry.symlink)
        .filter_map(|entry| {
            let tenant = entry.file_name.to_str()?.strip_suffix(".json")?.to_owned();
            Some((tenant, dir.join(&entry.file_name)))
        })
        .collect();
    tenants.sort();
    tenants
}

/// *path* under *root*, with `/` separators on every OS: what `--json`
/// carries.
fn relative(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .to_string_lossy()
        .replace('\\', "/")
}

fn write_failed(path: &Path, error: &std::io::Error) -> StateError {
    StateError::new(
        "deployment_state_write_failed",
        format!("{} could not be written ({error})", path.display()),
    )
}

/// Folds *tenant*'s Falco record into its state file and writes back what
/// changed, in the order the module documents.
pub(super) fn fold_falco_one(
    fs: &dyn WriteFs,
    root: &Path,
    tenant: &str,
    ask: &dyn Fn(&Change) -> Merged,
    release: bool,
) -> Result<Vec<FoldedEntry<Key>>, StateError> {
    let mut record = FalcoRecord::load(fs, root, tenant)?;
    let mut state = sysdig_falco::load_state(fs, root, tenant)?;
    let original = record.clone();
    let state_before = state.clone();
    let record_before = record.render().ok();
    let folded = fold_falco(&mut record, &mut state, ask, release)?;
    if let Some(mut staged) = with_displaced(&original, &folded)? {
        let path = staged.path.clone();
        staged
            .save(fs)
            .map_err(|error| write_failed(&path, &error))?;
    }
    if state != state_before {
        sysdig_falco::save_state(fs, root, &state)
            .map_err(|error| write_failed(&sysdig_falco::state_path(root, tenant), &error))?;
    }
    if record.is_empty() || record.render().ok() != record_before {
        let path = record.path.clone();
        record
            .save(fs)
            .map_err(|error| write_failed(&path, &error))?;
    }
    Ok(folded)
}

fn identity(key: &MacroKey) -> Identity {
    Identity::new(
        key.app.clone(),
        key.name.clone(),
        usize::try_from(key.arity).unwrap_or(usize::MAX),
    )
}

/// Folds *tenant*'s macros record into its state file: the state file is
/// written first, then the record.
pub(super) fn fold_macros_one(
    fs: &dyn WriteFs,
    root: &Path,
    tenant: &str,
    ask: &dyn Fn(&Change) -> Merged,
    release: bool,
) -> Result<Vec<FoldedEntry<MacroKey>>, StateError> {
    let mut record = MacrosRecord::load(fs, root, tenant)?;
    let mut state = load_macros_state(fs, root, tenant)?;
    let record_before = record.render().ok();
    let held = |key: &MacroKey| state.get(&identity(key)).is_some();
    let folded = fold_macros(&mut record, &held, ask, release)?;
    if !folded.write.is_empty() {
        for entry in &folded.write {
            state.put(MacroStateEntry::new(
                &identity(&entry.key),
                // The two crates name the same two words.
                opentide_connectors::splunk::macros::Sharing::parse(entry.sharing.as_str())
                    .unwrap_or_default(),
                entry.updated.clone(),
            ));
        }
        save_macros_state(fs, root, &state).map_err(|error| {
            write_failed(
                &opentide_connectors::splunk::macros::state::state_path(root, tenant),
                &error,
            )
        })?;
    }
    if record.is_empty() || record.render().ok() != record_before {
        let path = record.path.clone();
        record
            .save(fs)
            .map_err(|error| write_failed(&path, &error))?;
    }
    Ok(folded.entries)
}

/// The name of an outcome in `inflight_folded`; `None` for one that leaves
/// the entry where it was.
fn outcome_name(outcome: &NamedOutcome) -> Option<&'static str> {
    match outcome {
        NamedOutcome::Kept => None,
        NamedOutcome::Moved => Some("moved"),
        NamedOutcome::Confirmed => Some("confirmed"),
        NamedOutcome::Displaced(_) => Some("displaced"),
        NamedOutcome::Abandoned => Some("abandoned"),
    }
}

fn log_falco(tenant: &str, folded: &[FoldedEntry<Key>], events: super::fold::Events) {
    for entry in folded {
        let Some(outcome) = outcome_name(&entry.outcome) else {
            continue;
        };
        let (kind, name, append) = (
            entry.key.kind.as_str(),
            entry.key.name.as_str(),
            entry.key.append,
        );
        if let NamedOutcome::Displaced(former) = &entry.outcome {
            tracing::warn!(
                platform = SYSDIG,
                tenant,
                kind,
                name,
                append,
                displaced = former.as_str(),
                "{}",
                events.displaced
            );
        }
        tracing::info!(
            platform = SYSDIG,
            tenant,
            kind,
            name,
            append,
            outcome,
            "{}",
            events.folded
        );
    }
}

fn log_macros(tenant: &str, folded: &[FoldedEntry<MacroKey>], events: super::fold::Events) {
    for entry in folded {
        let Some(outcome) = outcome_name(&entry.outcome) else {
            continue;
        };
        tracing::info!(
            platform = SPLUNK,
            tenant,
            app = entry.key.app.as_str(),
            name = entry.key.name.as_str(),
            arity = entry.key.arity,
            outcome,
            "{}",
            events.folded
        );
    }
}

#[cfg(test)]
#[path = "fold_named_tests.rs"]
mod tests;
